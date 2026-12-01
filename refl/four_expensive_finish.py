"""Finish searches for already modeled rows in reverse order, alongside the model-first worker."""
import csv,json,os,sys,subprocess
from pathlib import Path
from four_low_queue import ROOT,LEDGER,row_search_lock
from four_expensive_batch import ORDER

def legacy_live(key):
    # Workers launched before per-row search locks can still be active.
    for path in Path('/proc').glob('[0-9]*/cmdline'):
        try:args=path.read_bytes().split(b'\0')
        except OSError:continue
        if key.encode() not in args:continue
        if (b'four_low_batch.py' in args and b'--row' in args or b'four_expensive_mixed.py' in args and b'search' in args):
            return True
    return False

def main():
    key=sys.argv[1] if len(sys.argv)>1 else None
    if key:
        if key.startswith('315,'):
            from four_expensive_dkms_search import search
            search(key)
        else:
            from four_low_batch import run
            from four_low_queue import publish
            run(key);publish(key)
        return
    order=json.loads(ORDER.read_text())
    rows={r['key']:r for r in csv.DictReader(LEDGER.open(),delimiter='\t') if r['family']=='four marks'}
    for key in reversed(order):
        d=ROOT/key
        if rows[key]['claimed_by']!='refl' or not (d/'expensive.log').exists():continue
        model,final=('dkms_model.json','dkms_result.json') if key.startswith('315,') else ('model.json','result.json')
        if not (d/model).exists() or (d/final).exists() or legacy_live(key):continue
        with row_search_lock(key,wait=False) as acquired:
            if not acquired or (d/final).exists() or legacy_live(key):continue
            print('SEARCH',key,flush=True)
            with (d/'expensive.log').open('a') as log:
                code=subprocess.run([sys.executable,'-Bu',__file__,key],stdout=log,stderr=subprocess.STDOUT).returncode
                print('SEARCH EXIT',code,file=log)
if __name__=='__main__':main()

