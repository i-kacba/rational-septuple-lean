"""Run one worker down the expensive end of the frozen 198-row pool."""
import argparse
import csv
import json
import os
import signal
import subprocess
import sys
import time
from pathlib import Path
from four_low_queue import ROOT, LEDGER, join

ORDER = ROOT / 'expensive_order.json'

def claim_next(limit=30, partials=False):
    order = json.loads(ORDER.read_text())
    def claim(rows):
        by = {v['key']:v for v in rows if v['family']=='four marks'}
        if sum(by[k]['claimed_by']=='refl' for k in order) >= limit:
            return
        partial = {r['row'] for r in csv.DictReader(open('four_pool_factors.tsv'),delimiter='\t') if r['row_coverage']=='partial factor coverage'} if partials else set()
        for key in sorted(order,key=lambda k:k not in partial):
            row = by[key]
            if row['claimed_by']:
                continue
            path = Path('../regconf/four_mark_batch')/key/'model.json'
            if key not in partial and path.exists() and json.loads(path.read_text())['factors'] is not None:
                continue
            row['claimed_by'] = 'refl'
            return key
    key = join(claim)
    if key:
        (ROOT/key).mkdir(exist_ok=True)
    return key

def execute(key, models_only=False, model_seconds=300):
    directory=ROOT/key
    with (directory/'expensive.log').open('a') as log:
        print('START',key,flush=True)
        for args,limit in phases(key,model_seconds):
            start=time.monotonic()
            print('COMMAND',args,flush=True,file=log)
            proc=subprocess.Popen([sys.executable,'-Bu',*args],stdout=log,stderr=subprocess.STDOUT,start_new_session=True)
            try:
                code=proc.wait(timeout=limit)
            except subprocess.TimeoutExpired:
                os.killpg(proc.pid,signal.SIGKILL)
                proc.wait()
                code=124
            print('STAGE',args[0],code,round(time.monotonic()-start),flush=True,file=log)
            if code==124 and (args[0]=='four_low_model.py' or args[-1]=='model'):
                model=directory/('dkms_model.json' if key.startswith('315,') else 'model.json')
                if model.exists() and json.loads(model.read_text())['row']==key:continue
            if code or models_only:
                return
def phases(key,model_seconds=300):
    if key.startswith(('315,','0,315,')):
        yield ['four_expensive_mixed.py',key,'model'],model_seconds
        yield ['four_expensive_mixed.py',key,'search'],None
    else:
        yield ['four_low_model.py',key],model_seconds
        yield ['four_low_batch.py','--row',key],None
if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--wait-for',type=int)
    a.add_argument('--row')
    a.add_argument('--models-only',action='store_true')
    a.add_argument('--include-partial',action='store_true',help='prioritize unowned partial rows in the current inventory')
    a.add_argument('--model-seconds',type=int,default=300)
    a.add_argument('--limit',type=int,default=30,help='total refl claims in the frozen 198-row queue at the end of this run')
    opts=a.parse_args()
    if opts.wait_for:
        while Path(f'/proc/{opts.wait_for}').is_dir():
            time.sleep(3)
    if opts.row:
        assert any(r['family']=='four marks' and r['key']==opts.row and r['claimed_by']=='refl' for r in csv.DictReader(LEDGER.open(),delimiter='\t'))
        execute(opts.row, opts.models_only, opts.model_seconds)
    else:
        while key:=claim_next(opts.limit,opts.include_partial):
            execute(key, opts.models_only, opts.model_seconds)

