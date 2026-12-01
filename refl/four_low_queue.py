"""Claim low-degree Piezas rows from the live shared registry before work starts."""
import csv,fcntl,io,json,os
from contextlib import contextmanager
from pathlib import Path
from tempfile import NamedTemporaryFile

ROOT=Path("four_low_batch")
LEDGER=Path("exceptional_loci.tsv")
def component_exclusions(row):
    proofs={}
    for entry in row.get('excluded_components','').split(';'):
        if not entry.strip():continue
        ident,method,ref=(part.strip() for part in entry.split(':',2))
        if not (ident and method and ref):raise ValueError(f'Incomplete component exclusion for {row["key"]}: {entry}')
        proofs.setdefault(ident,[]).append((method,ref))
    return proofs

def ledger_exclusions(key):
    with LEDGER.open(newline='') as stream:
        row=next(r for r in csv.DictReader(stream,delimiter='\t') if r['family']=='four marks' and r['key']==key)
    return component_exclusions(row)

@contextmanager
def ledger_lock():
    ROOT.mkdir(exist_ok=True)
    with (ROOT/"queue.lock").open("a") as lock:
        fcntl.flock(lock,fcntl.LOCK_EX)
        yield

@contextmanager
def row_search_lock(key,wait=True):
    with (ROOT/key/'search.lock').open('a') as lock:
        try:
            fcntl.flock(lock,fcntl.LOCK_EX | (0 if wait else fcntl.LOCK_NB))
        except BlockingIOError:
            yield False
            return
        yield True

def join(action):
    with ledger_lock():
        for _ in range(12):
            raw=LEDGER.read_bytes()
            rd=csv.DictReader(io.StringIO(raw.decode()),delimiter="\t")
            rows=list(rd)
            result=action(rows)
            if result is None:return
            with NamedTemporaryFile(mode="w",dir=".",delete=False,newline="") as out:
                w=csv.DictWriter(out,rd.fieldnames,delimiter="\t");w.writeheader();w.writerows(rows)
                tmp=Path(out.name)
            try:
                if tmp.read_bytes()==raw:return result
                tmp.chmod(LEDGER.stat().st_mode & 0o777)
                if LEDGER.read_bytes()!=raw:continue
                os.replace(tmp,LEDGER)
                return result
            finally:tmp.unlink(missing_ok=True)
        raise RuntimeError("ledger changed repeatedly")
def claim(limit,requested=None,roster=None):
    from four_height import load_rows
    from four_piezas_plane import choices,tuples
    spec=json.loads(Path("four_plane_3_0.json").read_text())
    old=load_rows()
    def choose(rows):
        if sum(r["claimed_by"]=="refl" and r["key"] not in old for r in rows)>=limit:return
        opt=[]
        for r in rows:
            ky=r["key"]
            if roster is not None and ky not in roster:continue
            if r["family"]!="four marks" or r["local_status"]!="soluble at every place" or r["C_inc"]!="0":continue
            if r["claimed_by"] or r["projection_search"] or ky in old:continue
            if requested is not None and ky!=requested:continue
            k=tuple(map(int,ky.split(",")))
            if requested is not None:
                opt.append(((0,0,0,ky),r));continue
            if k[0]!=0 or len(tuples(k)[1])!=3:continue
            if ky not in spec or not choices(k):
                opt.append(((10**6,0,0,ky),r));continue
            d=[int(z[0][1]) for z in spec[ky]["factors"]]
            if not d:continue
            opt.append(((max(d),sum(d),sum(map(len,spec[ky]["Fs"])),ky),r))
        if not opt:return
        score,r=min(opt,key=lambda v:v[0]);r["claimed_by"]="refl"
        return r["key"]
    key=join(choose)
    if key:
        (ROOT/key).mkdir(exist_ok=True)
        (ROOT/key/"worker.pid").write_text(str(os.getpid()))
    return key
def restore_result(row):
    directory=ROOT/row["key"]
    file=directory/"result.json"
    if not file.exists():return False
    result=json.loads(file.read_text())
    text=f"H(r)<={result['height']}; every ordinary chart branch; {len(result['factors'])} plane factors; {len(result['hits'])} septuples"
    all_closed=False
    if (directory/"geometry.json").exists():
        geo=json.loads((directory/"geometry.json").read_text())
        excluded={k for k,v in geo.items() if 'excluded' in v or 'projection_certificate' in v or ('exceptional' in v and not v['exceptional']['hits'])}
        excluded.update(set(result['factors']) & component_exclusions(row).keys())
        shared=directory/"shared_596.json"
        if shared.exists():
            resolved=json.loads(shared.read_text())
            assert resolved["factor"] in geo and resolved["ordinary"]==0
            excluded.add(resolved['factor'])
            if str(shared) not in row["source"]:row["source"]+="; "+str(shared)
        all_closed=set(result['factors'])==excluded
        if all_closed:text=f'{len(excluded)} plane factors excluded at every height'
        elif excluded:text+=f"; {len(excluded)} factor(s) excluded at every height"
        if (directory/"ordinary.json").exists():
            ordinary=json.loads((directory/"ordinary.json").read_text())
            genera=[geo[k]["genus"]["low"] for k in ordinary if geo[k]["genus"]["exact"] and geo[k]["genus"]["abs_certificate"]]
            if genera:row["genus"]=f"{min(genera)} minimum among witnessed ordinary plane components"
    row["projection_search"]=text
    if 'search_status' in row:row['search_status']=('excluded_all_heights(' if all_closed else 'searched(')+text+')'
    if str(file) not in row["source"]:row["source"]+="; "+str(file)
    return True

def publish(key,summary=None):
    def act(rows):
        row=next(r for r in rows if r["family"]=="four marks" and r["key"]==key)
        if row["claimed_by"]!="refl":raise ValueError("ownership changed: "+key)
        assert restore_result(row)
        return True
    return join(act)
if __name__=="__main__":
    import sys
    for _ in range(int(sys.argv[1])):print(claim(30),flush=True)

