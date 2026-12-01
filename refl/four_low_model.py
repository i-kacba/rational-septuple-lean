"""Build the guarded Piezas eliminant of a row with an explicit spare recovery."""
import fcntl,json,sys,time
from pathlib import Path
from four_height import EXCLUDED,tag
from four_piezas_plane import make_chart,make,tuples
from four_low_queue import ROOT
from four_factored_resultant import factored_resultant

def build(key):
    path=ROOT/key/"model.json"
    if path.exists():return json.loads(path.read_text())
    with (path.parent/'model.lock').open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX)
        if path.exists():return json.loads(path.read_text())
        return build_uncached(key,path)

def build_uncached(key,path):
    row=tuple(map(int,key.split(",")));rr,X,D=make_chart()
    model=make(row,X,D)
    if not model:raise ValueError("no guarded spare recovery")
    ch,n,d,fs=model
    assert len(tuples(row)[1])==3 and len(fs)==2
    if ch[0]=='quadratic' and [len(side) for side in fs]==[1,1] and min(side[0].degrees()[0] for side in fs)>=12:
        from four_interpolated_resultant import run
        return run(key)
    forms={};start=time.monotonic();pairs={};removed=set()
    grids={}
    for i,a in enumerate(fs[0]):
        for j,b in enumerate(fs[1]):
            m,n1=a.degrees()[0],b.degrees()[0]
            if m*n1>=80:
                from four_interpolated_resultant import interpolate
                directory=path.parent/('pair-'+tag(str(a)+'\n'+str(b)));directory.mkdir(exist_ok=True)
                item=(json.loads((directory/'model.json').read_text()) if (directory/'model.json').is_file()
                      else interpolate(key,directory,ch,[[a],[b]]))
                grids[f'{i},{j}']=str(directory/'model.json')
                removed.update(item['removed_plane_guards'])
                for k,s in item['forms'].items():
                    forms[k]=s;pairs.setdefault(k,[]).append([i,j,item['pairs'][k][0][2]])
                continue
            rem=factored_resultant(a,b,"h");assert rem is not None
            for f,mul in rem:
                source=str(f)
                if source not in EXCLUDED:
                    k=tag(source);forms[k]=source;pairs.setdefault(k,[]).append([i,j,int(mul)])
                else:removed.add(source)
    result=dict(row=key,choice=ch,forms=forms,pairs=pairs,removed_plane_guards=sorted(removed),algorithm="primitive PRS",systems=[[str(f) for f in side] for side in fs],
                build_seconds=round(time.monotonic()-start,2))
    if grids:result.update(algorithm='primitive PRS and exact integer interpolation',interpolated_pairs=grids)
    tmp=path.with_suffix('.tmp');tmp.write_text(json.dumps(result));tmp.replace(path)
    print(key,"model",len(forms),result["build_seconds"],flush=True)
    return result
if __name__=="__main__":build(sys.argv[1])

