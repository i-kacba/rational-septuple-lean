"""Compare primitive-PRS factors with FLINT and verify a hard case by specialization."""
import sys,json,time
from pathlib import Path
from math import prod
from fractions import Fraction
from four_piezas_plane import make_chart,make
from four_height import EXCLUDED,tag
from four_factored_resultant import factored_resultant
from four_low_queue import ROOT

def main():
    key=sys.argv[1];row=tuple(map(int,key.split(",")))
    _,X,D=make_chart();ch,n,d,fs=make(row,X,D)
    forms={}
    for a in fs[0]:
        for b in fs[1]:
            t=time.monotonic();rec=factored_resultant(a,b,"h");assert rec
            print(key,"primitive PRS",round(time.monotonic()-t,3),"degrees",a.degrees(),b.degrees(),flush=True)
            for f,mul in rec:
                if str(f) not in EXCLUDED:forms[tag(str(f))]=str(f)
            special=[]
            for r in (-3,2,3,7):
                aa=a.subs({"r":r});bb=b.subs({"r":r})
                if aa.degrees()[0]!=a.degrees()[0] or bb.degrees()[0]!=b.degrees()[0]:continue
                rr=aa.resultant(bb,"h")
                if not rr:continue
                obs={ij[1]:int(c) for ij,c in rr.to_dict().items()}
                got=prod(f.subs({"r":r})**m for f,m in rec)
                exp={ij[0]:int(c) for ij,c in got.to_dict().items()}
                assert set(obs)==set(exp)
                j=next(iter(obs))
                assert all(obs[i]*exp[j]==exp[i]*obs[j] for i in obs)
                special.append(str(Fraction(obs[j],exp[j])))
            assert len(special)>=2 and len(set(special))==1
    print(key,"exact specializations passed, factors",len(forms),flush=True)
    file=ROOT/key/"model.json"
    if file.exists():assert set(forms)==set(json.loads(file.read_text())["forms"])
    else:
        dest=ROOT/key/"prs.json"
        dest.write_text(json.dumps(dict(row=key,choice=ch,forms=forms,systems=[[str(f) for f in side] for side in fs])))
if __name__=="__main__":main()

