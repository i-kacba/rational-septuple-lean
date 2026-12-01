"""Classify direct low-genus factors and test every exceptional ordinary fibre."""
import json,sys
from pathlib import Path
from four_height import EXCLUDED,R,fmpq_mpoly,tag
from four_piezas_plane import make_chart,make
from four_genus import get_genus
from four_branch import absolute
from four_low_physical import guard_basis,factor_proof
from four_low_exceptions import exceptional_fibres
from four_low_queue import ROOT,publish,ledger_exclusions
from four_low_model import build

def read(path):return json.loads(Path(path).read_text())
def run(key):
    directory=ROOT/key;dest=directory/"geometry.json"
    exclusions=ledger_exclusions(key)
    if dest.exists():
        previous=read(dest)
        if all(k in exclusions or 'ledger_exclusion' not in v for k,v in previous.items()):return previous
    row=tuple(map(int,key.split(",")));data=build(key)
    _,X,D=make_chart();ch,n,d,fs=make(row,X,D)
    Fby={k:fmpq_mpoly(s,R) for k,s in data["forms"].items()}
    guards=guard_basis(X,D,n,d);ans={}
    for k,F in Fby.items():
        if k in exclusions:
            ans[k]=dict(ledger_exclusion=exclusions[k]);continue
        s=data["forms"][k]
        from four_piezas_equal_products import VERTICAL,RECIPROCAL,proofs
        if s in (VERTICAL,RECIPROCAL):
            genus=0 if s==VERTICAL else 1
            ans[k]=dict(genus=dict(low=genus,high=genus,exact=True,abs_certificate='line' if not genus else 'rank-zero elliptic model'),
                        projection_certificate=proofs()[s]);continue
        if F.degrees()[0]==0:
            from four_height import ratroots,fmpq_poly
            cf=F.to_dict()
            assert not ratroots(fmpq_poly([cf.get((0,j),0) for j in range(int(F.degrees()[1])+1)]))
            ans[k]=dict(excluded="vertical factor without rational r")
            continue
        old=Path("four_genera",k+".json")
        from four_genus_bound import high_genus_bound
        g=read(old) if old.exists() else (high_genus_bound(s) or get_genus(s))
        if not g["abs_certificate"]:g["abs_certificate"]=absolute(s)
        item=dict(genus=g)
        if g["low"]<=3:
            proof=factor_proof(F,fs,guards,data.get("pairs",{}).get(k));item["generic_h"]=proof
            if (not proof) or all(w["guard"] for w in proof):
                item["exceptional"]=exceptional_fibres(k,Fby,fs,row,(ch,n,d,fs,X,D))
        ans[k]=item
    dest.write_text(json.dumps(ans,indent=1))
    print(key,"geometry",[(k,v.get("genus",{}).get("low"),v.get("genus",{}).get("high"),"exceptional" in v) for k,v in ans.items()],flush=True)
    return ans
def ordinary(key,geo):
    from four_branch import data,lift,np
    directory=ROOT/key;dest=directory/"ordinary.json"
    if dest.exists():return read(dest)
    row=tuple(map(int,key.split(",")));model=read(directory/"model.json")
    found={};forms=model["forms"]
    exclusions=ledger_exclusions(key)
    for p in (37,61,83,101,127,151,179,211,251):
        todo=[k for k in forms if k not in found and k not in exclusions and "exceptional" not in geo[k] and "excluded" not in geo[k] and "projection_certificate" not in geo[k]]
        if not todo:break
        masks={k:data(s,p)==0 for k,s in forms.items()}
        count=sum(m.astype(int) for m in masks.values())
        for s in EXCLUDED:count+=data(s,p)==0
        for k in todo:
            r,t=np.where(masks[k] & (count==1))
            if len(r):
                sample=lift(row,model["choice"],p,r,t)
                if sample:found[k]=sample
    dest.write_text(json.dumps(found,indent=1))
    return found

def report(key):
    geo=run(key);ordinary(key,geo)
    if (ROOT/key/"result.json").exists():publish(key)
if __name__=="__main__":
    keys=sys.argv[1:] or [d.parent.name for d in sorted(ROOT.glob("*/model.json"))]
    for key in keys:report(key)

