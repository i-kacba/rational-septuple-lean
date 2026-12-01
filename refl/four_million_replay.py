"""Check coverage, mask provenance, old controls and each reported seven-entry tuple."""
from collections import Counter
import json
from fractions import Fraction
from itertools import combinations
from math import prod
from pathlib import Path
from four_height import EXCLUDED,R,fmpq_mpoly,load_rows,masks,root,tag
from sympy import primerange
from four_million import combined_mask
from four_vector_replay import parse
from four_piezas_plane import equations,pieces,regular,tuples

def read(f):return json.loads(Path(f).read_text())
def main():
    H=1000000;lookup=load_rows()
    factors={tag(s) for row in lookup.values() for _,s in row["factors"] if s not in EXCLUDED}
    base=Path("four_sieve_1000000_251")
    assert len(factors)==91 and {p.stem for p in base.glob("*.json")}==factors
    decoder=read("four_decode_1000000.json");assert set(decoder["rows"])==set(lookup)
    total=Counter();version=Counter();trace=[];pairs=0
    for key in sorted(factors):
        result=read(base/(key+".json"))
        assert result["height"]==H and result["prime_bound"]==251 and not result["vertical"]
        maskfile=base/(key+".mask")
        if "sieve" in result:
            mask=maskfile.read_text()
            assert result["mask_format"]==2 and mask==combined_mask(key)
            version["mixed prime powers"]+=1
        else:
            original=Path("four_sieve",key+".mask").read_text()
            if maskfile.exists():assert maskfile.read_text()==original
            else:
                assert key=="a14f69d834d85649" and result==read("four_elliptic_height.json")
                f=next(fmpq_mpoly(s,R) for v in lookup.values() for _,s in v["factors"] if tag(s)==key)
                assert original=="".join(f"{p} {masks(f,p)}\n" for p in primerange(3,252))
            version["odd-prime baseline"]+=1
        total.update(result["stats"]);pairs+=len(result["pairs"])
    for ky,info in lookup.items():
        row=tuple(map(int,ky.split(",")))
        assert any(0 in b and 7 in b for b in tuples(row)[1])
        rec=decoder["rows"][ky];assert not rec["free"]
        ids={tag(s) for _,s in info["factors"] if s not in EXCLUDED}
        assert set(rec["factors"])==ids
        expected={tuple(v) for key in ids for v in read(base/(key+".json"))["pairs"]}
        assert expected==set(map(tuple,rec["pairs"]))
        for z in rec["trace"]:
            if not isinstance(z,dict):continue
            t=list(map(Fraction,z["x"]))
            e=[1+t[i]*t[j] for i,j in combinations(range(7),2)]
            marks=all((regular([t[i] for i in v]) if typ=="R" else pieces(t,v))==0 for typ,v in equations(row))
            guards=bool(all(t) and len(set(t))==7 and all(e) and all(typ!="P" or prod(t[i] for i in sum(v,()))!=1 for typ,v in equations(row)))
            assert z["squares"]==sum(root(v) is not None for v in e) and z["ordinary"]==guards and z["marks"]==marks
            trace.append((ky,z["r"],z["k"],z["squares"],len(set(t)),all(t)))
    for f in Path("four_sieve").glob("*.json"):
        new=set(map(tuple,read(base/f.name)["pairs"]))
        for r,k in read(f)["pairs"]:
            a=Fraction(r);m,n=a.numerator,a.denominator
            excluded=[]
            for p,d,positive,negative in parse(combined_mask(f.stem)):
                yes=positive[m*pow(n,-1,d)%d] if n%p else negative[n*pow(m,-1,d)%d]
                if yes=="0":excluded.append(p)
            assert bool(excluded)==((r,k) not in new)
            print("old pair",r,k,"excluded at",excluded)
    print("rows",len(lookup),"factors",len(factors),"sieves",dict(version),"stats",dict(total),"exact pairs",pairs)
    print("original tuples",trace,"ordinary septuples",len(decoder["hits"]))

if __name__=="__main__":main()

