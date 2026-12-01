"""Run the million-height projection on all claimed rows, with exact fibre recovery."""
import argparse
import json
from pathlib import Path
import subprocess
from four_height import R, factor_fibres, fmpq_mpoly, searchable_forms, tag

def combined_mask(key):
    by_p={}
    for line in Path("four_sieve",key+".mask").read_text().splitlines():
        p,m=line.split();by_p[int(p)]=m
    for line in Path("four_physical",key+".mask").read_text().splitlines():
        p,m=line.split();p=int(p)
        by_p[p]="".join("1" if a==b=="1" else "0" for a,b in zip(by_p[p],m,strict=True))
    for item in json.loads(Path("four_prime_power",key+".json").read_text()):
        p,m=item["p"],item["mod"];old=by_p.get(p,"1"*(p+1))
        finite=set(item["finite"]);inverse=set(item["inverse"])
        a="".join("1" if i in finite and old[i%p]=="1" else "0" for i in range(m))
        b="".join("1" if i in inverse and old[-1]=="1" else "0" for i in range(m))
        by_p[p]=f"{m} {a} {b}"
    return "".join(f"{p} {s}\n" for p,s in sorted(by_p.items()))

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--shard",type=int,default=0)
    parser.add_argument("--shards",type=int,default=1)
    args=parser.parse_args()
    base=Path("four_sieve_1000000_251")
    base.mkdir(exist_ok=True)
    forms=searchable_forms()
    for ix,s in enumerate(sorted(forms,key=lambda s:tag(s))):
        k=tag(s);dest=base/(k+".json")
        if ix%args.shards!=args.shard:continue
        if dest.exists():
            saved=json.loads(dest.read_text())
            if "sieve" not in saved or saved.get("mask_format")==2:continue
        masks=base/(k+".mask")
        masks.write_text(combined_mask(k))
        H=10**6
        proc=subprocess.run(["./four_vector_sieve",str(H),str(H),str(masks)],check=True,text=True,capture_output=True)
        result=factor_fibres(fmpq_mpoly(s,R),H,251,proc.stdout)
        result["sieve"]="trihomogeneous physical chart and prime powers"
        result["mask_format"]=2
        dest.write_text(json.dumps(result))
        print(k,result,flush=True)

if __name__=="__main__":
    main()
