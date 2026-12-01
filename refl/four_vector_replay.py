"""Cross-check projective masks, including prime powers, against direct primitive fractions."""
from fractions import Fraction
from math import gcd
from pathlib import Path
from random import Random
from subprocess import check_output
from tempfile import TemporaryDirectory
from four_million import combined_mask

def parse(text):
    constraints=[]
    for line in text.splitlines():
        p,*fields=line.split();p=int(p)
        if len(fields)==1:
            s=fields[0];constraints.append((p,p,s[:-1],s[-1]+"0"*(p-1)))
        else:
            m,a,b=fields;constraints.append((p,int(m),a,b))
    return constraints

def brute(H,Q,constraints):
    out=set()
    for b in range(1,Q+1):
        for a in range(-H,H+1):
            if gcd(a,b)!=1:continue
            for p,m,pos,neg in constraints:
                ok=pos[(a*pow(b,-1,m))%m] if b%p else neg[(b*pow(a,-1,m))%m]
                if ok=="0":break
            else:out.add((a,b))
    return out

def main():
    H,Q=173,108;rng=Random(3447)
    primes=[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89]
    masks=[]
    for mode in range(5):
        a,b=["".join("1" if rng.randrange(3) else "0" for _ in range(128)) for _ in (0,1)]
        rows=[f"2 128 {a} {b}"]
        for p in primes:
            s="".join("1" if rng.randrange(40) else "0" for _ in range(p+1))
            rows.append(f"{p} {s}")
        masks.append("\n".join(rows))
    for f in sorted(Path("four_sieve").glob("*.mask"))[::8]:masks.append(combined_mask(f.stem))
    with TemporaryDirectory(dir=".") as d:
        path=Path(d)/"input.mask"
        for i,s in enumerate(masks):
            path.write_text(s)
            got={tuple(map(int,l.split())) for l in check_output(["./four_vector_sieve",str(H),str(Q),str(path)],text=True).splitlines()}
            assert got==brute(H,Q,parse(s))
            if i<5:assert any(a%2 for a,b in got) and any(b%2==0 for a,b in got)
    print(len(masks),"complete mixed-mask boxes agree with direct projective fraction enumeration")

if __name__=="__main__":main()
