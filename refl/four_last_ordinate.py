"""Recover the common h as a rational function on a plane component."""
from flint import fmpz_mpoly,fmpz_mpoly_ctx
import json
from pathlib import Path
C=fmpz_mpoly_ctx.get(("h","k","r"));R=fmpz_mpoly_ctx.get(("k","r"))

def coefficients(s):
    f=fmpz_mpoly(s,C);data=[{} for _ in range(int(f.degrees()[0])+1)]
    for (i,j,k),v in f.to_dict().items():data[int(i)][j,k]=v
    return [R.from_dict(d) for d in data]

def primitive(a):
    while a and not a[-1]:a.pop()
    if not a:return a
    g=a[-1]
    for b in a[:-1]:
        if not b:continue
        g=g.gcd(b)
        if g==1:break
    return [f//g for f in a]

def linear(a,b):
    if len(a)<len(b):a,b=b,a
    while len(b)>2:
        while len(a)>=len(b):
            shift=len(a)-len(b)
            lead=a[-1]
            a=[v*b[-1]-(lead*b[j-shift] if j>=shift else 0) for j,v in enumerate(a)]
            a=primitive(a)
        a,b=b,a
    return b

def main():
    for key in ["0,565,586,606","0,564,601,606"]:
        data=json.loads(Path("four_last_"+key+".json").read_text())
        cache={}
        for rec in data:
            pair=rec["A"],rec["B"]
            if pair not in cache:
                a,b=map(coefficients,pair);v=linear(a,b)
                assert len(v)==2
                cache[pair]=(-v[0],v[1])
            n,d=cache[pair];f=fmpz_mpoly(rec["F"],R)
            if not d%f:
                print("higher common root",rec["id"],flush=True);continue
            for src in pair:
                cs=coefficients(src);h=cs[-1]%f;power=d%f
                for c in reversed(cs[:-1]):
                    h=(h*n+c*power)%f
                    power=(power*d)%f
                # Multivariate remainders give canonical reduction for a single generator.
                assert not h
            Path("four_last_map_"+rec["id"]+".json").write_text(json.dumps({"N":str(n),"D":str(d)}))
            print("map",rec["id"],len(n.to_dict()),len(d.to_dict()),flush=True)

if __name__=="__main__":main()
