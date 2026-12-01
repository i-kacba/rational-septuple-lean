"""Search for the simultaneous board-pair interchange k -> q/(p*k) over fixed r."""
from four_genus import *
from flint import fmpq
def reciprocal(s):
    f=fmpq_mpoly(s,R);d=int(f.degrees()[0])
    if d%2:return
    g=f.subs({'r':3}).to_dict();v=Fraction(5,32)
    co=[Fraction(str(g.get((i,0),0))) for i in range(d+1)]
    if not co[0] or not co[-1] or any(co[d-i]*co[0]!=co[i]*v**i*co[-1] for i in range(d+1)):return
    rr=fmpq_mpoly_ctx.get(('k','u','r'));k,u,r=rr.gens();F=rr.from_dict({(i,0,j):c for (i,j),c in f.to_dict().items()})
    q=2*r-1;den=(r*r-1)*(r-1)**2;g=F.resultant(den*(k*k-u*k)+q,'k');fac=[(p,e) for p,e in g.factor()[1] if p.degrees()[1]>0]
    if len(fac)!=1 or fac[0][1]!=2:return
    z=R.from_dict({(i,j):c for (_,i,j),c in fac[0][0].to_dict().items()})
    assert int(z.degrees()[0])==d//2
    return str(z)
def main():
    rows=load_rows();places=json.loads(Path('four_branch.json').read_text());forms={s for ky,info in rows.items() for _,s in info['factors'] if tag(s) in places[ky]};out={}
    for s in sorted(forms,key=len):
        t=reciprocal(s)
        if t:
            genus=get_genus(t);out[tag(s)]=dict(F=t,genus=genus);print(tag(s),genus['low'],genus['high'],flush=True)
    Path('four_quotient.json').write_text(json.dumps(out))
if __name__=='__main__':main()
