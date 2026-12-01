"""Simultaneous exchange of the two board pairs sends (r,k) to (r/(r-1),1/k)."""
from four_genus import *
def quotient(s,diagonal=False):
    f=fmpq_mpoly(s,R);dk,dr=map(int,f.degrees())
    # First compare relative values under the birational involution at two safe inputs.
    def ratio(a,b):
        x=f(b,a)
        if diagonal:
            # The diagonal map preserves w=(r^2-1)k. Test exact divisibility below.
            return 1
        y=f(fmpq(1,b),fmpq(a,a-1))*b**dk*(a-1)**dr
        return y/x if x else None
    if len(set(ratio(a,b) for a,b in [(3,2),(4,3),(5,7)]))!=1:return
    # t=1-2/r, w=(k-1)/((k+1)t); the involution negates t and fixes w.
    w,t=R.gens();numK=1+t*w;denK=1-t*w;denR=1-t
    if diagonal:
        numK=w*(1-t)**2;denK=4-(1-t)**2
        # Compare numerically after clearing *primitive* ordinate content.
        z=fmpq(3);z1=z/(z-1);b=fmpq(2);d0=(z*z-1)/(z1*z1-1)
        ratios=[f(b0,z)/f(b0*d0,z1) for b0 in (2,3,7) if f(b0*d0,z1)]
        if len(set(ratios))!=1:return
    g=sum(c*numK**i*denK**(dk-i)*2**j*denR**(dr-j) for (i,j),c in f.to_dict().items())
    reduced=[v for v,e in g.factor()[1] if v.degrees()[0]>0 and v not in (denK,-denK)]
    if len(reduced)!=1:return
    A=reduced[0];co=A.to_dict()
    if any(j%2 for i,j in co):return
    F=R.from_dict({(i,j//2):c for (i,j),c in co.items()});return str(F)
def main():
    rows=load_rows();places=json.loads(Path('four_branch.json').read_text());forms={s for ky,info in rows.items() for _,s in info['factors'] if tag(s) in places[ky]};out={}
    for s in sorted(forms,key=len):
        t=quotient(s)
        if t:
            genus=get_genus(t);out[tag(s)]=dict(F=t,degree=list(map(int,fmpq_mpoly(t,R).degrees())),genus=genus);print(tag(s),genus['low'],genus['high'],flush=True)
    Path('four_swap.json').write_text(json.dumps(out));out={}
    for s in sorted(forms,key=len):
        t=quotient(s,True)
        if t:
            genus=get_genus(t);out[tag(s)]=dict(F=t,degree=list(map(int,fmpq_mpoly(t,R).degrees())),genus=genus);print('diagonal',tag(s),genus['low'],genus['high'],flush=True)
    Path('four_diagonal.json').write_text(json.dumps(out))
if __name__=='__main__':main()
