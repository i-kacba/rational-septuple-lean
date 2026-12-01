"""Recover every rational last coordinate on surviving fibres and validate with original guards."""
from four_height import load_rows,tag,EXCLUDED,ratroots,root
from four_piezas_plane import *
from flint import fmpq_poly
def fr(q):return Fraction(int(q.numerator),int(q.denominator))
def fl(q):return fmpq(q.numerator,q.denominator)
def hpoly(P,r,k):
    V=P.subs({'r':fl(r),'k':fl(k)})
    return fmpq_poly([V.to_dict().get((j,0,0),0) for j in range(int(V.degrees()[0])+1)])
def coordinates(r,k,h):
    p=r*r-1;q=(2*r-1)/(r-1)**2;M=p*q;D0=(k+q)*(1+p*k)
    if not k or M==1 or h*h==D0:return
    v=(D0*M-h*h)/(h*h-D0);A=v/k
    if not root(A):return
    s=root(A);S=2*((1+M+2*q)*(A+p)+(1+M+2*p)*(v+q/k))/(1-M)**2
    diff=2*h*(1+v)/(k*(M-1))
    return [(S+diff)/(2*s),(S-diff)/(2*s),s,p/s,v/s,q/(k*s)]
def forward(x):
    e,f,a,b,c,d=x;p=a*b;q=c*d;M=p*q
    r=(1+2*p+M)/(M-1);k=c/a;h=k*(M-1)*a*(e-f)/(2*(1+a*c))
    return r,k,h
def audit(rr,X,D):
    sample=json.loads(Path('four_dyadic_seeds.json').read_text());count=0;ok=set()
    for typ,core,zs in sample:
        if typ!='P':continue
        x=list(map(Fraction,core));r,k,h=forward(x);y=coordinates(r,k,h);assert y==x or y==[-v for v in x]
        arg=(fl(h),fl(k),fl(r));scale=root(fr(D(*arg)));assert scale
        val=[fr(z(*arg))/scale for z in X[1:7]];assert val==x or val==[-v for v in x]
        if count<4:
            z=Fraction(17,19);pts=[z,*val,0]
            for mask in combinations(range(7),4):
                B=tuple(sorted((*mask,7)));abc=ABC(B,X,D);a,b,c=[fr(v(*arg)) for v in abc];V=z*scale
                assert (a*V**2+b*V+c)==scale**4*regular([pts[i] for i in mask])
            for mask in combinations(range(7),5):
                abc=ABC(mask,X,D);a,b,c=[fr(v(*arg)) for v in abc];V=z*scale
                assert (a*V**2+b*V+c)==scale**10*regular([pts[i] for i in mask])
        count+=1
    return count
def main(height=100000):
    rr,X,D=make_chart();print('Piezas catalogue chart round trips',audit(rr,X,D),flush=True)
    records={};hits=[];rows=load_rows()
    base=Path('four_sieve' if height==100000 else f'four_sieve_{height}_251')
    for ky,info in rows.items():
        key=tuple(map(int,ky.split(',')));forms=sorted({s for deg,s in info['factors'] if s not in EXCLUDED})
        if any(not (base/(tag(s)+'.json')).exists() for s in forms):continue
        pairs=set()
        for s in forms:
            res=json.loads((base/(tag(s)+'.json')).read_text())
            assert not res['vertical'] and res['height']==height
            pairs.update(tuple(map(Fraction,v)) for v in res['pairs'])
        trace=[];candidates=0;free=[]
        if pairs:
            ch,n,d,fs=make(key,X,D)
            assert list(ch)==info['choice']
            for r,k in sorted(pairs):
                g=None
                for eq in fs:
                    f=prod((hpoly(z,r,k) for z in eq),start=fmpq_poly([1]))
                    g=f if g is None else g.gcd(f)
                if not g:free.append([str(r),str(k)]);continue
                for h in ratroots(g):
                    xs=coordinates(r,k,h);arg=(fl(h),fl(k),fl(r));den=fr(d(*arg));scale=root(fr(D(*arg)))
                    if xs is None or not den or not scale:
                        trace.append([str(r),str(k),str(h),'chart or scale']);continue
                    xs=[fr(n(*arg))/den/scale,*[fr(z(*arg))/scale for z in X[1:7]]]
                    edges=[1+x*y for x,y in combinations(xs,2)];checks=[root(a) is not None for a in edges]
                    guard=all(xs) and len(set(xs))==7 and all(edges) and all(typ!='P' or prod(xs[i] for i in sum(b,()))!=1 for typ,b in equations(key))
                    marks=all((regular([xs[i] for i in b]) if typ=='R' else pieces(xs,b))==0 for typ,b in equations(key))
                    candidates+=1;trace.append(dict(r=str(r),k=str(k),h=str(h),ordinary=bool(guard),distinct=len(set(xs)),nonzero=all(xs),marks=marks,squares=sum(checks),x=list(map(str,xs))))
                    if guard and marks and all(checks):hits.append(dict(key=ky,x=list(map(str,xs)),roots=[str(root(a)) for a in edges]))
        records[ky]=dict(factors=list(map(tag,forms)),pairs=[list(map(str,v)) for v in sorted(pairs)],trace=trace,free=free,candidates=candidates)
    dest=Path('four_decode.json' if height==100000 else f'four_decode_{height}.json')
    dest.write_text(json.dumps(dict(rows=records,hits=hits),indent=1));print(len(records),'rows;',sum(len(r['pairs']) for r in records.values()),'square-class pairs;',sum(r['candidates'] for r in records.values()),'physical candidates;',len(hits),'septuples;',sum(len(r['free']) for r in records.values()),'free fibres',flush=True)
if __name__=='__main__':main(int(sys.argv[1]) if len(sys.argv)>1 else 100000)
