"""Check the sole unguarded linear eliminant over Q(r) by exact substitution and gcd."""
from four_height import load_rows,tag
from four_piezas_plane import *
from flint import fmpq_mpoly
def ordinate(f,n,d):
    rr=f.context();degree=int(f.degrees()[1]);co={}
    for (i,j,k),c in f.to_dict().items():co.setdefault(int(j),{})[i,0,k]=c
    return sum((rr.from_dict(v)*n**j*d**(degree-j) for j,v in co.items()),start=rr.constant(0))
def main():
    rr,X,D=make_chart();h,k,r=rr.gens();key='59882c3d5bd2bf63';out={}
    for ky,info in load_rows().items():
        if not any(tag(s)==key for _,s in info['factors']):continue
        row=tuple(map(int,ky.split(',')));ch,n,d,fs=make(row,X,D)
        mod=next(s for _,s in info['factors'] if tag(s)==key);F=fmpq_mpoly(mod,rr);N=-F.subs({'k':0});T=F.derivative('k')
        fun=lambda z:ordinate(z,N,T)
        sides=[prod((fun(f) for f in side),start=rr.constant(1)) for side in fs];g=sides[0].gcd(sides[1])
        common=[(f,e) for f,e in g.factor()[1] if f.degrees()[0]>0]
        guards=[D,d,n,*X[1:7],*[a-b for a,b in combinations(X[1:7],2)],*[D+a*b for a,b in combinations(X[1:7],2)],*[n-z*d for z in X[1:7]],*[D*d+n*z for z in X[1:7]]]
        causes=[[str(f),next((i for i,z in enumerate(guards) if not fun(z)%f),None)] for f,e in common]
        out[ky]=dict(common=causes,direct_guard=next((i for i,z in enumerate(guards) if not fun(z)),None));print(ky,out[ky],flush=True)
    Path('four_low_factors.json').write_text(json.dumps(out))
if __name__=='__main__':main()
