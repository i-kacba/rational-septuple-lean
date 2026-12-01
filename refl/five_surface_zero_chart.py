"""Project x0=0 through its rational regular-triple chart and two residual equations."""
import json
import sys
from itertools import combinations
from math import prod
from pathlib import Path
from flint import nmod_mpoly_ctx as FC
from five_surface_plane import fraction,sym
from five_surface_genus import bound,univar
from five_surface_product import gradient
from flint import nmod_mat as Mat

def setup(row,ctx):
    b,u,v=ctx.gens(); one=ctx.constant(1); zero=ctx.constant(0)
    x=[(zero,one),(b,one),fraction(u*u-1,b),fraction((u+b)**2-1,b)]
    if row[1][1]==[0,1,4,5]:
        x += [fraction(v*v-1,b),fraction((v+b)**2-1,b)];used=(0,1)
    else:
        P=u*u-1; t,d=fraction(v*v+P-2*b*v,v*v-P); s=u*t+b*d+v*(t-d)
        x += [fraction(s*s-d*d,b*d*d),fraction(t*t-d*d,b*d*d)]
        used=(0,next(i for i,(_,bb) in enumerate(row) if bb==[0,1,2,4,5]))
    def residual(block):
        vals=[x[i] for i in block if i not in (0,6)]
        e=sym(vals,one)+[zero]*6;d,s,t,w,h,j=e[:6]
        if 6 not in block:
            return [(s-j)**2-4*d*(d+t+h)]
        return [(d-h)**2,-2*((d+h)*s+2*d*w),s*s-4*d*(d+t+h)]
    def primitive(eq):
        g=eq[0]
        for h in eq[1:]:g=g.gcd(h)
        return [f//g for f in eq]
    return x,[primitive(residual(bb)) if 6 in bb else residual(bb) for i,(_,bb) in enumerate(row) if i not in used]

def eliminate(qs):
    singles=[s[0] for s in qs if len(s)==1];quad=[s for s in qs if len(s)>1]
    (a,b,c),(d,e,f)=quad[:2]; B=a*e-b*d; C=a*f-c*d
    norm=C*C-B*(b*f-c*e)
    if singles:return norm,singles[0],B,C
    h,j,k=quad[2];return norm,a*(e*k-f*j)-b*(d*k-f*h)+c*(d*j-e*h),B,C

def evalx(x,b,u,v,p):
    vals=[]
    for a,d in x:
        z=int(d(b,u,v));
        if not z:return
        vals.append(int(a(b,u,v))*pow(z,-1,p)%p)
    return vals

def project(key,row,p,cap,fixed=0):
    F=FC.get(('b','u','v'),p); plane=FC.get(('b','u'),p)
    x,qs=setup(row,F);A,D,B,C=eliminate(qs)
    guards=[d for _,d in x]+[n for n,_ in x[1:]]
    for (n,d),(m,e) in combinations(x,2):guards+=[n*e-m*d,n*m+d*e]
    def pieces(pol):
        return [f for f,_ in pol.factor()[1] if all(g%f for g in guards)]
    left,right=pieces(A),pieces(D)
    print(json.dumps(dict(row=key,step='project',left=[list(map(int,f.degrees())) for f in left],right=[list(map(int,f.degrees())) for f in right])),flush=True)
    table={};image_factors={}
    for i,f in enumerate(left):
        for j,g in enumerate(right):
            dx,dy,dz=f.degrees();ex,ey,ez=g.degrees()
            if (dx+dy)*ez+(ex+ey)*dz>cap:continue
            if f==g:continue
            elim=f.resultant(g,2) if dz and ez else (f if not dz else g)
            if not elim:continue
            plane_eq=plane.from_dict({ij[:2]:c for ij,c in elim.to_dict().items()})
            factors=[h for h,_ in plane_eq.factor()[1]]
            image_factors[i,j]=factors
            for h in factors:
                if max(h.degrees())<4 or min(h.degrees())<1:continue
                table.setdefault(str(h),[]).append((i,j))
    blocks=[b for _,b in row]
    for expr,origins in table.items():
        from flint import nmod_mpoly
        H=nmod_mpoly(expr,plane); db,du=H.derivative(0),H.derivative(1);hit=None
        for b in range(1,p):
            hu=H.subs({'b':b})
            if not hu:continue
            for u,_ in univar(hu,1,p).roots():
                u=int(u)
                if not (db(b,u) or du(b,u)):continue
                for i,j in origins:
                    rivals=[h for h in image_factors[i,j] if h!=H and not h(b,u)]
                    f=left[i].subs({'b':b,'u':u});g=right[j].subs({'b':b,'u':u})
                    G=f.gcd(g)
                    if not G or G.is_constant():continue
                    from flint import nmod_poly
                    roots=nmod_poly([int(G.to_dict().get((0,0,k),0)) for k in range(G.degrees()[2]+1)],p).roots()
                    for v,_ in roots:
                        v=int(v);point=evalx(x,b,u,v,p);den=int(B(b,u,v))
                        if point is None or not den:continue
                        f0,g0=left[i],right[j]
                        sj=[[int(h.derivative(d)(b,u,v)) for d in range(3)] for h in (f0,g0)]
                        if Mat(sj,p).rank()!=2:continue
                        if any(Mat(sj+[[int(h.derivative(0)(b,u)),int(h.derivative(1)(b,u)),0]],p).rank()!=3 for h in rivals):continue
                        point.append(-int(C(b,u,v))*pow(den,-1,p)%p)
                        if len(set(point))!=7 or any((1+a*z)%p==0 for a,z in combinations(point,2)):continue
                        from five_surface_product import regular
                        if any(regular([point[z] for z in bb],1)%p for bb in blocks):continue
                        mat=[gradient(point,bb) for bb in blocks]+[[1,0,0,0,0,0,0]]
                        if Mat(mat,p).rank()!=6:continue
                        # An etale projection onto either plane coordinate guarantees a nonconstant image at this germ.
                        tangent=any(Mat(mat+[[int(j==t) for j in range(7)]],p).rank()==7 for t in (1,2,3))
                        if not tangent:continue
                        hit=dict(b=b,u=u,v=v,x=point,charts=[i,j]);break
                    if hit:break
                if hit:break
            if hit:break
        if hit:
            data=dict(p=p,row=key,fixed_label=fixed,step='certificate',bidegree=list(map(int,H.degrees())),point=hit,plane=expr,projections=[bound(H,i,p) for i in range(2)])
            print(json.dumps(data),flush=True)

if __name__=='__main__':
    rows=json.loads(Path('five_surface_rows.json').read_text()); index=int(sys.argv[1])
    stride=int(sys.argv[2]) if len(sys.argv)>2 else 3
    p=int(sys.argv[3]) if len(sys.argv)>3 else 101
    cap=int(sys.argv[4]) if len(sys.argv)>4 else 2000
    fixed=int(sys.argv[5]) if len(sys.argv)>5 else 0
    for k,row in list(rows.items())[index::stride]:
        if fixed==1:row=[(m,sorted(1-i if i in (0,1) else i for i in bb)) for m,bb in row]
        project(k,row,p,cap,fixed)
