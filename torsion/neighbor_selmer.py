from neighbor_model import *
from functools import lru_cache
from itertools import combinations
from math import gcd,isqrt

def loc_int(h,ell):
    assert h
    if ell==0:return int(h<0)
    return local_class(h,ell)

def scalar_class(n1,n2,B,C,disc,ell):
    if n2==0:return loc_int(n1,ell)
    tr=2*n1-B*n2; norm=n1*n1-B*n1*n2+C*n2*n2
    assert norm and loc_int(norm,ell)==0
    if not ell:return int(tr<0) if disc>0 else 0
    v=val(norm,ell)//2;vt=val(tr,ell) if tr else v+10
    scale=ell**min(v,vt);tr//=scale; norm//=scale*scale
    prec=16;pnum=p(norm)+p(f'O({ell}^{prec})');root=p.sqrt(pnum);rr=int(p.lift(root));values=[tr+2*rr,tr-2*rr];z=min((q for q in values if q),key=lambda q:val(q,ell))
    # At least one sign keeps the valuation small after common scaling.
    assert val(z,ell)<prec-4
    return loc_int(scale*z,ell)

def bound(idx,mod,debug=True,exact=False):
    roots,B,C=mod;disc=B*B-4*C
    bad=sorted({2,*(ell for a,b in combinations(roots,2) for ell in factors(a-b)),*(ell for r in roots for ell in factors(r*r+B*r+C)),*factors(disc)}); vb=[-1]+bad;n=len(vb);ca=BinarySpace();cb=BinarySpace();locations=[];print('model',idx,'S',bad)
    def mul(x,y):
        a,b=x;c,d=y;return a*c-C*b*d,a*d+b*c-B*b*d
    for ell in [0]+bad:
      gap={0:1,2:3}.get(ell,2);dc=loc_int(disc,ell);dspan=BinarySpace();dspan.add(dc); rows={};kb=BinarySpace();want=(2 if disc>0 else 1) if ell==0 else (4 if dc==0 else 3)+(2 if ell==2 else 0)
      def insert(c,z):
        b=sum(t<<(j*gap) for j,t in enumerate(c));
        for k in sorted(rows,reverse=True):
            if b>>k&1:r,t=rows[k];b^=r;z=mul(z,t)
        if b:rows[b.bit_length()-1]=(b,z)
        else:
            if len(kb)==gap-len(dspan):return
            v=scalar_class(*z,B,C,disc,ell);kb.add(dspan.reduce(v))
      def rpoint(x0):
        h=x0*x0+B*x0+C;yy=prod(x0-r for r in roots)*h
        if yy:
            if loc_int(yy,ell):return
            c=[loc_int(x0-r,ell) for r in roots]
        else:c=[loc_int(x0-r if r!=x0 else prod(x0-s for s in roots if s!=r)*h,ell) for r in roots]
        insert(c,(x0,-1))
      for r in roots:rpoint(r)
      nc=lambda:len(rows)+len(kb)
      if ell==0:
        centers=roots+([(-B+isqrt(disc))//2,(-B-isqrt(disc))//2] if disc>0 else []);centers=sorted(centers)
        for a,b in zip(centers,centers[1:]):rpoint((a+b)//2)
      elif nc()<want:
        depth=max([val(a-b,ell) for a,b in combinations(roots,2)]+[val(r*r+B*r+C,ell) for r in roots]+[val(disc,ell)])+5;centers=roots+[0,-B//2];
        if dc==0:
           vv=val(disc,ell)//2;root=int(p.lift(p.sqrt(p(disc)+p(f'O({ell}^{depth+vv+3})'))));centers+=[(-B+root)//2,(-B-root)//2] if ell==2 else [(k*pow(2,-1,ell**(depth+1)))%(ell**(depth+1)) for k in [-B+root,-B-root]]
        for d in range(depth+1):
          for r in centers:
            for k in range(1,max(32,ell)):
                if k%ell:rpoint(r+k*ell**d)
                if nc()>=want:break
            if nc()>=want:break
          if nc()>=want:break
      if nc()>want:raise ValueError((ell,'dimension overflow',len(rows),len(kb),want))
      if debug:print('place',ell,'local',nc(),want,'projection',len(rows),'kernel',len(kb),flush=True)
      if nc()<want:continue
      pr=BinarySpace();pr.rows={k:v[0] for k,v in rows.items()};cols=[pr.reduce(loc_int(v,ell)<<(i*gap)) for i in range(3) for v in vb];
      for k in range(3*gap):ca.add(sum(((c>>k)&1)<<i for i,c in enumerate(cols)))
      locations.append((ell,gap,rows,kb,dspan));cols=[kb.reduce(dspan.reduce(loc_int(v,ell))) for v in vb];
      for k in range(gap):cb.add(sum(((c>>k)&1)<<i for i,c in enumerate(cols)))
    # The rational representative of a norm-square K-class is defined modulo disc.
    di=3*n-len(ca);dk=n-len(cb)-1;print('projected bound',di,'kernel bound',dk,'rank <=',di+dk-3,flush=True)
    if exact:return vb,locations,ca
    return di+dk-3

if __name__=='__main__':
 for idx,m in level1():bound(idx,m)
