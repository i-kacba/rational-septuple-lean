from neighbor_selmer import *
from itertools import product

# Kernel of a GF(2) matrix whose independent echelon rows are held in BinarySpace.
def null_basis(space,dim):
    out=[]
    for j in range(dim):
        if j in space.rows:continue
        v=1<<j
        for k,row in sorted(space.rows.items()):
            if (v&row).bit_count()%2:v^=1<<k
        out.append(v)
    return out

def sf_value(mask,vb):return prod(v for j,v in enumerate(vb) if mask>>j&1)

def reduced_image(idx,groups,rec):
    mod,tags,qt=rec;roots,B,C=mod;draw=B*B-4*C;d=sf(F(draw));s=isqrt(draw//d);vb,locs,ca=bound(idx,mod,False,True);n=len(vb)
    pbase=null_basis(ca,3*n);masks=[0]
    for b in pbase:masks += [v^b for v in masks]
    qs=BinarySpace();ambient=sum(loc[1] for loc in locs)
    for v in vb:
        block=0;g0=0
        for ell,gap,rows,kb,ds in locs:block|=kb.reduce(ds.reduce(loc_int(v,ell)))<<g0;g0+=gap
        qs.add(block)
    image=BinarySpace();lifted=0;errors=0;solves={};accepted=[]
    for mask in masks:
        fieldmask=(1<<n)-1;ms=[(mask>>(i*n))&fieldmask for i in range(3)];cs=[sf_value(m,vb) for m in ms];Qval=sf_value(ms[0]^ms[1]^ms[2],vb)
        if Qval not in solves:
            if Qval==1:A,bb=1,0
            else:
                q=p.qfsolve(p.matdiagonal([1,-d,-Qval]));
                if len(q)==0:solves[Qval]=None;continue
                A,bb,c0=map(int,q);assert A*A-d*bb*bb==Qval*c0*c0 and c0
                h=gcd(A,bb);A//=h;bb//=h
            solves[Qval]=(s*s*A+s*bb*B,2*s*bb)
        z=solves[Qval]
        if z is None:continue
        off=0;res=0
        for ell,gap,rows,kb,dspan in locs:
            pr=sum(loc_int(c,ell)<<(j*gap) for j,c in enumerate(cs));z1,z2=z
            for k in sorted(rows,reverse=True):
                if pr>>k&1:
                    key,(n1,n2)=rows[k];pr^=key;z1,z2=z1*n1-C*z2*n2,z1*n2+z2*n1-B*z2*n2
            assert pr==0
            rc=scalar_class(z1,z2,B,C,draw,ell);res|=kb.reduce(dspan.reduce(rc))<<off;off+=gap
        if qs.reduce(res):continue
        lifted+=1;hgroups=[0]*3
        for t,m in zip(tags,ms):hgroups[t]^=m
        hgroups[qt]^=ms[0]^ms[1]^ms[2];assert not hgroups[0]^hgroups[1]^hgroups[2];image.add(hgroups[0]+(hgroups[1]<<n));accepted.append((ms,hgroups))
    assert lifted and lifted&(lifted-1)==0
    print('neighbor',idx,'full projected dimension',lifted.bit_length()-1,'dual image dimension',len(image),flush=True)
    return accepted,vb

def original_diag(vb,ca,groups):
    n=len(vb);V=null_basis(ca,4*n);masks=[0]
    for v in V:masks += [m^v for m in masks]
    seen=[]
    for m in masks:
        ms=[m>>(i*n)&((1<<n)-1) for i in range(4)];ms += [reduce(int.__xor__,ms),0];
        if all(ms[i]==ms[j] for i,j in groups):seen.append(ms)
    return seen

if __name__=='__main__':
    vb0,ca0=compute(False)
    for idx,groups,rec in level1(True):
        old=original_diag(vb0,ca0,groups);print('original',idx,'kernel dimension',len(old).bit_length()-1,flush=True);act,vb=reduced_image(idx,groups,rec);n=len(vb)
        # Original infinity is in group i2. For that pair the normalized class is 1.
        i2=next(j for j,gr in enumerate(groups) if 5 in gr);j,k=[i for i in range(3) if i!=i2];lifted=set()
        for ms,h in act:
            v=[1]*6
            for r in groups[j]:v[r]=sf_value(h[k],vb)
            for r in groups[k]:v[r]=sf_value(h[j],vb)
            lifted.add(tuple(v))
        oo={tuple(sf_value(mask,vb0) for mask in m) for m in old};print('dual image in original?',lifted<=oo,'kernel',len(oo),'image size',len(lifted),'intersection',len(lifted&oo),flush=True)
