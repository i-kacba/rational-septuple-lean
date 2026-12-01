"""Smooth modular sample search for single blocks, DKMS and Piezas marks."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
from math import prod

from reflection import (BLOCKS, ORBITS, V, canonical, dkms_blocks, dkms_marks,
                        encode, pairings, piezas_blocks, piezas_key, piezas_marks,
                        square_bound, star_key)
from six_block_modular import rank_mod


def fint(p, tau):
    sqs={r*r % p for r in range(1,p)}
    if (1+tau*tau)%p not in sqs:
        return
    groups=[]
    for i in range(1,p):
        d=(1+tau*i)%p
        if d not in sqs:
            continue
        j=((tau-i)*pow(d,-1,p))%p
        if i<j and tau not in (i,j) and (1+i*j)%p in sqs:
            groups.append((i,j))
    joined={g:{h for h in groups if h>g and all((1+x*y)%p in sqs for x in g for y in h)}
            for g in groups}
    for g in groups:
        for h in joined[g]:
            for k in joined[g] & joined[h]:
                yield (tau,*g,*h,*k)


def elementary(xs,k):
    return sum(prod(group) for group in combinations(xs,k))


def reg(xs):
    linear=sum(xs)-(prod(xs) if len(xs)==5 else 0)
    return linear*linear-4*(1+elementary(xs,2)+elementary(xs,4))


def regular_block(block, vals):
    return reg([vals[i] for i in block])


def pieces(pairs, vals):
    pr=[vals[a]*vals[b] for a,b in pairs]
    return (prod(pr)-1)**2 - 4*(1+pr[0])*(1+pr[1])


def reg_gradient(block, vals):
    xs=[vals[i] for i in block]
    out=[0]*7
    mom=prod(xs) if len(xs)==5 else 0
    theta=sum(xs)-mom
    for i, x in zip(block,xs):
        rest=[vals[j] for j in block if j!=i]
        out[i]=2*theta*(1-mom//x)-4*(sum(rest)+elementary(rest,3))
    return out


def piezas_gradient(pr, vals):
    (a,b),(c,d)=pr
    h=vals[a]*vals[b]; k=vals[c]*vals[d]
    out=[0]*7
    out[a]=(2*(h*k-1)*k-4*(1+k))*vals[b]
    out[b]=(2*(h*k-1)*k-4*(1+k))*vals[a]
    out[c]=(2*(h*k-1)*h-4*(1+h))*vals[d]
    out[d]=(2*(h*k-1)*h-4*(1+h))*vals[c]
    return out


def restricted(p, vals, grad):
    tau=vals[0]; ans=[grad[0]]
    for i,j in ORBITS:
        x=vals[i]
        den=pow((1+tau*x)%p,-2,p)
        ans[0]+=grad[j]*(1+x*x)*den
        ans.append(grad[i]-grad[j]*(1+tau*tau)*den)
    return ans


star_key=lru_cache(None)(star_key)
piezas_key=lru_cache(None)(piezas_key)


def main():
    found={}
    best=defaultdict(int)
    for p in (31,43,59,67,79,101,127,151,181,211,251,293,347,401):
        for tau in range(1,(p+1)//2):
            for vals in fint(p,tau):
                regs=[b for b in BLOCKS if regular_block(b,vals)%p==0]
                adj=defaultdict(set)
                for block in regs:
                    if len(block)==5:
                        i,j=set(V)-set(block);adj[i].add(j);adj[j].add(i)
                for block in regs:
                    key=('SINGLE',canonical([block])[0])
                    if key not in found and any(u%p for u in restricted(p,vals,reg_gradient(block,vals))):
                        found[key]=(p,vals,block)
                for i in sorted(adj):
                    for L in combinations(sorted(adj[i]),3):
                        key=('DKMS',star_key(i,L))
                        if key in found:
                            continue
                        rank=rank_mod(p,[restricted(p,vals,reg_gradient(b,vals)) for b in dkms_blocks(i,L)])
                        best[key]=max(best[key],rank)
                        if rank==3:
                            found[key]=(p,vals,(i,L))
                    for L in combinations(sorted(adj[i]),2):
                        for pp in pairings(sorted(set(V)-{i,*L})):
                            if pieces(pp,vals)%p:
                                continue
                            key=('PIEZAS',piezas_key(i,L,pp))
                            if key in found:
                                continue
                            base, extras=piezas_blocks(i,L,pp)
                            gs=[*(reg_gradient(b,vals) for b in base), piezas_gradient(pp,vals)]
                            rank=rank_mod(p,[restricted(p,vals,g) for g in gs])
                            best[key]=max(best[key],rank)
                            if rank==3:
                                found[key]=(p,vals,(i,L,pp))
        print('THROUGH PRIME',p,len(found),flush=True)
    for b in sorted({canonical([b])[0] for b in BLOCKS}):
        key=('SINGLE',b);print(*key,square_bound([b]),found.get(key))
    for k in dkms_marks():
        key=('DKMS',k); print(*key,square_bound(dkms_blocks(*k)),best[key],found.get(key))
    for k in piezas_marks():
        key=('PIEZAS',k); base,extra=piezas_blocks(*k)
        print(*key,square_bound(base+extra),best[key],found.get(key))


if __name__=='__main__':
    main()
