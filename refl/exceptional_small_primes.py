"""Smooth weak residues whose one-dimensional tangent separates every ordinary guard."""
from exceptional_reflection import *
from superpositions_weak import grad_regular,regular
from itertools import combinations_with_replacement
from math import prod
def det(v):
    a,b,c=v;return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in range(3))
def run(prime,rows,lookup):
    p=prime; good=set(i*i%p for i in range(1,p));result={};q=lambda a,b:(1+a*b)%p
    for t in range((p+1)//2):
        if q(t,t) not in good:continue
        S=[]
        for a in range(p):
            if q(t,a) not in good:continue
            b=(t-a)*pow(q(t,a),-1,p)%p
            if b>=a and q(a,b) in good:S.append((a,b))
        for O in combinations_with_replacement(S,3):
            x=(t,*(j for pair in O for j in pair))
            if any(q(a,b) not in good for a,b in combinations(x,2)):continue
            blocks=[(IDS[m],m[1]) for m in BLOCKS if regular([x[j] for j in m[1]])%p==0]
            if len(blocks)<3:continue
            dx=[[1,0,0,0]]
            for i,(a,b) in enumerate(O,1):
                U=[0]*4;U[i]=1;dx.append(U);v=pow(q(t,a),-2,p);W=[(1+a*a)*v%p,0,0,0];W[i]=-(1+t*t)*v%p;dx.append(W)
            G={}
            for idx,B in blocks:
                h=grad_regular(x,B);G[idx]=[sum(h[i]*dx[i][j] for i in range(7))%p for j in range(4)]
            guards=[dx[i] for i in range(7) if not x[i]]+[[a-b for a,b in zip(dx[i],dx[j])] for i,j in combinations(range(7),2) if x[i]==x[j]]
            if any(not any(v) for v in guards):continue
            for b in combinations(sorted(G),3):
                k=lookup[b]
                if k not in rows or k in result:continue
                J=[G[i] for i in b];h=[(-1)**i*det([u[:i]+u[i+1:] for u in J])%p for i in range(4)]
                if any(h) and all(sum(s*v for s,v in zip(h,gr))%p for gr in guards):result[k]=[x,b,h]
    return result
def main():
    R=json.loads(Path('exceptional_jet_rows.json').read_text());L={tuple(t[:3]):t[3] for t in json.loads(Path('exceptional_reflection_lookup.json').read_text())};allow={i for i,r in enumerate(R) if r['Cinc']<=1 and not r['smooth_boundary']};out={}
    for p in (3,5,7,11,13,17,19,23,29,31,37,41):
        hit=run(p,allow,L);out[p]={','.join(map(str,R[k]['key'])):z for k,z in hit.items()};print(p,len(hit),flush=True);Path('exceptional_small_primes.json').write_text(json.dumps(out))
if __name__=='__main__':main()
