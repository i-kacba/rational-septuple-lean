"""Intersect signed DKMS planes with necessary planes obtained by permuting the same six entries."""
import csv
import json
import sys
from fractions import Fraction
from functools import lru_cache
from itertools import permutations
from math import isqrt
from pathlib import Path
from flint import fmpz_mpoly_ctx,fmpz_mpoly
from cypari2 import Pari
from exceptional_four_real import equations

ROOT=Path(__file__).resolve().parents[1]
R=fmpz_mpoly_ctx.get(('U','r'))
U,r=R.gens()
GUARDS={Fraction(a,b) for a,b in [(0,1),(-1,1),(1,1),(-2,1),(-1,2)]}
def read(p):return json.loads(p.read_text())
def square(x):return x>=0 and isqrt(x.numerator)**2==x.numerator and isqrt(x.denominator)**2==x.denominator

def reason(t,u):
    if t in GUARDS:return 'signed parameter guard'
    if not u or not square(u):return 'first bond is zero or nonsquare'
    b=[t*t*u,u,t*t*u/(1+t)**2]
    if 1 in b or len(set(b))<3:return 'zero or coincident base entries'
    if not square((b[0]-1)*(b[1]-1)/(b[2]-1)):return 'base scale nonsquare'
    return None

def signature(row,perm):
    blocks = []
    for kind, indices in equations(tuple(map(int, row.split(',')))):
        renamed = tuple(perm[i] for i in indices)
        # A regular block is symmetric. Other equations can distinguish the order of the entries.
        blocks.append((kind, tuple(sorted(renamed)) if kind == 'R' else renamed))
    return tuple(sorted(blocks))

@lru_cache(maxsize=256)
def transformed(s,i,j):
    signs = (1, r, -1-r)
    A, B = signs[i], signs[j]
    f=fmpz_mpoly(s,R);m,n=f.degrees()
    # Clear the denominator of f(U*r²/B², B/A). A and B have no ordinary zeros.
    g=sum(q*U**h*r**(2*h)*B**(k+2*(m-h))*A**(n-k) for (h,k),q in f.to_dict().items())
    assert g
    for q in (r,r+1):
        while not g%q:g//=q
    return g if g.leading_coefficient()>0 else -g

def transforms(models):
    inv={};identity=tuple(range(7))
    for key in models:inv.setdefault(signature(key,identity),[]).append(key)
    edges=[(4,5),(4,6),(5,6)]
    for key in models:
        seen=set()
        for ext in permutations((1,2,3)):
            for base in permutations((4,5,6)):
                perm=(0,*ext,*base);j0,j1=[edges.index(tuple(sorted((perm[h],perm[k])))) for h,k in edges[:2]]
                # perm sends a target model's vertex numbers to the source vertex numbers.
                for other in inv.get(signature(key,perm),[]):
                    triple=other,j0,j1
                    if triple in seen or (other==key and (j0,j1)==(0,1)):continue
                    seen.add(triple);yield other,key,j0,j1,perm

def rational_cuts(par,f,others):
    rs=set();pairs=set();k=par('U');v=par('r');pf=par(str(f))
    for g in others:
        if g.is_constant():continue
        res=f.resultant(g,'U');assert res
        h=par.Polrev([int(res[0,j]) for j in range(res.degrees()[1]+1)])
        for z in par.nfroots(None,h):
            t=Fraction(str(z));rs.add(t)
            if t in GUARDS:continue
            gf=par.gcd(pf.subst(v,z),par(str(g)).subst(v,z));assert gf
            for w in par.nfroots(None,gf):
                u=Fraction(str(w));obstruction=reason(t,u)
                if not obstruction:return None
                pairs.add((str(t),str(u),obstruction))
    return dict(candidate_r=sorted(map(str,rs)),exceptional_pairs=sorted(pairs))

DATA=ROOT/'disproof/four_mark_relabel.json'

def replay():
    certificates=read(DATA)
    models={p.parent.name:read(p)['forms'] for p in (ROOT/'refl/four_low_batch').glob('*/dkms_model.json')}
    par=Pari();par.default('nbthreads',1);par.allocatemem(128<<20,512<<20,silent=True)
    for key,entries in certificates.items():
        for tag,rec in entries.items():
            target,perm=rec['target'],rec['perm']
            assert sorted(perm)==list(range(7)) and signature(target,perm)==signature(key,list(range(7)))
            ed=[(4,5),(4,6),(5,6)]
            i,j=[ed.index(tuple(sorted((perm[h],perm[k])))) for h,k in ed[:2]]
            gs=[transformed(s,i,j) for s in models[target].values()]
            cut=rational_cuts(par,fmpz_mpoly(models[key][tag],R),gs)
            assert cut and json.loads(json.dumps(cut))=={k:rec[k] for k in cut}
    print('replayed',sum(map(len,certificates.values())),'factor incidences',flush=True)

def run(bound):
    from four_low_queue import component_exclusions
    with (ROOT/'refl/exceptional_loci.tsv').open() as stream:
        excluded={e['key']:component_exclusions(e) for e in csv.DictReader(stream,delimiter='\t') if e['family']=='four marks'}
    with (ROOT/'refl/four_pool_factors.tsv').open() as stream:
        opens={(z['row'],z['factor_id']) for z in csv.DictReader(stream,delimiter='\t') if z['projection_chart']=='DKMS (U,r)' and z['ordinary_rational_status']=='open'}
    models={p.parent.name:read(p)['forms'] for p in (ROOT/'refl/four_low_batch').glob('*/dkms_model.json')}
    opts=[]
    guard=U*r*(r-1)*(r+1)*(2*r+1)*(r+2)*(U-1)*(r*r*U-1)*(r*r*U-(r+1)**2)
    for src,dst,i,j,perm in transforms(models):
        for tag,s in models[src].items():
            if (src,tag) not in opens or tag in excluded[src]:continue
            f=fmpz_mpoly(s,R);a,b=f.degrees()
            if not min(a,b) or a>bound or b>3*bound+2 or not guard%f:continue
            opts.append((int(a*b),src,tag,dst,i,j,perm))
    par=Pari();par.default('nbthreads',1);par.allocatemem(128<<20,512<<20,silent=True)
    out=read(DATA) if DATA.exists() else {};print('candidates',len(opts),flush=True)
    for degree,src,tag,dst,i,j,perm in sorted(opts):
        if tag in out.get(src,{}):continue
        f=fmpz_mpoly(models[src][tag],R)
        others=[transformed(s,i,j) for s in models[dst].values()]
        if any(not q%f for q in others):continue
        rec=rational_cuts(par,f,others)
        if rec is not None:
            rec.update(target=dst,perm=perm);out.setdefault(src,{})[tag]=rec
            if '--write' in sys.argv:
                DATA.write_text(json.dumps(out,indent=2)+'\n')
            print('excluded',src,tag,dst,perm,rec,flush=True)
    return out

if __name__=='__main__':
    if len(sys.argv)==1:
        replay()
        sys.exit()
    results=run(int(sys.argv[1]))
    print('found',sum(map(len,results.values())),flush=True)
    if '--write' in sys.argv:(ROOT/'disproof/four_mark_relabel.json').write_text(json.dumps(results,indent=2)+'\n')
