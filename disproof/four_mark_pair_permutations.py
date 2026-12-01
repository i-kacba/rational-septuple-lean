"""Use equivalent Piezas projections in order of increasing number of open source factors."""
from functools import lru_cache
from itertools import product, permutations
from fractions import Fraction
import json
import sys

from flint import fmpz_mpoly_ctx, fmpz_mpoly, nmod_poly
from cypari2 import Pari
from four_mark_priority import ROOT, census, ranking
from four_mark_intersections import obstruction
from exceptional_four_real import equations

R = fmpz_mpoly_ctx.get(('k','r'))
k,r = R.gens()
DATA = ROOT/'disproof/four_mark_pair_permutations.json'
GUARDS = {-1,0,Fraction(1,2),1}


def signature(key, perm):
    result = []
    for kind, block in equations(tuple(map(int,key.split(',')))):
        if kind=='R':
            result.append((kind,tuple(sorted(perm[i] for i in block))))
        else:
            assert kind=='P'
            result.append((kind,tuple(sorted(tuple(sorted(perm[i] for i in edge)) for edge in block))))
    return tuple(sorted(result))


def actions():
    for exterior,(exchange,reverse) in product(permutations((0,1,2)),product(range(2),repeat=2)):
        a,b = (3,4) if not reverse else (4,3)
        c,d = (5,6) if not reverse else (6,5)
        yield exchange,reverse,exterior+((c,d,a,b) if exchange else (a,b,c,d))


def coordinate_map(exchange,reverse):
    P = (r*r-1)*(r-1)**2
    Q = 2*r-1
    return {
        (0,0):(k,1,r,1), (0,1):(Q,P*k,r,1),
        (1,0):(1,k,r,r-1), (1,1):(P*k,Q,r,r-1),
    }[exchange,reverse]


@lru_cache(maxsize=256)
def pull(form,exchange,reverse):
    f = fmpz_mpoly(form,R)
    if not (exchange or reverse):
        return f
    K,D,T,S = coordinate_map(exchange,reverse)
    m,n = f.degrees()
    ks = [K**i*D**(m-i) for i in range(m+1)]
    rs = [T**j*S**(n-j) for j in range(n+1)]
    g = sum(c*ks[i]*rs[j] for (i,j),c in f.to_dict().items())
    for guard in (k,r,r-1,r+1,2*r-1):
        while not g%guard:
            g //= guard
    return g


@lru_cache(maxsize=12000)
def fibre(form, exchange, reverse, at):
    prime = 1009
    P,Q = (at*at-1)*(at-1)**2,2*at-1
    power,num,den = {(0,0):(1,1,1),(0,1):(-1,Q,P),(1,0):(-1,1,1),(1,1):(1,P,Q)}[exchange,reverse]
    ratio = num*pow(den,-1,prime)%prime
    t = at*pow(at-1,-1,prime)%prime if exchange else at
    f = fmpz_mpoly(form,R)
    degree = int(f.degrees()[0])
    co = [0]*(degree+1)
    for (i,j),c in f.to_dict().items():
        co[i if power>0 else degree-i] += int(c)*pow(ratio,int(i),prime)*pow(t,int(j),prime)
    return nmod_poly([v%prime for v in co],prime)


def cuts(form,target,exchange,reverse):
    par = Pari()
    par.default('nbthreads',1)
    par.allocatemem(128<<20,512<<20,silent=True)
    f = fmpz_mpoly(form,R)
    pk,pr = par('k'),par('r')
    F = par(str(f))
    pairs,rs = set(),set()
    for s in target.values():
        g = pull(s,exchange,reverse)
        if g.is_constant():
            continue
        h = f.resultant(g,'k')
        assert h
        roots = par.nfroots(None,par.Polrev([int(h[0,i]) for i in range(h.degrees()[1]+1)]))
        for a in roots:
            q = Fraction(str(a))
            rs.add(q)
            if q in GUARDS:
                continue
            gcd = par.gcd(F.subst(pr,a),par(str(g)).subst(pr,a))
            assert gcd
            for b in par.nfroots(None,gcd):
                u = Fraction(str(b))
                try:
                    why = obstruction(q,u)
                except ArithmeticError:
                    return None
                pairs.add((str(q),str(u),why))
    return dict(candidate_r=sorted(map(str,rs)),pairs=sorted(pairs))


SOURCE = '0,315,596,599'
TARGET = '0,596,599,610'
TRANSFER = {'bc41bce60bf02b34':'95731a08b44d8a55', '9af391ac3222f246':'81dd3d98e9afb94d'}


def transfer():
    from four_pool_genus import forms
    from four_height import tag
    from four_mark_priority import read
    assert signature(TARGET,(0,1,2,6,5,4,3))==signature(SOURCE,tuple(range(7)))
    plane = read(ROOT/'regconf/four_mark_batch'/SOURCE/'model.json')
    source = {tag(str(f)):str(f) for f in forms(plane)}
    target = read(ROOT/'refl/four_low_batch'/TARGET/'model.json')['forms']
    for a,b in TRANSFER.items():
        g=pull(target[b],1,1)
        assert g and not g%fmpz_mpoly(source[a],R)
    print('Transferred two all-height exclusions under the exact board permutation.')


def main():
    rows, models, closed, genera = census()
    by_path = {(key,path):fs for key,ms in models.items() for _,path,fs in ms}
    if '--replay' in sys.argv:
        transfer()
        records = json.loads(DATA.read_text())
        for key,rec in records.items():
            for tag,v in rec.items():
                dst = v['target']
                e,b = v['exchange'],v['reverse']
                assert any(signature(dst,perm)==signature(key,tuple(range(7)))
                           for x,y,perm in actions() if (x,y)==(e,b))
                result = cuts(by_path[key,v['source']][tag],by_path[dst,v['target_path']],e,b)
                assert result is not None
                assert json.loads(json.dumps(result))=={k:v[k] for k in result}
                assert all([t,k]==['3','1'] for t,k,_ in v['pairs'])
        print('Replayed',sum(map(len,records.values())),'Piezas factor exclusions.')
        return
    ordered = ranking(rows,models,closed)
    which = {key:i for i,key,_ in ordered}
    signatures = {}
    identity = tuple(range(7))
    for key in rows:
        if key.startswith('0,'):
            signatures.setdefault(signature(key,identity),[]).append(key)
    options = set()
    for target in signatures.values():
        for dst in target:
            for exch,rev,perm in actions():
                for src in signatures.get(signature(dst,perm),[]):
                    for chart,path,fs in models[src]:
                        for chart2,path2,gs in models[dst]:
                            if chart!='P' or chart2!='P' or src==dst and path==path2 and not (exch or rev):
                                continue
                            for tag in set(fs)-closed[src]:
                                options.add((which[src],src,path,tag,dst,path2,exch,rev))
    certificates = json.loads(DATA.read_text()) if DATA.exists() else {}
    missing = []
    for count,key,path,tag,dst,path2,exch,rev in sorted(options):
        s = by_path[key,path][tag]
        f = fmpz_mpoly(s,R)
        if min(f.degrees())<1:
            continue
        target = by_path[dst,path2]
        for at in (3,5,7):
            F = fibre(s,0,0,at)
            if F.degree()!=f.degrees()[0]:
                continue
            if all(fibre(g,exch,rev,at)%F for g in target.values()):
                missing.append((count,key,tag,dst,exch,rev,path,path2,at,int(f.total_degree())))
                break
    print('nonmatching projections',len(missing),'over',len(options),'row/factor/actions',flush=True)
    for record in missing:
        print('candidate',record[:6],record[-1],flush=True)
    if '--search' in sys.argv:
        for count,key,tag,dst,exch,rev,path,path2,at,degree in missing:
            if tag in certificates.get(key,{}) or degree>60:
                continue
            data = cuts(by_path[key,path][tag],by_path[dst,path2],exch,rev)
            if data is not None:
                data.update(source=path,target=dst,target_path=path2,exchange=exch,reverse=rev)
                certificates.setdefault(key,{})[tag] = data
                DATA.write_text(json.dumps(certificates,indent=2)+'\n')
                print('excluded',key,tag,data['pairs'],flush=True)


if __name__=='__main__':
    main()
