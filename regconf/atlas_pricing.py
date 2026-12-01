"""Reproduce the 54 atlas prices on exact partial regular-extension charts."""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import exp, isqrt, log, prod
from pathlib import Path
import csv
import json

from flint import fmpq, fmpq_mpoly_ctx


HERE = Path(__file__).resolve().parent
ATLAS = HERE.parent / "nearfam"
LABELS = "abcdefg"
EDGES = tuple(combinations(range(7), 2))
EDGE_BITS = {edge:1<<i for i,edge in enumerate(EDGES)}
FAILED = (5,6)
GROUPS = ("R3","R4","R5","P6")
R = fmpq_mpoly_ctx.get(tuple(f"t{i}" for i in range(7)))


class Rational:
    def __init__(self,n,d=1):
        n,d = [f if hasattr(f,"context") else R.constant(f) for f in (n,d)]
        if not d:
            raise ZeroDivisionError
        g = n.gcd(d)
        self.n,self.d = n//g,d//g

    @staticmethod
    def from_value(value):
        return value if isinstance(value,Rational) else Rational(value)

    def __add__(self,other):
        a = self.from_value(other)
        p = self.d.gcd(a.d)
        d,e = self.d//p,a.d//p
        return Rational(self.n*e+a.n*d,self.d*e)

    __radd__ = __add__

    def __neg__(self):
        return Rational(-self.n,self.d)

    def __sub__(self,other):
        return self+-self.from_value(other)

    def __rsub__(self,other):
        return -self+other

    def __mul__(self,other):
        a = self.from_value(other)
        p,q = self.n.gcd(a.d),self.d.gcd(a.n)
        return Rational((self.n//p)*(a.n//q),(self.d//q)*(a.d//p))

    __rmul__ = __mul__

    def __truediv__(self,other):
        a = self.from_value(other)
        return self*Rational(a.d,a.n)

    def __pow__(self,n):
        return Rational(self.n**n,self.d**n)

    def root(self):
        if not self.n:
            return Rational(0)
        try:
            rad = (self.n*self.d).sqrt()
        except (ValueError,TypeError):
            return None
        if rad*rad!=self.n*self.d:
            return None
        return Rational(rad,self.d)

    def degrees(self):
        return tuple(max(0,int(a),int(b)) for a,b in zip(self.n.degrees(),self.d.degrees()))


def esym(values,k):
    return sum(prod(subset) for subset in combinations(values,k))


def mark_equation(values):
    s1,s2,s4,s5,s6 = [esym(values,k) for k in (1,2,4,5,6)]
    return (s1-s5)**2-4*(1+s6)*(1+s2+s4+s6)


def insert_bits(pivots,bits):
    while bits:
        j = bits.bit_length()-1
        if j not in pivots:
            pivots[j] = bits
            return True
        bits ^= pivots[j]
    return False


def bit_edges(block):
    return sum(EDGE_BITS[e] for e in combinations(sorted(block),2))


def relations(blocks):
    for block in blocks:
        if len(block)==3:
            yield from (EDGE_BITS[e] for e in combinations(block,2))
        elif len(block)==4:
            yield from (bit_edges(t) for t in combinations(block,3))
            a,b,c,d = block
            for e,f in (((a,b),(c,d)),((a,c),(b,d)),((a,d),(b,c))):
                yield EDGE_BITS[e]^EDGE_BITS[f]
        else:
            for t in combinations(block,3):
                yield bit_edges(t)^bit_edges(set(block)-set(t))


def canonical_point(row,blocks):
    anchor = set(range(7))-set(row["failures"][0])
    groups = {k:{tuple(t) for t in row["structure"][k]} for k in GROUPS}
    for p in permutations(anchor):
        for pair in (tuple(row["failures"][0]),tuple(reversed(row["failures"][0]))):
            order = (*p,*pair)
            if all(tuple(sorted(order[i] for i in m)) in groups[GROUPS[len(m)-3]] for m in blocks):
                return tuple(Fraction(row['entries'][i]) for i in order)
    raise ValueError(f"No atlas relabelling for {row['id']}")


def gradient(point,block):
    vals=[point[i] for i in block]
    s1,s2,s4,s5,s6=[esym(vals,k) for k in (1,2,4,5,6)]
    g=[Fraction(0)]*7
    for j,i in enumerate(block):
        rem=vals[:j]+vals[j+1:]
        a1,a3,a4,a5=[esym(rem,k) for k in (1,3,4,5)]
        g[i]=2*(s1-s5)*(1-a4)-4*(a5*(1+s2+s4+s6)+(1+s6)*(a1+a3+a5))
    return g


def independent_rows(ordered,gradients):
    pivots={}
    used=[]
    for i in ordered:
        g=list(gradients[i])
        for j in sorted(pivots):
            if g[j]:
                g=[a-g[j]*b for a,b in zip(g,pivots[j])]
        p=next((k for k,a in enumerate(g) if a),None)
        if p is not None:
            pivots[p]=[a/g[p] for a in g]
            used.append(i)
    return used


def plans(blocks):
    seeds=[b for b in blocks if len(b)==3]
    pool=seeds or [s for s in combinations(range(7),3) if not set(FAILED)<=set(s)]
    routes=[]
    for seed in pool:
        def grow(known,rooted,steps):
            extended=False
            for i,b in enumerate(blocks):
                rem=set(b)-known
                if len(b)>5 or len(rem)!=1:
                    continue
                j,=rem
                parent=tuple(k for k in b if k!=j)
                if all(e in rooted for e in combinations(parent,2)):
                    extended=True
                    grow(known|rem,rooted|set(combinations(b,2)),(*steps,(i,j)))
            if not extended:
                # Prefer closure steps with smaller parent sets at equal dimension.
                routes.append((seed,steps,bool(seeds)))
        grow(set(seed),set(combinations(seed,2)),())
    return sorted(routes,key=lambda q:(-len(q[1]),tuple(len(blocks[i]) for i,_ in q[1]),q[0],q[1]))


def chart(blocks,plan,root_loose=False):
    seed,steps,regular=plan
    p=tuple(map(Rational,R.gens()))
    if regular:
        a,s=p[:2]
        b=(s*s-1)/a
        xs=dict(zip(seed,(a,b,a+b+2*s)))
        offset=2
    else:
        a,b,c=p[:3]
        d=(a*b*c-1)*(a*b*c+1)
        v=[2*i*(1+i*j*(1+j*k))/d for i,j,k in ((a,b,c),(b,c,a),(c,a,b))]
        xs=dict(zip(seed,v))
        offset=3
    for i,j in steps:
        parent=[xs[k] for k in blocks[i] if k!=j]
        sqrt=prod(1+a*b for a,b in combinations(parent,2)).root()
        if sqrt is None:
            raise ValueError("unrooted regular parent")
        n=sum(parent)
        d=1
        if len(parent)==3:
            n+=2*prod(parent)
        elif len(parent)==4:
            m=prod(parent)
            n=n*(m+1)+2*esym(parent,3)
            d=(m-1)**2
        for sign in (1,-1):
            cand=(n+2*sign*sqrt)/d
            if cand.n and all(cand.n*z.d!=z.n*cand.d for z in xs.values()):
                assert not mark_equation([*parent,cand]).n
                xs[j]=cand
                break
        else:
            raise ValueError("regular roots force a collision")
    a,b=[xs[i] for i in seed if i not in FAILED][:2]
    anchored=[]
    for i in range(7):
        if i not in xs:
            t=p[offset]
            if root_loose and i in FAILED:
                w=2*(a*t-b)/(b-a*t*t)
                xs[i]=w*(w+2)/a
                assert (1+a*xs[i]-(1+w)**2).n==0
                assert (1+b*xs[i]-(1+t*w)**2).n==0
                anchored.append(LABELS[i])
            else:
                xs[i]=t
            offset+=1
    return xs,offset,anchored


def square_cost(f):
    # Affine squarefree numerator times denominator, then include odd poles
    # at each projective infinity. This is the degree in homogeneous heights.
    q=f.n*f.d
    if not q:
        raise ValueError("identically zero edge")
    coeff,factors=q.factor_squarefree()
    ds=[0]*7
    for p,m in factors:
        if m%2:
            ds=[d+max(0,int(a)) for d,a in zip(ds,p.degrees())]
    projective=tuple(d+(d%2) for d in ds)
    return tuple(ds),projective,str(coeff)


def genuine_classes(radicals,good):
    # Factor characters over Q. Constants stay in the arithmetic quotient,
    # where signs and rational prime factors matter separately from branch.
    from sympy import factorint

    names={}
    masks={}
    for edge,q in radicals.items():
        coeff,fac=(q.n*q.d).factor()
        keys=[str(f/f.leading_coefficient()) for f,m in fac if m%2]
        for f,m in fac:
            coeff*=f.leading_coefficient()**int(m)
        c=Fraction(str(coeff))
        keys+=["constant "+str(p) for p,m in factorint(abs(c.numerator*c.denominator)).items() if m%2]
        if c<0:
            keys.append("constant -1")
        for k in keys:
            names.setdefault(k,len(names))
        masks[edge]=sum(1<<names[k] for k in keys)
    basis={}
    chosen=[e for e in good if insert_bits(basis,masks[e])]
    independent=insert_bits(basis,masks[FAILED])
    return chosen,independent


def evaluate_chart(blocks,plan,point,root_loose=False):
    xs,d,anchored=chart(blocks,plan,root_loose)
    marks=[mark_equation([xs[i] for i in b]).n for b in blocks]
    vals=[gradient(point,b) for b in blocks]
    costs=[sum(max(0,int(v)) for v in m.degrees()) for m in marks]
    independent=independent_rows(sorted(range(len(blocks)),key=lambda i:(costs[i],i)),vals)
    rank=len(independent)
    D=7-rank
    rs={e:1+xs[e[0]]*xs[e[1]] for e in EDGES}
    cs={e:square_cost(rad) for e,rad in rs.items()}
    good=sorted((e for e in EDGES if e!=FAILED),key=lambda e:(sum(cs[e][1]),sum(cs[e][0]),e))
    exact=not any(marks) and d==D
    if exact:
        basis,closing=genuine_classes(rs,good)
    else:
        rows={}
        for b in relations(blocks):
            insert_bits(rows,b)
        for e in good:
            if not any(cs[e][0]) and rs[e].root() is not None:
                insert_bits(rows,EDGE_BITS[e])
        basis=[e for e in good if insert_bits(rows,EDGE_BITS[e])]
        closing=insert_bits(rows,EDGE_BITS[FAILED])
    res=sum(sum(cs[e][1]) for e in basis)
    last=sum(cs[FAILED][1]) if closing else 0
    res_affine=sum(sum(cs[e][0]) for e in basis)
    last_affine=sum(cs[FAILED][0]) if closing else 0
    a,b=2*D-res//2,2*D-(res+last)//2
    test=2*d-sum(costs[i] for i in independent)-res//2
    h=max(sum(f.degrees()) for f in xs.values())
    result=dict(D=D,ambient=d,rational_chart=exact,seed="".join(LABELS[i] for i in plan[0]),anchored=anchored,
                regular_seed=plan[2],steps=[["".join(LABELS[i] for i in blocks[m]),LABELS[j]] for m,j in plan[1]],
                defining_degrees=costs,independent_marks=independent,
                coord_degrees=[list(xs[i].degrees()) for i in range(7)],height_degree=h,
                residual_basis=["".join(LABELS[i] for i in e) for e in basis],
                residual_degrees=[list(cs[e][1]) for e in basis],delta_res=res,
                closing_degree=list(cs[FAILED][1]),closing_affine_degree=list(cs[FAILED][0]),delta_close=last,
                delta_res_affine=res_affine,delta_close_affine=last_affine,
                alpha_near=a,alpha_sept=b,equality_near=test,equality_sept=test-last//2)
    if exact and not basis:
        ad=[k for k in cs[FAILED][1] if k]
        if D==1 and last<=4:
            result["geometry_flag"]="rational/elliptic degree on an explicit chart"
        elif D==2 and len(ad)==2 and max(ad)<=4:
            result["geometry_flag"]="K3-or-lower branch degree on an explicit chart"
    return result


def price(row,data):
    labels={a:i for i,a in enumerate(LABELS)}
    blocks=[tuple(labels[i] for i in b) for k in GROUPS for b in row[k].split(",") if b]
    members=[data[int(i)] for i in row['census_ids'].split(',')]
    point=canonical_point(members[0],blocks)
    pivots={}
    for bits in relations(blocks):
        insert_bits(pivots,bits)
    c=20-len(pivots)
    assert str(c)==row["residual independent good-edge classes"]
    errors=[]
    for route in plans(blocks):
        try:
            rec=evaluate_chart(blocks,route,point)
            break
        except (ValueError,ZeroDivisionError) as ex:
            errors.append(str(ex))
    else:
        seed=next(s for s in combinations(range(7),3) if not set(FAILED)<=set(s))
        route=(seed,(),False)
        rec=evaluate_chart(blocks,route,point)
    alt=evaluate_chart(blocks,route,point,root_loose=True)
    rec['conic']=alt
    n=2*rec["D"]-2*c
    alpha=rec["alpha_sept"]
    useful=[abs(Fraction(m['failed_radicands'][0])) for m in members
            if (q:=Fraction(m['failed_radicands'][0]))>0 and isqrt(q.denominator)**2==q.denominator]
    rec.update(type=int(row["type"]),members=len(members),C_atlas=c,marks=[row[k] for k in GROUPS],
               bank_members=sum(m['id']<=92 for m in members),
               nominal_D=7-int(row['Jacobian ranks mod 1000003']),rank_defect=len(blocks)-(7-rec['D']),
               flat_near=n,flat_sept=n-2,flat_square_denom_sept=n-1,
               calibrated_mass=sum(2.5*exp(-log(q.numerator)/2) for q in useful),
               pricing_flag=alpha>=0,failed_charts=errors)
    return rec


def write_table(out):
    head=("rank","type","members","bank_members","D","C_atlas","ambient","height_degree","seed","steps",
          "unpriced_mark_ranks","defining_degrees","delta_res","delta_close","alpha_near","alpha_sept",
          "conic_delta_res","conic_delta_close","conic_alpha_near","conic_alpha_sept","flat_alpha_near",
          "flat_alpha_sept","flat_square_denom_sept","equality_near","equality_sept",
          "affine_delta_res","affine_delta_close","calibrated_mass","nonnegative_flag","full_rational_chart")
    with (HERE/"atlas_pricing.tsv").open("w") as stream:
        writer=csv.writer(stream,delimiter="\t",lineterminator="\n")
        writer.writerow(head)
        for i,r in enumerate(out,1):
            c=r["conic"]
            writer.writerow((i,r['type'],r['members'],r['bank_members'],r['D'],r['C_atlas'],r['ambient'],
                             r['height_degree'],r['seed'],",".join(f"{b}:{x}" for b,x in r['steps']),
                             r['ambient']-r['D'],",".join(map(str,r['defining_degrees'])),
                             r['delta_res'],r['delta_close'],r['alpha_near'],r['alpha_sept'],
                             c['delta_res'],c['delta_close'],c['alpha_near'],c['alpha_sept'],
                             r['flat_near'],r['flat_sept'],r['flat_square_denom_sept'],
                             r['equality_near'],r['equality_sept'],r['delta_res_affine'],r['delta_close_affine'],
                             format(r['calibrated_mass'],'.8g'),r['pricing_flag'],r['rational_chart']))


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("types",nargs="*",type=int)
    args=ap.parse_args()
    census={r['id']:r for r in json.loads((ATLAS/'census.json').read_text())}
    with (ATLAS/'atlas.tsv').open() as stream:
        rows=list(csv.DictReader(stream,delimiter='\t'))
    out=[]
    for row in rows:
        if args.types and int(row['type']) not in args.types:
            continue
        result=price(row,census)
        out.append(result)
        print({k:result[k] for k in ("type","D","ambient","rational_chart","seed","steps",
                                     "delta_res","delta_close","alpha_near","alpha_sept")},flush=True)
    out.sort(key=lambda r:(-r['alpha_sept'],-r['alpha_near'],-r['calibrated_mass'],r['type']))
    name="atlas_pricing_pilot.json" if args.types else "atlas_pricing.json"
    (HERE/name).write_text(json.dumps(out,indent=1)+'\n')
    if not args.types:
        write_table(out)


if __name__=="__main__":
    main()
