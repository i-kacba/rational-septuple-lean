"""Eliminate the remaining mate parameter after the anchored R4(0123)."""
from itertools import combinations
import json
from pathlib import Path
import sys
import sympy as sp
from cypari2 import Pari

ROOT = Path(__file__).resolve().parents[1]
BLOCK = dict(enumerate([*combinations(range(7), 4), *combinations(range(7), 5)], 560))
ROWS = [tuple(r['key']) for r in json.loads((ROOT/'refl/exceptional_jet_rows.json').read_text()) if r['Cinc'] == 0]

def block_polynomial(index, entries, D):
    # E[j] = e_j(entries) times the common homogeneous denominator.
    E = [1]
    for i in BLOCK[index]:
        n, d = entries[i]
        E = [a*d+b*n for a,b in zip(E+[0],[0]+E)]
    even = D**2*E[0]+D*E[2]+E[4]
    if len(E) == 5:
        return D*E[1]**2-4*E[0]*even
    return (D**2*E[1]-E[5])**2-4*D**3*E[0]*even

def primitive(par, f, w):
    if not f: return f
    c = par(0)
    for i in range(f.poldegree(w)+1):
        c = par.gcd(c, f.polcoef(i,w))
    return (f/c).simplify()

def to_sympy(f):
    return sp.sympify(str(f).replace('^','**'))

def anchored(par):
    y = par('y'); u = par.varhigher('u'); w = par.varhigher('w')
    L = u*(1+2*y-y*y-u); D = L*(1-L)
    values = [(1,1),(u,1),(1+2*y-y*y-u,1),(y*y,1),(L,y*y),(w,1),(L,w)]
    entries = [(n-L*d,d) for n,d in values]
    assert block_polynomial(560,entries,D) == 0
    guard = par(1)
    for n,d in entries: guard *= n*d
    for (a,b),(c,d) in combinations(entries,2):guard *= a*d-b*c
    # Remove base-only factors separately; the remaining guard is used over Q(u,y).
    return u,y,w,D,entries,primitive(par,guard,w)

def remove_divisors(par,f,g):
    while f:
        common=par.gcd(f,g)
        if common in (1,-1): break
        f=(f/common).simplify()
    return f

def factors_for(par, marks, chart):
    u,y,w,D,entries,guard=chart
    polys=[]
    for j in marks[1:]:
        f=block_polynomial(j,entries,D)
        f=primitive(par,f,w)
        f=remove_divisors(par,f,guard)
        polys.append(f)
    res=polys[0].polresultant(polys[1],w)
    # Redundant for a generic fibre but essential on the plane chart. These
    # base-only exclusions have zeros only at a collision, zero or pole.
    base_guard=D*y*u
    for n,d in entries[:5]:base_guard*=n*d
    for (a,b),(c,d) in combinations(entries[:5],2):base_guard*=a*d-b*c
    res=remove_divisors(par,res,base_guard)
    return sp.factor_list(to_sympy(res))[1]

def main():
    par=Pari();par.allocatemem(128<<20,512<<20,silent=True);par.default('nbthreads',1)
    chart=anchored(par); u,y=sp.symbols('u y')
    for row in ROWS:
        if row[0]!=560: continue
        if len(sys.argv)>1 and ','.join(map(str,row)) not in sys.argv[1:]: continue
        fac=factors_for(par,row,chart)
        print(row,[(int(sp.degree(f,u)),int(sp.degree(f,y)),e) for f,e in fac],flush=True)

if __name__=='__main__':
    main()

def paired_quotient(f):
    """Use L=u*(1+2*y-y^2-u) when swapping the two mates preserves a component."""
    u,y,L=sp.symbols('u y L')
    # Horner reduction by the mate quadratic; avoid large expression substitutions.
    P=sp.Poly(f,u); a=sp.Poly(0,L,y); b=a; c=sp.Poly(1+2*y-y*y,L,y); lam=sp.Poly(L,L,y)
    for q in P.all_coeffs():
        a,b=c*a+b,sp.Poly(q,L,y)-lam*a
    if a.is_zero: return b.as_expr()
    return None
