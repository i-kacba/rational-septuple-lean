"""Norm polynomials of slices of S through the boundary point P0, over F_p or Q.

B coordinates: r, U=ac, a (V = a^2 q/U).  The closure G lives in K[R]/(R^2-R2).
A slice fixes one function; the two remaining free coordinates are the plane variables.
Output: bivariate numerator of the norm N(G) (over R, and over a when a is a square root).
"""
import sys, time
from pari_closure import gp

P0 = dict(r='21/10', U='495/289', a='363/680', V='11/25')

# Each slice: (description, plane variables, substitution for (r,U,a) in terms of plane vars,
#              extra quadratic for a if needed)
SLICES = {
    # fixed r: plane (U,a)
    'r':   ('ad fixed (Piezas parameter)', ('U', 'a'), 'rr=21/10*one; UU=U*one; aa=a*one;', None),
    # fixed U=ac: plane (r,a)
    'U':   ('ac fixed', ('r', 'a'), 'rr=r*one; UU=495/289*one; aa=a*one;', None),
    # fixed a: plane (r,U)
    'a':   ('a fixed', ('r', 'U'), 'rr=r*one; UU=U*one; aa=363/680*one;', None),
    # fixed a/c = a^2/U : U=a^2/lam, plane (r,a)
    'a/c': ('a/c fixed', ('r', 'a'), 'lam=(363/680)/(600/187); rr=r*one; aa=a*one; UU=aa^2/lam;', None),
    # fixed d = (r^2-1)/a : a=(r^2-1)/d0, plane (r,U)
    'd':   ('d fixed', ('r', 'U'), 'd0=1054/165; rr=r*one; UU=U*one; aa=(rr^2-1)/d0;', None),
    # fixed b = a q/U : U = a q/b0, plane (r,a)
    'b':   ('b fixed', ('r', 'a'), 'b0=136/165; rr=r*one; aa=a*one; UU=aa*(2*rr-1)/(rr-1)^2/b0;', None),
    # fixed c = U/a: U = c0 a, plane (r,a)
    'c':   ('c fixed', ('r', 'a'), 'c0=600/187; rr=r*one; aa=a*one; UU=c0*aa;', None),
    # fixed b/c = V/U = a^2 q/U^2: a = U*sqrt(beta/q) -> quadratic; use plane (r,U) with a as Mod
    # fixed V=ab: a^2 = V0 U/q, plane (r,U), a quadratic
    'V':   ('ab fixed', ('r', 'U'), 'V0=11/25; rr=r*one; UU=U*one; aa=Mod(one*A, A^2-V0*UU*(rr-1)^2/(2*rr-1));', 'A'),
    # fixed bd = M/U: U = M/beta, plane (r,a)
    'bd':  ('bd fixed', ('r', 'a'), 'bd0=(136/165)*(1054/165); rr=r*one; aa=a*one; UU=(rr+1)*(2*rr-1)/(rr-1)/bd0;', None),
    # fixed cd = M/V: V = M/gamma -> a^2 = U V/q, plane (r,U), a quadratic
    'cd':  ('cd fixed', ('r', 'U'), 'cd0=(600/187)*(1054/165); rr=r*one; UU=U*one; aa=Mod(one*A, A^2-UU*((rr+1)*(2*rr-1)/(rr-1)/cd0)*(rr-1)^2/(2*rr-1));', 'A'),
}


def slice_poly(name, p=0):
    desc, (v1, v2), subst, extra = SLICES[name]
    one = f'Mod(1,{p})' if p else '1'
    gp(f'one={one};')
    gp("Rtest='R; Atest='A; vr='r; vU='U; va='a;")
    gp(subst)
    gp('L=clos(rr,UU,aa,one); G=L[1];')
    gp('H=nrm(G);')
    if extra:
        # H is a rational function with Mod(A, ...) coefficients: take norm over A
        gp('H=norm(H); Hn=numerator(H); Hd=denominator(H);')
    else:
        gp('Hn=numerator(H); Hd=denominator(H);')
    return desc, v1, v2


if __name__ == '__main__':
    name = sys.argv[1]
    p = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    t = time.time()
    desc, v1, v2 = slice_poly(name, p)
    print(name, desc, 'p=', p, 'built', round(time.time() - t, 2), flush=True)
    print('deg num', gp(f'[poldegree(Hn,{v1}),poldegree(Hn,{v2})]'), 'deg den', gp(f'[poldegree(Hd,{v1}),poldegree(Hd,{v2})]'), flush=True)
    gp(f'Fc=factor(Hn);')
    print('factored', round(time.time() - t, 2), flush=True)
    print(gp(f'vector(#Fc~,i,[poldegree(Fc[i,1],{v1}),poldegree(Fc[i,1],{v2}),Fc[i,2]])'), flush=True)
    # which factor vanishes at P0
    vals = gp(f'vector(#Fc~,i,subst(subst(Fc[i,1],{v1},{P0[v1]}),{v2},{P0[v2]}))')
    print('values at P0', vals, flush=True)
