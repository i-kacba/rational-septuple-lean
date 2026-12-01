"""Riemann-Hurwitz lower bound for the geometric genus of an irreducible plane curve F(t,y)=0 mod p.

B = sum (e_P - 1) over places.  At t0 with lc(t0)!=0, ord_{t0} disc_y F == sum_{P|t0}(e_P-1) mod 2,
so every t0 (over F_p-bar) with odd ord contributes >= 1.  Hence
    2g-2 = -2n + B >= -2n + B_odd   (finite t0 only, conservative).
Also returns point count over F_p of the affine curve (for absolute-irreducibility sanity check).
"""
from pari_closure import gp


def genus_lower_bound(Fname, t, y, p):
    gp(f'gb_F={Fname};')
    n = int(gp(f'poldegree(gb_F,{y})'))
    gp(f'gb_lc=polcoef(gb_F,{n},{y});')
    gp(f'gb_D=poldisc(gb_F,{y});')
    degD = int(gp(f'poldegree(gb_D,{t})'))
    gp('gb_fa=factor(gb_D);')
    rows = int(gp('#gb_fa~'))
    Bodd = 0; Btot = 0; hist = {}
    for i in range(1, rows + 1):
        f = gp(f'gb_fa[{i},1]'); m = int(gp(f'gb_fa[{i},2]'))
        d = int(gp(f'poldegree(gb_fa[{i},1],{t})'))
        if d == 0:
            continue
        coprime = int(gp(f'poldegree(gcd(gb_fa[{i},1],gb_lc),{t})')) == 0
        Btot += d * m
        hist[m] = hist.get(m, 0) + d
        if m % 2 == 1 and coprime:
            Bodd += d
    g_lb = 1 - n + (Bodd + 1) // 2
    return dict(n=n, degD=degD, Bodd=Bodd, disc_mult_hist=hist, genus_lb=g_lb)


def count_points(Fname, t, y, p, tmax=None):
    """affine F_p points of F(t,y)=0 (no multiplicity), by root finding in y for each t"""
    gp(f'gb_F={Fname};')
    tot = int(gp(f'my(c=0);for(tt=0,{p - 1 if tmax is None else tmax},my(g=subst(gb_F,{t},Mod(tt,{p})));if(g!=0,c+=#polrootsmod(lift(g),{p})));c'))
    return tot
