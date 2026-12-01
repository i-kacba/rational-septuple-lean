"""Find a split finite-field fibre of Paper 122's explicit family."""
from collections import defaultdict
from itertools import combinations


def interpolation_rank(xs, roots, p):
    pairs = list(combinations(range(6), 2))
    basis = lambda xmax: [(i,j) for i in range(xmax+1) for j in range(i,xmax+1)]
    matrix = []
    for (i,j), r in zip(pairs, roots):
        a,b = xs[i],xs[j]
        def m(k,l):
            return a**k*b**l + (0 if k == l else a**l*b**k)
        matrix.append([m(k,l)%p for k,l in basis(3)] + [(-r*m(k,l))%p for k,l in basis(2)])
    rank = 0
    for c in range(16):
        for i in range(rank,15):
            if matrix[i][c]:
                matrix[rank],matrix[i] = matrix[i],matrix[rank]
                break
        else:
            continue
        row = matrix[rank]
        inv = pow(row[c],-1,p)
        for i in range(rank+1,15):
            t = matrix[i][c]*inv
            matrix[i] = [(a-t*b)%p for a,b in zip(matrix[i],row)]
        rank += 1
    return rank


def control():
    for prime in (73, 101, 137, 173, 211, 251):
        inv = lambda x: pow(x % prime, -1, prime)
        for lam in range(prime):
            if (5-lam*lam) % prime == 0:
                continue
            r = 4*(lam+1)*inv(5-lam*lam) % prime
            if (r*(r-2)*(5*r-4)*(2+lam*r)) % prime == 0:
                continue
            s = (r-1)*(5*r-8)*inv(5*r-4) % prime
            t = (r-1)*(r-2)**2*inv(5*r-4) % prime
            k = (5*r*r-4*r+4)*inv((r-2)**2) % prime
            d = (r-2)**2*inv(5*r-4) % prime
            c0 = (r-1)*(r-2)**4*inv((5*r-4)**2) % prime
            an = (5*r**4-4*r**3-70*r*r+132*r-64)*inv((r-2)**2*(5*r-4)) % prime
            bn = -(5*r*r+2*r-8)*inv((r-2)**2) % prime
            cn = 2*(5*r**3-14*r*r-4*r+8)*inv((r-2)**4) % prime
            ad = (25*r**3-130*r*r+184*r-80)*inv((r-2)**2*(5*r-4)) % prime
            bd = -2*(5*r-6)*inv((r-2)**2) % prime
            cd = 4*(5*r-4)*inv((r-2)**3) % prime
            alpha = (r-2)*inv(2*r) % prime
            A = (2+lam*r)*inv(2*r) % prime
            sigma = A*A*inv(alpha) % prime
            q = lambda x: (x*x-s*x+t) % prime
            for h in range(1, prime):
                if (c0+h) % prime == 0:
                    continue
                fibres = defaultdict(list)
                for u in range(prime):
                    p = u*q(u) % prime
                    if p == 0:
                        continue
                    n2 = q(u)*(d-s*u)+h*(1+bn*u+cn*u*u)
                    d2 = d*q(u)+h*(1+bd*u+cd*u*u)
                    f = (u*p*p-2*p*n2+(1+k*u)*d2*d2) % prime
                    fibres[f*inv(p*p) % prime].append(u)
                for z, us in fibres.items():
                    if len(us) != 7:
                        continue
                    xs = [(alpha+sigma*u) % prime for u in us]
                    if not all(xs):
                        continue
                    roots = []
                    for i,j in combinations(range(7), 2):
                        u,v = us[i],us[j]
                        q0 = q(u)+q(v)-t
                        wN = q0+an*u*v+bn*u*v*(u+v)+cn*u*u*v*v
                        wD = q0+ad*u*v+bd*u*v*(u+v)+cd*u*u*v*v
                        N = q(u)*q(v)*(u*v+d)+h*wN
                        D = (d*q(u)*q(v)+h*wD) % prime
                        if D == 0:
                            break
                        w = A*N*inv(D) % prime
                        assert (w*w-1-xs[i]*xs[j]) % prime == 0
                        if j < 6:
                            roots.append(w)
                    else:
                        inv_sigma = inv(sigma)
                        for x, u in zip(xs[:6], us[:6]):
                            pl = u*q(u)*inv_sigma**3 % prime
                            n2 = q(u)*(d-s*u)+h*(1+bn*u+cn*u*u)
                            nl = (n2*inv_sigma**2-3*alpha*pl) % prime
                            dl = (d*q(u)+h*(1+bd*u+cd*u*u))*inv_sigma**2*inv(A) % prime
                            V = pl**2
                            U = 2*pl*nl+(sum(xs[:6])-x)*V-x*dl**2
                            assert (U+xs[6]*V) % prime == 0
                        rank = interpolation_rank(xs[:6], roots, prime)
                        print('finite-field fibre',prime,lam,r,h,z,xs,'rank',rank,flush=True)
                        with open('paper122.control.mod','w') as f:
                            print(0,sum(1 << i for i,v in enumerate(roots) if v),file=f)
                            for _ in range(2):
                                print(prime,*xs[:6],*roots,file=f)
                        return
    raise RuntimeError('no split test fibre')


if __name__ == '__main__':
    control()
