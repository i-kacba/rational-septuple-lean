"""Numerical functional equation and central derivatives for the common genus-four Jacobian."""
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from cypari2 import Pari

HERE = Path(__file__).resolve().parent
CONDUCTOR = 2**4 * 3**2 * 19 * 32189


def dirichlet(par, bound):
    primes = list(map(int, par.primes([2, bound])))
    jobs = []
    for p in primes[2:]:
        for degree in range(1, (3 if p in (19, 32189) else 4) + 1):
            if p**degree > bound:
                break
            row = [p, degree]
            if degree > 1:
                g = par.minpoly(par.ffprimroot(par.ffgen(p**degree)))
                row.extend(int(g.polcoef(i).lift()) for i in range(degree))
            jobs.append(' '.join(map(str, row)))
    with TemporaryDirectory() as tmp:
        binary = Path(tmp) / 'counts'
        subprocess.run(['g++', '-O3', '-std=c++17', str(HERE/'trigonal_counts.cpp'),
                        '-o', str(binary)], check=True)
        raw = subprocess.run([binary], input='\n'.join(jobs), check=True,
                             text=True, capture_output=True).stdout
    counts = {(p,d): n for p,d,n in (map(int, s.split()) for s in raw.splitlines())}
    for p, expected in [(5,[14,26,149,598]), (23,[24,570,12117,279814])]:
        for d, n in enumerate(expected, 1):
            if (p,d) in counts:
                assert counts[p,d] == n

    x = par('x')
    local = {2: (1-x*x)*(1+2*x+2*x*x),
             3: (1+x+x*x)*(1+4*x+9*x*x+12*x**3+9*x**4)}
    for p in primes[2:]:
        torus = {19: 1, 32189: -1}.get(p, 0)
        genus = 3 if torus else 4
        # A node contributes its torus eigenvalue to H^1 of the special fibre.
        sums = [p**d + 1 - counts[p,d] - torus**d for d in range(1,genus+1) if (p,d) in counts]
        c = [1]
        for d in range(1,len(sums)+1):
            v = -sum(c[d-i] * sums[i-1] for i in range(1,d+1))
            assert v % d == 0
            c.append(v//d)
        if len(sums) == genus:
            c.extend(c[i] * p**(genus-i) for i in range(genus-1,-1,-1))
        local[p] = par.Polrev(c)*(1-torus*x)
    a = [0]*(bound+1)
    a[1] = 1
    for p in primes:
        c = list(map(int, local[p].Vecrev()))
        series, power = [1], p
        while power <= bound:
            d = len(series)
            series.append(-sum(c[j]*series[d-j] for j in range(1,min(d,len(c)-1)+1)))
            for n in range(1,bound//power+1):
                if n % p and a[n]:
                    a[n*power] = a[n]*series[-1]
            power *= p
    print('Euler polynomials', {p:str(local[p]) for p in (2,3,5,7,19)}, flush=True)
    if 32189 in local:
        print('trace at 32189', -int(local[32189].polcoef(1)), flush=True)
    return a[1:]


def main():
    par = Pari()
    par.default('nbthreads',1)
    par.allocatemem(128<<20,512<<20,silent=True)
    bits = int(sys.argv[1]) if len(sys.argv)>1 else 64
    gamma = [0]*4+[1]*4
    empty = par.lfuncreate([par('n->vector(n,i,0)'),0,gamma,2,CONDUCTOR,-1])
    bound = max(int(sys.argv[2]) if len(sys.argv)>2 else 465000,
                int(par.lfuncost(empty,[1,0,0],3,precision=bits)[0])+20)
    print('conductor', CONDUCTOR, 'bits', bits, 'coefficients', bound, flush=True)
    a = dirichlet(par,bound)
    for sign in (-1,1):
        data = par.lfuncreate([a,0,gamma,2,CONDUCTOR,sign])
        errors = [int(par.lfuncheckfeq(data,t,precision=bits)) for t in (par(17)/16,par(9)/8)]
        print('sign',sign,'functional-equation errors (log2)',errors,flush=True)
        if max(errors) < -15:
            init = par.lfuninit(data,[1,0,0],3,precision=bits)
            print('central derivatives', [str(par.lfun(init,1,j,precision=bits)) for j in range(4)],flush=True)


if __name__ == '__main__':
    main()
