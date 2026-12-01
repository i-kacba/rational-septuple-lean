# Verify T-formulation: a=-1/T, -1/a=T, c(t)=(T^2 t^2-1)/(T(1+t^2)), t in A_D (D=1+T^2 class)
import random, itertools
from gmpy2 import mpq, is_square
def issq(q): return q>=0 and is_square(q.numerator) and is_square(q.denominator)
def inA(T,x): return issq((1+T*T)*(1+x*x))
def A_param(T,k):
    # conic (1+T^2)(1+x^2)=y^2 through x=T: line x=T+k*(stuff) -> use y=(1+T^2)+k(x-T)
    # (1+T^2)(1+x^2) = ((1+T^2)+k(x-T))^2 ; x!=T root:
    D=1+T*T
    # D + D x^2 = D^2 + 2Dk(x-T) + k^2 (x-T)^2 ; let z=x-T: D + D(T+z)^2 - D^2 = 2Dkz + k^2 z^2
    # D(1+T^2) - D^2 = 0, so: 2DTz + D z^2 = 2Dk z + k^2 z^2 -> z(D-k^2) = 2D(k-T)
    if D==k*k: return None
    z=2*D*(k-T)/(D-k*k); return T+z
random.seed(7); ok=bad=0
for _ in range(3000):
    T=mpq(random.randint(1,40),random.randint(1,40))
    ts=[A_param(T,mpq(random.randint(-30,30),random.randint(1,30))) for _ in range(6)]
    ts=[t for t in ts if t is not None and t!=0]
    a=-1/T
    for t in ts:
        assert inA(T,t)
        c=(T*T*t*t-1)/(T*(1+t*t))
        assert issq(a*c+1) and issq(T*c+1), (T,t)
    for s,t in itertools.combinations(ts,2):
        cs=(T*T*s*s-1)/(T*(1+s*s)); ct=(T*T*t*t-1)/(T*(1+t*t))
        lhs=issq(cs*ct+1); rhs=inA(T,T*s*t)
        if lhs==rhs: ok+=1
        else: bad+=1
print("agree",ok,"disagree",bad)
