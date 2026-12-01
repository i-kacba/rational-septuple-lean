import random
from gmpy2 import mpq, is_square
def issq(q): return q>=0 and is_square(q.numerator) and is_square(q.denominator)
random.seed(1); neg=sq=tot=0
for _ in range(20000):
    a=mpq(random.randint(1,20)*random.choice([-1,1]), random.randint(1,20))
    r=mpq(random.randint(-30,30), random.randint(1,30)); b=(r*r-1)/a
    m=mpq(random.randint(-30,30), random.randint(1,30)); den=b-a*m*m
    if b==0 or den==0: continue
    u=(2*a*m-2*b)/den; s=1+u; c=(s*s-1)/a
    if c==0: continue
    p=a*b*c
    D=(a+b+c+3*p)**2-(p*p+1)*(a*a+b*b+c*c-2*a*b-2*a*c-2*b*c-3)
    tot+=1; neg+= D<0; sq+= issq(-D)
print(tot,neg,sq)
