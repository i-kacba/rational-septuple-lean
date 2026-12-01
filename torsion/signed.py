import sympy as s
from functools import reduce
x=s.symbols('x'); t=16*x
q=s.factor(32*(t*t-128)/(t*(t*t-512)));p=s.factor(-2*(t*t-24*t+256)*(t*t+24*t+256)/((t*t-512)*(t*t-128)))
A0=3*t**8-4864*t**6-589824*t**4+402653184*t**2-68719476736
A1=t**10+2048*t**8-1310720*t**6+2432696320*t**4-584115552256*t**2+17592186044416
A2=t**8-7424*t**6-1769472*t**4-134217728*t**2+68719476736
A3=t**10+1024*t**8+3145728*t**6-1593835520*t**4+584115552256*t**2-52776558133248
a=s.factor(-q*A0*A1/(A2*A3));print('q,p,a',q,p,a)
for name,mu in [('4,7',q*q/(a*p)),('5,6',a*p*q*q),('5,7',a*p*p)]:
 mu=s.factor(mu);num,den=s.fraction(mu);f=s.factor((1+q*q)*(num*num+den*den));print(name, 'factor degrees:', [(s.degree(g,x),e) for g,e in s.factor_list(s.fraction(f)[0])[1]]);n,d=s.fraction(f);k,factors=s.factor_list(n*d);H=k*s.prod(f for f,e in factors if e%2);print('H degree',s.degree(H,x), 'reciprocal',s.factor(H/H.subs(x,1/x)));print('exponents',[(s.degree(g,x),e) for g,e in s.factor_list(H)[1]]);
