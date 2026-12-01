from sympy import symbols, simplify, factor, together, solve, Eq
a,m,B,n=symbols('a mu beta nu')
x=lambda t:(a**2-t**2)/(a*(1+t**2))
b=x(B); c=x(1/B)
X=x(m)
N=factor(together((c-X)/(1+b*X)))
print('N(x(mu)) =',N)
# try to express N(x(mu)) = x(f(mu)); solve x(nu)=N for nu
sol=solve(Eq(x(n),N),n)
print('nu =',[factor(s) for s in sol])
