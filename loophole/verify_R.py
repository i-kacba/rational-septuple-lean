# Symbolic check: septuple {a,-1/a,h,x(b),x(a/b),x(c),x(a/c)} pair radicands factor into
# (square) * product of the 7 forms 2(1+a^2),2(1+b^2),2(1+c^2),2(a^2+b^2),2(a^2+c^2),2(b^2+c^2),2(a^2+b^2c^2).
from sympy import symbols, factor, together, Rational
a,b,c=symbols('a b c')
x=lambda t:(a**2-t**2)/(a*(1+t**2))
S=[a,-1/a,(a**2-1)/(2*a),x(b),x(a/b),x(c),x(a/c)]
names=['a','-1/a','h','x(b)','x(a/b)','x(c)','x(a/c)']
for i in range(7):
    for j in range(i+1,7):
        print(names[i],names[j],':',factor(together(S[i]*S[j]+1)))
