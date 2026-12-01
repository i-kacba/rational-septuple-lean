from sympy import *
x,y,A,B,C,Y=symbols('x y A B C Y')
cub=lambda X:X**3+A*X**2+B*X+C
j=(3*x**2+2*A*x+B)/(2*y)
x3=j**2-A-2*x; y3=j*(x-x3)-y
G=together(y3**2-cub(x3))
num,den=fraction(G)
num=expand(num)
# num polynomial in y (even powers?) -> replace y^2 by Y
num=num.subs(y**8,Y**4).subs(y**6,Y**3).subs(y**4,Y**2).subs(y**2,Y)
print('odd y left:',num.has(y))
q=cancel(num/(Y-cub(x)))
print('exact:',simplify(num-q*(Y-cub(x)))==0)
c=factor(q/den.subs(y**2,Y) if False else q)
print('coeff numerator q =',factor(q))
print('den =',factor(den))
