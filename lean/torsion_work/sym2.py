from sympy import *
s=symbols('s')
def add(A,B,P,Q,tangent=False):
    (x1,y1),(x2,y2)=P,Q
    j=(3*x1**2+2*A*x1+B)/(2*y1) if tangent else (y2-y1)/(x2-x1)
    h=j**2-A-x1-x2
    return (factor(simplify(h)), factor(simplify(j*(x1-h)-y1)))
A,B=-1,-s**2; P=(0,s)
Q2=add(A,B,P,P,True); Q3=add(A,B,Q2,P); Q4=add(A,B,Q3,P); Q5=add(A,B,Q4,P)
for n,Q in [(2,Q2),(3,Q3),(4,Q4),(5,Q5)]: print(n,'x=',Q[0]); print(n,'y=',Q[1])
