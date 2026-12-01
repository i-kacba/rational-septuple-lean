from sympy import *
w,s,x,y,r1,r2,r3,e1,e2,e3=symbols('w s x y r1 r2 r3 e1 e2 e3')
def add(A,B,P,Q,tangent=False):
    (x1,y1),(x2,y2)=P,Q
    j=(3*x1**2+2*A*x1+B)/(2*y1) if tangent else (y2-y1)/(x2-x1)
    h=j**2-A-x1-x2
    return (factor(simplify(h)), factor(simplify(j*(x1-h)-y1)))
# RegularFamily in w: a=(2-w^2)/(2w), s=(2+w^2)/(2w)
a=(2-w**2)/(2*w); S=(2+w**2)/(2*w)
b=factor((a-1/a+S)/2); c=factor((a-1/a-S)/2)
print('b=',b,' c=',c)
h=factor(a*b*c); A=factor(a*b+a*c+b*c); B=factor(a*b*c*(a+b+c))
print('h=',h,' A=',A,' B=',B)
P=(0,h); Spt=(1,-1/(4*a))
print('onE S:',simplify(Spt[1]**2-(1+A+B+h**2)))
S2=add(A,B,Spt,Spt,True); print('2S=',S2, ' -S=',(1,factor(1/(4*a))))
P2=add(A,B,P,P,True); print('2P=',P2)
P3=add(A,B,P2,P); print('3P=',P3,' -bc=',factor(-b*c))
# SmallMultiples 4P
A2,B2=-1,-s**2; P=(0,s)
Q2=add(A2,B2,P,P,True); Q3=add(A2,B2,Q2,P); Q4=add(A2,B2,Q3,P); Q5=add(A2,B2,Q4,P)
print('2P',Q2); print('3P',Q3); print('4P x numerator/denominator:',factor(Q4[0])); print('5P x:',factor(Q5[0]))
z=s**2
FiveX=(-24*z**6+608*z**5-768*z**4-9216*z**3+18432*z**2-8192*z)/(z**3+44*z**2-80*z+64)**2
print('5P check',simplify(Q5[0]-FiveX))
# halving: E: y^2=(x-e1)(x-e2)(x-e3), x0 = e1+r1^2 etc
x0=e1+r1**2
sub={e2:x0-r2**2,e3:x0-r3**2}
Ae=-(e1+e2+e3); Be=e1*e2+e1*e3+e2*e3
xq=x0+r1*r2+r1*r3+r2*r3; yq=(r1+r2)*(r1+r3)*(r2+r3)
cub=lambda X:(X-e1)*(X-e2)*(X-e3)
print('Q on E:',simplify((yq**2-cub(xq)).subs(sub)))
D=add(Ae.subs(sub),Be.subs(sub),(xq,yq),(xq,yq),True)
print('2Q=',simplify(D[0]-x0), factor(D[1]))
