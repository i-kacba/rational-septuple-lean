from sympy import *
A,B,C,X,Y,Z,W=symbols('A B C X Y Z W')
P1=A*W**2+B*W+C; P2=X*W**2+Y*W+Z
Lc=A*Y-B*X; Nc=A*Z-C*X; Hc=B*Z-C*Y
R=expand(Nc**2-Lc*Hc)
S=Matrix([[A,B,C,0],[0,A,B,C],[X,Y,Z,0],[0,X,Y,Z]])
D=expand(S.det()); print('det/R', factor(D/R))
adj=S.adjugate()
u=expand(adj[3,0]*W+adj[3,1]); v=expand(adj[3,2]*W+adj[3,3])
k=simplify(D/R)
print('u=',factor(u/k)); print('v=',factor(v/k))
print(expand((u*P1+v*P2)/k-R))
