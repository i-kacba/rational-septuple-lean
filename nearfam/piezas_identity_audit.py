import sympy as s

r,U,V,A,B,c,q,p,M=s.symbols('r U V A B c q p M')
rr=r/(r-1)
pp=r*r-1; qq=rr*rr-1; mm=s.cancel(pp*qq)
assert s.cancel(mm-1-2*r*rr)==0
assert s.cancel((mm+1+2*qq)/(mm-1)-rr)==0
assert s.cancel((mm+1+2*pp)/(mm-1)-r)==0
assert s.cancel(((1/mm-1)*(1/mm-9)) / (2*r/(mm*(r-1)))**2 - (9*r*r+4*r-4))==0
assert s.discriminant(9*r*r+4*r-4,r)!=0

L=c+A*p+B*V; K=A*V/q+B; H=(1+V)*(V+M)/q
N=(L+K*U)**2-H*(1+U)*(U+M)
assert s.cancel(s.discriminant(N,U)-H*(4*(L-K)*(L-M*K)+H*(M-1)**2))==0
G=c+2*A*p-(M+1)*B
for R in [(L-K).subs(V,-M),(L-M*K).subs(V,-1)]:
    assert s.expand((R-G).subs(M,p*q))==0
dif=s.cancel((M*(L-K).subs(V,-1)-(L-M*K).subs(V,-M)-c*(M-1)).subs(M,p*q))
assert dif==0
assert s.expand(s.Matrix([[2*p,-(M+1)],[-(M+1),2*q]]).det().subs(p*q,M)+(M-1)**2)==0
for relation in (mm-1+2*pp*rr-(mm+1)*r,mm-1+2*qq*r-(mm+1)*rr):
    assert s.cancel(relation)==0
print('Piezas identities, reciprocal parameter, residue distinctness and norm discriminant checked')
