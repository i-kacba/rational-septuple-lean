"""Closure equation via PARI over F_p (or Q) with R handled as Mod(R, R^2-R2).

closure_norm(r, U_or_var, a_var, p) returns numerator of G(R)*G(-R) as polynomial.
"""
import cypari2
pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
gp = pari

gp('es(L,k)=my(s=0);forsubset([#L,k],S,s+=prod(i=1,k,L[S[i]]));s')
gp('R5(L)=(es(L,1)-es(L,5))^2-4*(1+es(L,2)+es(L,4))')
gp('fsum(L)=my(m=prod(i=1,#L,L[i]));2*(es(L,1)*(m+1)+2*es(L,3))/(m-1)^2')
# closure as element of K[R]/(R^2-R2) where K is a rational function field; inputs r,U,a (any types)
gp('''clos(r,U,a,one)=
  my(pp=r^2-1, s=r/(r-1), q=(2*r-1)/(r-1)^2, M, V, b, c, d, R2, N, e, f, x, G);
  M=pp*q; V=a^2*q/U; b=V/a; c=U/a; d=pp/a;
  R2=r^2*s^2*(1+U)*(1+M/U)*(1+V)*(1+M/V);
  N=es([a,b,c,d],1)*(M+1)+2*es([a,b,c,d],3);
  e=(N-2*Mod(one*'R,'R^2-R2))/(M-1)^2; f=(N+2*Mod(one*'R,'R^2-R2))/(M-1)^2;
  x=fsum([a,b,c,e])-d;
  G=R5([b,d,e,f,x]);
  [G, R2, e, f, x]''')
gp('''nrm(G)=my(L=lift(G), g0=polcoef(L,0,'R), g1=polcoef(L,1,'R), R2=G.mod); g0^2-g1^2*(-polcoef(R2,0,'R))''')
