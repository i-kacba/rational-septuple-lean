from pari_closure import gp
p=1000003
gp(f'one=Mod(1,{p});')
gp("Rtest='R; Atest='A; vr='r; vU='U; va='a;")
gp('V0=11/25; rr=21/10*one; UU=U*one; aa=Mod(one*A, A^2-V0*UU*(rr-1)^2/(2*rr-1));')
gp('L=clos(rr,UU,aa,one); G=L[1]; H=nrm(G);')
print(gp('type(H)'), gp('variables(H)'))
gp('H=lift(H); Hn0=numerator(H); Hd0=denominator(H);')
print('Hn0 vars',gp('variables(Hn0)'),'deg A',gp('poldegree(Hn0,A)'),'deg U',gp('poldegree(Hn0,U)'))
gp('Am=aa.mod; Hn=polresultant(Hn0, Am, A);')
print('Hn deg U',gp('poldegree(Hn,U)'))
print('at U0:',gp('subst(Hn,U,495/289*one)'))
