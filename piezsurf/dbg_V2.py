from pari_closure import gp
p=1000003
gp(f'one=Mod(1,{p});')
gp("Rtest='R; Atest='A; vr='r; vU='U; va='a;")
gp('V0=11/25; rr=21/10*one; UU=U*one; aa=Mod(one*A, A^2-V0*UU*(rr-1)^2/(2*rr-1));')
gp('L=clos(rr,UU,aa,one); G=L[1]; H=nrm(G); H=norm(H); Hn=numerator(H);')
print('Hn deg U',gp('poldegree(Hn,U)'), 'at U0', gp('subst(Hn,U,495/289*one)'))
print(gp('factor(Hn)[,2]~'), gp('apply(poldegree,factor(Hn)[,1]~)'))
