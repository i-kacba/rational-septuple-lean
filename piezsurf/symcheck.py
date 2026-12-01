from slices import slice_poly
from pari_closure import gp
slice_poly('r',0)
gp('Fc=factor(Hn); F1=Fc[1,1]; F2=Fc[2,1];')
print('F2(U,a) vs F1(U,-a):', gp('my(G=subst(F1,a,-a)); [G/F2, G/F1]'))
print('F1(U,-a)/F1 :', gp('type(subst(F1,a,-a)/F1)'), ' F1(U,-a)/F2:', gp('type(subst(F1,a,-a)/F2)'))
# other candidate symmetry: U -> M/U (ac<->bd swap) with a -> ?
gp('M0=(21/10+1)*(2*21/10-1)/(21/10-1);')
print('F1(M/U,a) relation:', gp('my(G=numerator(subst(F1,U,M0/U))); [type(G/F1), type(G/F2)]'))
