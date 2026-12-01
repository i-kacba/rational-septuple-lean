from slices import slice_poly
from pari_closure import gp
slice_poly('r',0)
gp('Fc=factor(Hn); k=select(i->subst(subst(Fc[i,1],U,495/289),a,363/680)==0,[1..#Fc~])[1]; write("slice_r_P0factor_Q.gp",Fc[k,1]);')
print('ok')
