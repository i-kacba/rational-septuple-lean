import time
from slices import slice_poly
from pari_closure import gp
t=time.time()
slice_poly('V',0)
print('built',round(time.time()-t),gp('[poldegree(Hn,r),poldegree(Hn,U)]'),flush=True)
gp('Hg=gcd(Hn,deriv(Hn,U)); Hs=Hn/Hg;')
print('sqfree',round(time.time()-t),gp('[poldegree(Hs,r),poldegree(Hs,U)]'),flush=True)
gp('Fc=factor(Hs); k=select(i->subst(subst(Fc[i,1],r,21/10),U,495/289)==0,[1..#Fc~])[1]; write("slice_V_P0factor_Q.gp",Fc[k,1]);')
print('factored',round(time.time()-t),gp('vector(#Fc~,i,[poldegree(Fc[i,1],r),poldegree(Fc[i,1],U),Fc[i,2]])'),flush=True)
