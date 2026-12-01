"""Slice components mod a large prime: factor norm polynomial, find component through P0,
Riemann-Hurwitz lower bound from odd-multiplicity part of the discriminant."""
import sys, time
from slices import slice_poly, P0, SLICES
from pari_closure import gp
name=sys.argv[1]; p=int(sys.argv[2]) if len(sys.argv)>2 else 1000003
t=time.time()
desc,v1,v2=slice_poly(name,p)
print(name,desc,'p=',p,'built',round(time.time()-t,2),flush=True)
print('deg num',gp(f'[poldegree(Hn,{v1}),poldegree(Hn,{v2})]'),flush=True)
gp('Fc=factor(Hn);')
print('factored',round(time.time()-t,2),flush=True)
print(gp(f'vector(#Fc~,i,[poldegree(Fc[i,1],{v1}),poldegree(Fc[i,1],{v2}),Fc[i,2]])'),flush=True)
vals=gp(f'vector(#Fc~,i,subst(subst(Fc[i,1],{v1},{P0[v1]}*one),{v2},{P0[v2]}*one))')
print('values at P0',vals,flush=True)
