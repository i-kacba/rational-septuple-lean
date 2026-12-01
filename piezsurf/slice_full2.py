"""Build slice mod p, factor, save the component through P0, Riemann-Hurwitz parity genus bounds."""
import sys, time
from slices import slice_poly, P0
from pari_closure import gp
from genus_bound import genus_lower_bound
name=sys.argv[1]; p=int(sys.argv[2]) if len(sys.argv)>2 else 1000003
fn=name.replace('/','_')
t=time.time()
desc,v1,v2=slice_poly(name,p)
print(name,desc,'p=',p,'built',round(time.time()-t,2),'deg',gp(f'[poldegree(Hn,{v1}),poldegree(Hn,{v2})]'),flush=True)
gp(f'Hg=gcd(Hn,deriv(Hn,{v2})); Hs=if(poldegree(Hg,{v1})+poldegree(Hg,{v2})>0, Hn/Hg, Hn);')
print('squarefree deg',gp(f'[poldegree(Hs,{v1}),poldegree(Hs,{v2})]'),round(time.time()-t,2),flush=True)
gp('Fc=factor(Hs);')
print('factored',round(time.time()-t,2),gp(f'vector(#Fc~,i,[poldegree(Fc[i,1],{v1}),poldegree(Fc[i,1],{v2}),Fc[i,2]])'),flush=True)
ks=[i for i in range(1,int(gp('#Fc~'))+1) if gp(f'subst(subst(Fc[{i},1],{v1},{P0[v1]}*one),{v2},{P0[v2]}*one)')==0]
print('P0 factors',ks,flush=True)
for k in ks:
    gp(f'F0=Fc[{k},1]; write("slice_{fn}_P0factor_{p}.gp", lift(F0));')
    for (tt,yy) in ((v1,v2),(v2,v1)):
        res=genus_lower_bound('F0',tt,yy,p)
        print('factor',k,'t=',tt,'y=',yy,res,round(time.time()-t,1),flush=True)
