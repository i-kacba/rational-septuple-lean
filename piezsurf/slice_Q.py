"""Build slice over Q, squarefree, factor over Q, save P0 component, genus bounds mod two primes."""
import sys, time
from slices import slice_poly, P0
from pari_closure import gp
from genus_bound import genus_lower_bound
name=sys.argv[1]; fn=name.replace('/','_')
t=time.time()
desc,v1,v2=slice_poly(name,0)
print(name,desc,'built over Q',round(time.time()-t,1),gp(f'[poldegree(Hn,{v1}),poldegree(Hn,{v2})]'),flush=True)
gp(f'Hg=gcd(Hn,deriv(Hn,{v2})); Hs=if(poldegree(Hg,{v1})+poldegree(Hg,{v2})>0, Hn/Hg, Hn);')
print('squarefree',round(time.time()-t,1),gp(f'[poldegree(Hs,{v1}),poldegree(Hs,{v2})]'),flush=True)
gp('Fc=factor(Hs);')
print('factored',round(time.time()-t,1),gp(f'vector(#Fc~,i,[poldegree(Fc[i,1],{v1}),poldegree(Fc[i,1],{v2}),Fc[i,2]])'),flush=True)
ks=[i for i in range(1,int(gp('#Fc~'))+1) if gp(f'subst(subst(Fc[{i},1],{v1},{P0[v1]}),{v2},{P0[v2]})')==0]
print('P0 factors',ks,flush=True)
for k in ks:
    gp(f'FQ=Fc[{k},1]; write("slice_{fn}_P0factor_Q.gp", FQ);')
    for p in (1000003,1000033):
        gp(f'F0=FQ*Mod(1,{p});')
        for (tt,yy) in ((v1,v2),(v2,v1)):
            print('p',p,'factor',k,'t=',tt,'y=',yy,genus_lower_bound('F0',tt,yy,p),round(time.time()-t,1),flush=True)
