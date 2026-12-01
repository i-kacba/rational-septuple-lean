import time
from pari_closure import gp
p=101
t=time.time()
gp(f'one=Mod(1,{p}); rr=21/10*one;')
gp("Rtest='R; Uv='U; av='a;")
print(gp("variables()"))
gp('L=clos(rr,Uv*one,av*one,one);')
print('clos built',time.time()-t,flush=True)
gp('H=nrm(L[1]); Hn=numerator(H); Hd=denominator(H);')
print('norm',time.time()-t,flush=True)
print(gp('[poldegree(Hn,U),poldegree(Hn,a)]'), gp('[poldegree(Hd,U),poldegree(Hd,a)]'))
gp('F=factor(Hn);')
print('factored',time.time()-t)
print(gp('vector(#F~,i,[poldegree(F[i,1],U),poldegree(F[i,1],a),F[i,2]])'))
