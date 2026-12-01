import time
from pari_closure import gp
import boundary
from genus_bound import genus_lower_bound
p=1000003
t=time.time()
gp(f'one=Mod(1,{p}); vm=\'mu; vk=\'k; va=\'a;')
gp('L=bnd(a*one,k*one,mu*one,-1,1); N1=numerator(L[1]); N2=numerator(L[2]);')
print('degs N1 (a,k,mu)',gp('[poldegree(N1,a),poldegree(N1,k),poldegree(N1,mu)]'),'N2',gp('[poldegree(N2,a),poldegree(N2,k),poldegree(N2,mu)]'),round(time.time()-t,1),flush=True)
# remove content factors
gp('f1=factor(N1); f2=factor(N2);')
print('N1 factors',gp('vector(#f1~,i,[poldegree(f1[i,1],a),poldegree(f1[i,1],k),poldegree(f1[i,1],mu),f1[i,2]])'),flush=True)
print('N2 factors',gp('vector(#f2~,i,[poldegree(f2[i,1],a),poldegree(f2[i,1],k),poldegree(f2[i,1],mu),f2[i,2]])'),round(time.time()-t,1),flush=True)
pt='a=363/680;k=6/5;mu=170/121'
v1=gp('vector(#f1~,i,subst(subst(subst(f1[i,1],a,363/680*one),k,6/5*one),mu,170/121*one))')
v2=gp('vector(#f2~,i,subst(subst(subst(f2[i,1],a,363/680*one),k,6/5*one),mu,170/121*one))')
print('vals',v1,v2,flush=True)
i1=[i+1 for i,x in enumerate(v1) if x==0][0]; i2=[i+1 for i,x in enumerate(v2) if x==0][0]
gp(f'P1=f1[{i1},1]; P2=f2[{i2},1];')
gp('Rs=polresultant(P1,P2,mu);')
print('resultant degs (a,k)',gp('[poldegree(Rs,a),poldegree(Rs,k)]'),round(time.time()-t,1),flush=True)
gp('fr=factor(Rs);')
print('res factors',gp('vector(#fr~,i,[poldegree(fr[i,1],a),poldegree(fr[i,1],k),fr[i,2]])'),round(time.time()-t,1),flush=True)
vr=gp('vector(#fr~,i,subst(subst(fr[i,1],a,363/680*one),k,6/5*one))')
print('vals',vr,flush=True)
for i,x in enumerate(vr):
    if x==0:
        gp(f'Z=fr[{i+1},1]; write("Z0_factor_{p}.gp",lift(Z));')
        for (tt,yy) in (('a','k'),('k','a')):
            print('Z0 component',i+1,'t=',tt,genus_lower_bound('Z',tt,yy,p),round(time.time()-t,1),flush=True)
