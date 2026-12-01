import time
from slices import slice_poly, P0
from pari_closure import gp
from genus_bound import genus_lower_bound
t=time.time()
desc,v1,v2=slice_poly('U',0)
gp('Fc=factor(Hn);')
k=[i for i in range(1,int(gp('#Fc~'))+1) if gp(f'subst(subst(Fc[{i},1],r,21/10),a,363/680)')==0][0]
print('P0 factor',k,gp(f'[poldegree(Fc[{k},1],r),poldegree(Fc[{k},1],a)]'),round(time.time()-t,1),flush=True)
gp(f'FQ=Fc[{k},1]; write("slice_U_factor.gp", FQ);')
for p in (1000003, 1000033):
    gp(f'F0=FQ*Mod(1,{p});')
    for (tt,yy) in (('r','a'),('a','r')):
        res=genus_lower_bound('F0',tt,yy,p)
        print('p',p,'t=',tt,'y=',yy,res,round(time.time()-t,1),flush=True)
# ramification over E_U0: odd-mult disc roots in r not at branch pts of T1^2 = 1+M(r)/U0
p=1000003
gp(f'F0=FQ*Mod(1,{p}); D=poldisc(F0,a); fa=factor(D); br=(495/289)*(r-1)+(r+1)*(2*r-1); lc=polcoef(F0,poldegree(F0,a),a);')
print('E_U0 branch poly',gp('br'))
odd=gp('my(s=0);for(i=1,#fa~,if(fa[i,2]%2==1 && poldegree(gcd(fa[i,1],br*(r-1)*lc))==0, s+=poldegree(fa[i,1])));s')
print('odd-multiplicity disc degree away from E_U0 branch points and lc:',odd)
