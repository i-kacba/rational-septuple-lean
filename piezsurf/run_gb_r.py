import time
from slices import slice_poly, P0
from pari_closure import gp
from genus_bound import genus_lower_bound
p=1000003
t=time.time()
desc,v1,v2=slice_poly('r',p)
gp('Fc=factor(Hn);')
print('factored',round(time.time()-t,1),gp(f'vector(#Fc~,i,[poldegree(Fc[i,1],{v1}),poldegree(Fc[i,1],{v2}),Fc[i,2]])'),flush=True)
vals=gp(f'vector(#Fc~,i,subst(subst(Fc[i,1],{v1},{P0[v1]}*one),{v2},{P0[v2]}*one))')
print('vals at P0',vals)
for i in range(1,int(gp('#Fc~'))+1):
    gp(f'F0=Fc[{i},1];')
    # y=a, t=U  and y=U, t=a
    for (tt,yy) in (('U','a'),('a','U')):
        res=genus_lower_bound('F0',tt,yy,p)
        print('factor',i,'t=',tt,'y=',yy,res,round(time.time()-t,1),flush=True)
    # double cover W1: U=W^2-1
    gp("F0W=subst(F0,U,W^2-1);")
    print('W-model factor count',gp('#factor(F0W)~'),flush=True)
    res=genus_lower_bound('F0W','a','W',p)
    print('factor',i,'(a,W1) model',res,round(time.time()-t,1),flush=True)
