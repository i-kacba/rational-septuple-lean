from regseven_ref import forms
def leg(x,l):
    x%=l
    return 0 if x==0 else (1 if pow(x,(l-1)//2,l)==1 else -1)
import statistics
for l in [23,31,47,59,71,79,103,107,127,151,163,167,191,199]:
    pts=[(x,1) for x in range(l)]+[(1,0)]
    ds=[]
    for (p,q) in pts:
        c=0
        for (r,s) in pts:
            F1,F2,_,_=forms(p,q,r,s)
            c+= leg(F1,l)!=-1 and leg(F2,l)!=-1
        ds.append(c/(l+1))
    ds.sort()
    print(l,'min %.3f q10 %.3f median %.3f max %.3f'%(ds[0],ds[len(ds)//10],ds[len(ds)//2],ds[-1]))
