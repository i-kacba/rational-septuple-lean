"""The three nontrivial square classes on the surviving anchored genus-three components."""
from mirror_planes import Pari, ROOT, json, anchored, factors_for
from mirror_genus import Projection
from mirror_scan import integral, toric_factors
from cartier_factors import subset_sums


def run(row):
    par=Pari();par.allocatemem(128<<20,512<<20,silent=True);par.default('nbthreads',1)
    axis=par.varhigher('spoke_axis');base=par.varlower('spoke_base');last=par.varhigher('spoke_last')
    s=par.varhigher('square_class');x,y,w=map(par,['x','y','w'])
    key=','.join(map(str,row));cache=ROOT/'disproof'/'.mirror-cache'/(key+'.json')
    if cache.exists():
        equation=json.loads(cache.read_text())[2][0]
    else:
        equation=str(factors_for(par,row,anchored(par))[2][0])
    plane=par(equation.replace('**','^')).substvec([par('u'),y],[axis,base])
    model=json.loads((ROOT/'regconf'/('mirror_'+key.replace(',','_')+'.json')).read_text())
    forms=[]
    for equation in model['remaining']:
        f=par(equation).substvec([x,y,w],[axis,base,last])
        forms.append(par.Polrev([par.Mod(f.polcoef(i,last),plane) for i in range(f.poldegree(last)+1)],last))
    joint=par.gcd(*forms);assert joint.poldegree(last)==1
    last_spoke=-joint.polcoef(0,last)/joint.polcoef(1,last)
    mate=1+2*base-base**2-axis; complement=1-axis*mate
    nonsquare, square=(axis,mate) if row[1]==603 else (mate,axis)

    def projection(h):
        r=par.Mod(h,plane).lift(axis)
        result=plane.polresultant(s*r.denominator()-r.numerator(),axis)
        [(g,m)]=[(g,m) for g,m in zip(*par.factor(result)) if g.poldegree(s)>0]
        assert m==1
        return g,g.subst(s,s*s)

    for name,h in [('other spoke',square),('W(1-L)',(last_spoke*complement).lift(axis))]:
        g,lift=projection(h);pairs=list(zip(*par.factor(lift)))
        assert len(pairs)==2 and all(m==1 for _,m in pairs)
        a,b=[f for f,_ in pairs]
        assert a.subst(s,-s)*b.pollead(s)==b*a.subst(s,-s).pollead(s)
        print(key,name,'square in the function field',flush=True)

    for name,h,dimension,primes in [('1-L',complement,4,[41]),('spoke',nonsquare,10,[41,53]),
                                     ('spoke*(1-L)',nonsquare*complement,12,[37,59])]:
        g,lift=projection(h);pr=Projection(par,g,s,base)
        odd=sum(n for a in (0,None) for e,n in pr.profile(a).items() if e%2)
        assert 2+odd//2==dimension and odd>0
        possible=set(range(1,dimension))
        for p in primes:
            assert integral(par,lift,s,base,p) or integral(par,lift,base,s,p)
            assert integral(par,g,s,base,p) or integral(par,g,base,s,p)
            ds=toric_factors(par,lift,s,base,p);base_degrees=toric_factors(par,g,s,base,p)
            assert sum(ds)==3+dimension and sum(base_degrees)==3
            for d in base_degrees:ds.remove(d)
            possible &= subset_sums(ds)
            print(key,name,'odd places',odd,'prime',p,'Prym degrees',ds,flush=True)
        assert not possible


if __name__=='__main__':
    for marks in [(560,603,610),(560,604,610)]:run(marks)
