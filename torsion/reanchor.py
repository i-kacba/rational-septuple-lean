from known import *

def rt(v): assert square(v);return F(isqrt(v.numerator),isqrt(v.denominator))
def labs(q,vals):return [rt(q*(q-c)/(1+q*c)) for c in vals]
def phys(a,t):return (a*a-t*t)/(a*(1+t*t))

def rec(cands,vertices,acc,out):
 if len(acc)>=4:out.add(tuple(sorted(acc)))
 for j,u in enumerate(cands):rec([v for v in cands[j+1:] if v in vertices[u]],vertices,acc+[u],out)

if __name__=='__main__':
 ss=labs(a,xs[2:]);H={a,*ss,*(v*w/a for v,w in combinations(ss,2))};H|={1/v for v in H};ds=set();sz={}
 for q0 in sorted(H):
  H0=sorted(H-{q0});graph={u:{v for v in H0 if v!=u and u*v/q0 in H} for u in H0};out=set();rec(H0,graph,[],out)
  for labs0 in out:
    vv=tuple(sorted((q0,-1/q0,*(phys(q0,t) for t in labs0))))
    assert len(vv)==len(set(vv)) and 0 not in vv and all(square(1+u*w) for u,w in combinations(vv,2))
    vv=min(vv,tuple(sorted(-v for v in vv)));ds.add(vv)
 print('class representative count',len(H),'distinct sets up to global sign',len(ds));
 for v in sorted(ds):print(*v)
