from richelot_graph import *
from itertools import permutations

def cross(a,b,c,d):
 if a is None:return (b-d)/(b-c)
 if b is None:return (a-c)/(a-d)
 if c is None:return (b-d)/(a-d)
 if d is None:return (a-c)/(b-c)
 return (a-c)*(b-d)/((a-d)*(b-c))

def invariant(rs):return min(tuple(sorted(cross(a,b,c,d) for d in rs if d not in (a,b,c))) for a,b,c in permutations(rs,3))
rr=model(xs[-1]);cache={invariant([F(r) for r in rr]+[None]):'source'}
def output(path,fac,L):
 rs=[(-F(s.Poly(f,x).nth(0)) if f!=1 else None) for f in fac];inv=invariant(rs)
 print(path,'same as',cache.get(inv),'scalar digits',len(str(abs(L.p))),flush=True);cache.setdefault(inv,path)
if __name__=='__main__':visit([x-s.Integer(r) for r in rr]+[s.Integer(1)],s.Integer(1),output=output)
