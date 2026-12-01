"""Eliminate the third signed, normalized spoke on the three-cycle of anchored R4s."""
import sympy as s
from pathlib import Path
x,y,z=s.symbols('x y z'); f=lambda a,b:a*a*(1+2*b-b*b-a*a)
u=f(x,y);v=f(y,z);w=f(z,x)
if __name__=='__main__':
 R=s.resultant(v-u,w-u,z);factor=s.factor_list(R);print([(s.degree(a,x),s.degree(a,y),m,str(a)[:150]) for a,m in factor[1]],flush=True)
 for a,m in factor[1]:
    if s.degree(a,x)>4 and s.degree(a,y)>4:
        Path('exceptional_cycle_plane.txt').write_text(str(a)); disc=s.factor_list(s.discriminant(a,y));print('disc',[(s.degree(b,x),n,str(b)[:90]) for b,n in disc[1]],flush=True)
