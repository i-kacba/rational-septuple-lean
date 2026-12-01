import sys
from pathlib import Path
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'regconf'))
from superpositions_genus import analyze,u,z,fibre
from sympy import sympify,symbols,resultant,factor_list,degree
x,y,L=symbols('x y L');f=sympify(Path('exceptional_cycle_plane.txt').read_text())
if sys.argv[-1]=='L':
    P=factor_list(resultant(f,L-x*x*(1+2*y-y*y-x*x),y))[1];print([(degree(F,x),degree(F,L),n) for F,n in P],flush=True);g=max((F for F,n in P),key=lambda t:degree(t,x));Path('exceptional_cycle_L.txt').write_text(str(g));q=g.subs({L:u,x:z});D=int(degree(q,z));
    for i in (0,1,'infty'):
        print('branch',i,fibre(q,D,i),flush=True)
else:analyze(f.subs({x:u,y:z}))
