from pathlib import Path
import json
from cypari2 import Pari

P=Pari()
P('t'); k=P('k'); v=P('v')
DIR=Path(__file__).resolve().parent
data=json.loads((DIR/'sources/p129_data.json').read_text())
H=sum(P(c)*v**j*k**i for (j,i),c in data['plane'])
pols={name: {x:P(y) for x,y in d.items()} for name,d in json.loads((DIR/'p129_radicals.json').read_text()).items()}
print('H infinity chart', P.factor(sum(P(c)*k**i for (j,i),c in data['plane'] if i+j==8)))
print('raw num degrees',[max(i+j for i in range(5) for j in [x['num'].polcoef(i,k).poldegree(v)]) for x in pols.values()])
for w in [P(0),P('1/2'),P('-1/2')]:
    print(w,'H0',P.factor(P.subst(H,v,w)))
    print('numerators',*[P.factor(P.subst(x['num'],v,w)) for x in pols.values()])
for g,e in zip(*P.factor(P.poldisc(H,k))):
    if g.poldegree(v)==9:
        w=P.Mod(v,g);H0=P.subst(H,v,w)
        print('degree9 repeated gcd',P.gcd(H0,H0.deriv(k)).poldegree(k),flush=True)
        print('num gcd',*[P.gcd(P.subst(x['num'],v,w),H0).poldegree(k) for x in pols.values()],flush=True)
