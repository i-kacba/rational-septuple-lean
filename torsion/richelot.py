from selmer import *
from fractions import Fraction as F
from math import isqrt
import sympy as sp
X=sp.symbols('X');RR=model(xs[-1]);base=[X-r for r in RR]+[1];
for i in range(1,6):
 for j in combinations(sorted(set(range(1,6))-{i}),2):
  k=sorted(set(range(1,6))-{i}-set(j))
  if j[0]>k[0]:continue
  groups=[(0,i),j,k];A=[sp.expand(base[j]*base[q]) for j,q in groups];C=[sp.expand(A[(i+1)%3].diff(X)*A[(i+2)%3]-A[(i+2)%3].diff(X)*A[(i+1)%3]) for i in range(3)];disc=[int(sp.discriminant(h,X)) for h in C];print(groups,[sf(F(v)) for v in disc],flush=True)
