from fractions import Fraction as F
from itertools import combinations
from math import isqrt
from cypari2 import Pari
p=Pari()

def sq(t):return t>=0 and isqrt(t.numerator)**2==t.numerator and isqrt(t.denominator)**2==t.denominator

def tup(arr):assert len(set(arr))==len(arr) and 0 not in arr and all(sq(1+x*y) for x,y in combinations(arr,2))

def tripleE(a,b,c):
 h=a*b*c;return p.ellinit([0,a*b+a*c+b*c,0,h*(a+b+c),h*h])

def check():
 a,b,c=F(1,12),F(-644,75),F(-333,100);tup([a,-1/a,b,c,F(-4004,1875)]);assert list(p.elltors(tripleE(a,b,c))[1])==[2,2];assert c*(a-b)<0 and b*(a-c)<0
 for k in (F(3),F(8,3),F(13,2)):
  a=(k-2/k)/2;s=(k+2/k)/2;b=(a-1/a+s)/2;c=(a-1/a-s)/2;A=tripleE(a,b,c);h=a*b*c;S=[1,-1/(4*a)];T=[-b*c,0];tup([a,-1/a,b,c]);assert p.ellorder(A,S)==3 and p.ellmul(A,[0,h],3)==T
 a,u=F(329,89),F(191,89);chart=lambda t:(a*a-t*t)/(a*(1+t*t));tup([a,-1/a,chart(1),chart(u),chart(a/u)])
 for coeff,order,span in [([0,-2,0,4,0],2,{F(0)}),([0,0,0,4,0],4,{F(0),F(2)})]:
  E=p.ellinit(coeff);grp=p.elltors(E);assert int(grp[0])==order and list(p.ellrank(E)[:2])==[0,0];assert {F(str(pt[0])) for i in range(1,order) if len(pt:=p.ellmul(E,grp[2][0],i))==2}==span
 print('Antipodal quintuples, 3-torsion and rank-zero auxiliary curves verified.')
if __name__=='__main__':check()
