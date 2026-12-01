from itertools import combinations
from cypari2 import Pari

P=Pari()
x=P('x')
checks=[x,1+P('421875/2425888')*x,x+P('20489050048/221484375'),P('75/328')*x+P('645847/39375'),(573266531250*x+37884253538752)/10852734375]

def check_cubic(i, poly):
    d=poly.pollead(x)
    E=P.ellminimalmodel(P.ellinit([0,poly.polcoef(2,x),0,poly.polcoef(1,x)*d,poly.polcoef(0,x)*d*d]))
    print('quotient',i,'model',[str(e) for e in E[:5]],flush=True)
    print('rank',P.ellrank(E),'tors',P.elltors(E)[1],flush=True)

if __name__=='__main__':
    for i,j,k in combinations(range(5),3):
        check_cubic((i,j,k),checks[i]*checks[j]*checks[k])
