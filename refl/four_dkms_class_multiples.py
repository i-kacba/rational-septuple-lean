"""Evaluate the three surviving binary-form square classes on the saturated Mordell-Weil box."""
import json
from fractions import Fraction
from math import isqrt, prod
from four_dkms_quartic_descent import ROW, IDENT, forms, conditions, ROOT
from four_low_lifts import P, X, functions, values, field
from four_expensive_mixed import decode

def square(value):
    return value >= 0 and isqrt(value) ** 2 == value

def main():
    path = ROOT / ROW
    classes = json.loads((path / 'quartic_descent.json').read_text())['open_classes']
    E = P.ellinit([0,1,0,-9,7])
    Y = field(E[:5]); u=(16*X-66)/10
    r=(64*Y/10+P(62)/5*u+62)/(u**2-25)
    w=u*r**2-5-P(62)/5*r
    x=(w/r-5*(r+1/r)-14)/8
    t=8*x+14
    U=-(t-6)**3/(32*(t-14)*(5*t-62)*r)
    model=json.loads((path/'dkms_model.json').read_text())['forms'][IDENT]
    assert not P(model.replace('U','a').replace('r','b')).subst('a',U).subst('b',r)
    fs=[functions(z) for z in (x,r,U)]
    character=x/(x+1)
    chars=[values(E,pt,[functions(character)])[0] for pt in ([0],[3,4],[1,0])]
    assert chars==[Fraction(-1,4),Fraction(-1,2),1]
    # x=0,-1 are simple branch values of E -> P1, so div(x/(x+1)) is even.
    # Normalizing evaluation by its value at O gives a two-descent character.
    entries=[]
    for n in range(-60,61):
        for j,torsion in enumerate(([0],[1,0])):
            pt=E.elladd(E.ellmul([3,4],n),torsion)
            xx,rr,uu=values(E,pt,fs)
            rec=dict(n=n,t=j)
            if abs(n)<=3:rec['x']=str(xx)
            if xx is None or rr is None or uu is None or rr in (0,-1,1) or uu in (0,1):
                rec['status']='chart exception'
            else:
                vals=forms(xx.numerator,xx.denominator)
                if not all(vals) or (rr*rr*uu-1)*(uu-1)*(rr*rr*uu-(1+rr)**2)==0:
                    rec['status']='boundary'
                else:
                    tests=[square(prod(vals[i] for i in eq)) for eq in conditions]
                    assert tests[0]
                    rec['square_tests']=tests
                    rec['class_tests']=[[square(a*d) for a,d in zip(vals,ds)] for ds in classes]
                    rec['base_character']=(-1 if not j else 1)*(2 if n%2 else 1)
                    assert square(rec['base_character']*vals[0]*vals[1])
                    rec['status']='failed square condition'
                    if all(tests):
                        rec['status']='decoded';rec['trace']=decode(ROW,rr,uu)
            entries.append(rec)
    (path/'class_multiples.json').write_text(json.dumps(dict(classes=classes,character_at_O_P_T=list(map(str,chars)),points=entries),indent=1))
    active=[v for v in entries if 'square_tests' in v]
    print(len(active), 'off the boundary;', [sum(all(v['class_tests'][i]) for v in active) for i in range(3)],'class members')
    for parity in range(2):
        for j in range(2):print(parity,j,{v['base_character'] for v in active if v['n']%2==parity and v['t']==j})

if __name__=='__main__':main()
