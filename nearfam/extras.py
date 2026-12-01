from fractions import Fraction as F
from pathlib import Path
import sys

from cypari2 import Pari

DIR=Path(__file__).resolve().parent
sys.path.insert(0,str(DIR.parent))
from scout_formulas import check, regular_fourths


def konavle(t, d):
    a,b=F(t),F(1)
    assert d*d==48*a*a+48*b*b+129*a**4
    p=4*b*b-a*a
    q=2*b*b+a*a
    s=4*b*b+5*a*a
    m=b*b-a*a
    l=4*b*b-25*a*a
    e=b**4+a*a*b*b+a**4
    k=4*b**4+19*a*a*b*b+13*a**4
    h=32*b**6-72*a*a*b**4-36*a**4*b*b-59*a**6
    n=4*b**6-21*a*a*b**4-75*a**4*b*b-52*a**6
    g=8*b**8+42*a*a*b**6+9*a**4*b**4-107*a**6*b*b-87*a**8
    return [b*m*k/(3*a**3*p*q),p*p/(12*a*b*q),(h+a*a*s*b*d)/(8*a*b*p*q),(h-a*a*s*b*d)/(8*a*b*p*q),l*q/(12*a*b*p),24*a**3*b*q*(3*g+s*e*b*d)/(p*n*n),24*a**3*b*q*(3*g-s*e*b*d)/(p*n*n)]


def cf(k,e):
    k,e=F(k),F(e)
    D=(k*k-1)*(k*k-25)
    assert e*e==k**4-17*k*k+25
    return [
        (-9*k*(k**4-14*k*k+25)-(k*k+5)**2*e)/(6*k*D),
        (9*k*(k**4-14*k*k+25)-(k*k+5)**2*e)/(6*k*D),
        -8*(k**4-8*k*k+25)*e/(3*k*D),
        3*k*k*(k*k-4-k*e)/(2*D),
        -3*k*k*(k*k-4+k*e)/(2*D),
        3*(k*(25-4*k*k)-25*e)/(2*k*D),
        3*(k*(4*k*k-25)-25*e)/(2*k*D),
    ]


def crossed(h,v,w,k):
    t=h*h; H=1+t
    N=(v+1)/(v+t)
    D=H-2*t*N
    assert k*k==(2-H*N)/(D*N)
    a=-(h+1)**2/(D*k)
    b=(k*k-1)/(2*k)
    c=-1/a
    uv=k*N*w
    s,e=1+b*c,1+a*b
    x,y=(k*uv+1)/(k+uv),(1-k*uv)/(k-uv)
    return [a,b,c,(s*x*x-1)/b,(e/(x*x)-1)/b,(s*y*y-1)/b,(e/(y*y)-1)/b]


def p148(w,K):
    t=(4*w+3)/(2*(1-w*w))
    q=1+w*t
    H=2*q*q
    assert H==2*t*t-3*t+2
    L=H/(t*K)
    a,b,c=t/K,-K/H,(L-K)/2
    e,f=L*(2-1/t),K*(t-2)
    d0,d1=regular_fourths(a,b,c)
    return [a,b,c,e,f,d0,d1]


def main():
    out=[]
    def add(name,vals,fail):
        assert len(set(vals))==len(vals)==7 and all(vals), name
        assert len(check(vals))==fail, (name,check(vals))
        out.append((name,vals))
    add('rStation Paper 130 displayed Konavle point',konavle(F(1,8),F(447,64)),1)
    P=Pari()
    E=P.ellinit([0,-24,0,-1404,0])
    print('Konavle',P.ellrank(E),P.elltors(E),flush=True)
    for pt in [(-18,108),(-3,63),(-2,52)]:
        for n in (1,2,3):
            X,Y=map(lambda u:F(str(u)),P.ellmul(E,P(list(pt)),n))
            if (div:=5*Y-51*X-936)==0:
                continue
            t=(5*Y+24*X+936)/div
            d=(2*(t-1)**2*X-153*t*t-72)/15
            try:
                vals=konavle(t,d)
            except ZeroDivisionError:
                continue
            if len(set(vals))==7 and all(vals):
                add(f'Konavle {n}*{pt}',vals,1)
    add('rStation Paper 141 complementary control', cf(F(77,8),F(-5367,64)),2)
    add('rStation Paper 147 crossed antipodal control',crossed(F(51,131),F(-444771,188771),F(-7803,7081),F(59,40)),2)
    add('rStation Paper 148 rational section control',p148(F(-2,5),F(160680558,50206985)),2)
    add('rStation Paper 75 (15) antipodal 19-edge control', [F(x) for x in ('4820/6713 -6713/4820 -12404587884/9588301885 3431235/6471332 283285860/1002165649 -9747036/8089165 2328212079435/3266326060804').split()],2)
    (DIR/'extras.tsv').write_text(''.join(name+'\t'+' '.join(map(str,vals))+'\n' for name,vals in out))


if __name__=='__main__':
    main()
