"""Verify characteristic-zero inclusion of the four low-degree unanchored factors."""
import json
from pathlib import Path
import flint
from mirror_planes import ROOT, Pari

def pullback(f,chart):
    n,d,m,e=chart
    s,Y=n.context().gens()
    a,b,_=f.degrees()
    first=[n**i*d**(a-i) for i in range(a+1)]
    second=[m**j*e**(b-j) for j in range(b+1)]
    return sum(int(c)*first[i]*second[j]*Y**k for (i,j,k),c in f.terms())

def main():
    target=flint.fmpz_mpoly_ctx.get(('s','Y'));s,Y=target.gens(); one=target.constant(1)
    charts={'zero edge':(2*s-s*s,one,s,one),
            'real':(-2*s*s*(s+1)**2,one,s*s,one),
            'rank zero':(s*s*(1+2*s-2*s*s),one,s*s,one),
            'Fermat':(2*s*s*(s+1)**2,(1+s*s)**3,s*s*(s+1)**2,(1+s*s)**2)}
    for key in ['581_601_613','581_602_613','581_601_614','581_602_615','581_601_615','581_602_614']:
        data=json.loads((ROOT/'regconf'/f'mirror_{key}.json').read_text())
        ctx=flint.fmpz_mpoly_ctx.get((*data['projection'],data['middle_variable']))
        ff=[flint.fmpz_mpoly(a,ctx) for a in data['resultant_of']]
        for name,chart in charts.items():
            if name!='zero edge' and key not in ('581_601_615','581_602_614'):continue
            a,b=[pullback(f,chart) for f in ff];g=a.gcd(b);assert g.degrees()[1]>0
            print(key,name,'common middle degree',g.degrees()[1],flush=True)
    p=Pari();E=p.ellinit([0,1,0,1,0]);print('elliptic',E.ellrank(),E.elltors())

if __name__=='__main__':main()
