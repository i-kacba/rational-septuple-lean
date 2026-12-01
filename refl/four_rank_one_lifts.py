"""Exact MW enumeration on the two rank-one expensive-cohort factors."""
import csv
import json
import sys
from collections import Counter
from fractions import Fraction
from four_low_lifts import P, X, field, functions, values, decode
from four_low_queue import ROOT
from four_height import R, fmpq_mpoly, root
from four_piezas_plane import make_chart, make

ROWS = [
    ('0,596,599,610', '95731a08b44d8a55', [0,0,0,-1,1], [1,1], []),
    ('0,596,597,598', '65076fbb55784a52', [0,-1,0,-4,-2], [3,2], [-1,0]),
]

def maps(row, factor, E):
    y = field(E[:5])
    if row == ROWS[0][0]:
        r = (1-X)/2
        w = y
        multiplier = r**2*(r+1)*(4*r-3)
        quartic = -8*r**3+12*r**2-4*r+1
    else:
        s = (y-2)/((X+1)**2+1)
        r = 1+s
        w = 2*(X+1)*s**2-1
        multiplier = r**2
        quartic = -4*r**4+8*r**2-3
    assert w*w == quartic
    coeff = [sum(int(c)*r**j for (i,j),c in factor.to_dict().items() if i==n) for n in range(3)]
    c,b,a = coeff
    assert b*b-4*a*c == multiplier**2*quartic
    k = (-b+multiplier*w)/(2*a)
    assert a*k*k+b*k+c == 0
    return [functions(v) for v in (r,k)]

def main():
    sys.set_int_max_str_digits(0)
    out = {}
    records = []
    for row, ident, coeff, gen, tor in ROWS:
        E=P.ellinit(coeff)
        assert E.ellisoncurve(gen) and list(map(int,E.ellrank()[:2]))==[1,1]
        assert int(E.elltors()[0]) == (2 if tor else 1)
        if tor:assert list(E.ellmul(tor,2)) == [0]
        m=json.loads((ROOT/row/'model.json').read_text())
        fs=maps(row,fmpq_mpoly(m['forms'][ident],R),E)
        stats=Counter()
        chart=None
        traces=[]
        for n in sorted(range(-60,61),key=lambda j:(abs(j),j<0)):
            for idx,torsion in enumerate(([0],tor) if tor else ([0],)):
                point=E.elladd(E.ellmul(gen,n),torsion)
                r,k=values(E,point,fs)
                rec=dict(row=row,factor=ident,n=n,t=idx)
                for name,val in [('r',r),('k',k)]:
                    height=max(abs(val.numerator),val.denominator) if val is not None else 0
                    rec[name+'_height_digits']=len(str(height)) if val is not None else ''
                    rec[name]=str(val) if val is not None else 'infinity'
                if r is None or k is None:status='chart pole'
                elif r in (0,-1,1,Fraction(1,2)) or k in (0,1):status='chart guard'
                else:
                    p,q=r*r-1,(2*r-1)/(r-1)**2
                    if p*k==q:status='matching collision'
                    else:
                        A,B=1+p*k,1+q/k
                        rec['A_square']=root(A) is not None
                        rec['B_square']=root(B) is not None
                        if not A or not B:status='zero radicand'
                        elif not rec['A_square'] or not rec['B_square']:status='edge nonsquare'
                        else:
                            if chart is None:
                                _,xs,D=make_chart()
                                chart=(*make(tuple(map(int,row.split(','))),xs,D),xs,D)
                            tr=decode(tuple(map(int,row.split(','))),r,k,chart)
                            traces.append(dict(n=n,t=idx,r=str(r),k=str(k),trace=tr))
                            status='decoded' if tr else 'no rational h or spare'
                rec['result']=status
                stats[status]+=1
                records.append(rec)
        out[row]=dict(factor=ident,model=coeff,generator=gen,torsion_generator=tor,rank_bounds=[1,1],stats=stats,traces=traces)
        print(row,stats,flush=True)
    (ROOT/'rank_one_lifts.json').write_text(json.dumps(out,indent=2))
    with (ROOT/'rank_one_multiples.tsv').open('w',newline='') as f:
        writer=csv.DictWriter(f,fieldnames=['row','factor','n','t','r','k','r_height_digits','k_height_digits','A_square','B_square','result'],delimiter='\t')
        writer.writeheader()
        writer.writerows(records)

if __name__=='__main__':main()
