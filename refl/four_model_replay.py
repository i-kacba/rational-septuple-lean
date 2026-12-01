"""Audit saturation and replay every projected factor at two independent rational specializations."""
from four_piezas_plane import *
from four_height import load_rows
from flint import fmpq_mpoly
def monic(f):return f/f.leading_coefficient()
def radical(f):
    if not f:raise ValueError('zero eliminant')
    return monic(f//f.gcd(f.derivative('k')))
def main():
    rr,X,D=make_chart();rows=load_rows()
    for ky,info in rows.items():
        key=tuple(map(int,ky.split(',')));choice,n,d,fs=make(key,X,D)
        assert list(choice)==info['choice'] and len(fs)==2 and all(fs)
        assert not {str(monic(z)) for z in fs[0]}&{str(monic(z)) for z in fs[1]}
        stored=[fmpq_mpoly(s,rr) for s in {s for _,s in info['factors']}]
        checked=0
        for a in (7,11,13,17,19):
            sp0=lambda g:g.subs({'r':a})
            if any(not sp0(g) or sp0(g).degrees()[0]!=g.degrees()[0] for side in fs for g in side) or any(not sp0(g) for g in stored):continue
            expected=radical(prod(map(sp0,stored),start=rr.constant(1)))
            found=radical(prod((sp0(f).resultant(sp0(g),'h') for f in fs[0] for g in fs[1]),start=rr.constant(1)))
            assert expected==found,(ky,a)
            checked+=1
            if checked==2:break
        assert checked==2
    print('All',len(rows),'charts have coprime h-polynomial pairs and the complete projected factor set at two good rational fibres.')
if __name__=='__main__':main()
