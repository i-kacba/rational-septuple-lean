"""Recover the archived regconf projection pairs and check every decoded seven-tuple."""
import json,subprocess,sys
from fractions import Fraction
from itertools import combinations
from math import isqrt,prod
from pathlib import Path
from flint import fmpq_mpoly_ctx,fmpq_mpoly
from four_height import root,tag
from four_decode import equations,regular,pieces
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'regconf'))
import four_mark_batch as reg

DEST=Path("four_pool_regconf_lifts.json")
def checked_board(xs,row):
    xs=tuple(map(Fraction,xs))
    if not all((regular([xs[t] for t in items]) if kind=="R" else pieces(xs,items))==0 for kind,items in equations(row)):return
    if not all(root(1+x*y) is not None for x,y in combinations(xs,2)):return
    return dict(values=list(map(str,xs)),ordinary=bool(all(xs) and len(set(xs))==7 and all(1+x*y for x,y in combinations(xs,2)) and all(kind!="P" or prod(xs[t] for t in sum(items,()))!=1 for kind,items in equations(row))))
def stored_pairs(poly,axis,candidates):
    for x in candidates:
        fibre=reg.specialize_plane(poly,axis,x)
        if fibre:
            for y in reg.rational_roots(fibre):yield (x,y) if axis==0 else (y,x)
def recover(m,i,poly,axis,stage,p):
    chart=m['chart'];method=stage.get('method');H=stage['height'];key=tuple(m['key'])
    if method=="exact exceptional-factor elimination" or stage.get("guard_norm_fibre"):
        if stage.get("guard_norm_fibre"):assert chart=="dkms" and reg.chart_z_equals_one(poly)
        pairs=reg.linear_piezas_fibres(m,poly,axis) if chart.startswith('piezas') else reg.rational_boundary_sieve(key,m.get("core","vieta"))
        assert pairs is not None
        return sorted(set(pairs)),True
    if not stage['points']:return [],False
    if method=="discriminant hyperelliptic sieve":
        return list(stored_pairs(poly,axis,reg.quadratic_parameters(poly,axis,H))),False
    assert not method,method
    square=chart=="dkms" or chart=="dkms-ratio" and axis==0
    limit=isqrt(H) if square else H
    path=p.with_name(str(i)+'.mask')
    for h in sorted({min(limit,n) for n in (32,256,2000,20000,limit)}):
        raw=subprocess.check_output(['./four_vector_sieve',str(h),str(h),str(path)],text=True)
        rs={Fraction(*map(int,l.split())) for l in raw.splitlines()}
        if square:rs={v*v for v in rs if v>=0}
        pairs=list(stored_pairs(poly,axis,rs))
        assert len(pairs)<=stage['points'],(p,i,h,len(pairs),stage['points'])
        if len(pairs)==stage['points']:return pairs,False
    raise AssertionError((p,i,len(pairs),stage['points']))
def replay_stage(m,i,poly,stage,p):
    reg.board_witnesses=checked_board
    chart=m['chart'];row=p.parent.name
    axis=m['variables'].index(stage['projection']);H=stage['height']
    pairs,global_search=recover(m,i,poly,axis,stage,p)
    inside=lambda v:max(abs(v.numerator),v.denominator)<=H
    assert sum(inside(q[axis]) for q in pairs)==stage['points'],(row,i,'plane-pair count')
    out=[];unresolved=[]
    for a,b in pairs:
        if chart.startswith('piezas') and (a in (0,1) or b in (0,1,-1,Fraction(1,2))):continue
        if chart.startswith('piezas') and (not root(1+(b*b-1)*a) or not root(1+(2*b-1)/((b-1)**2*a))):continue
        if chart=='dkms' and (a in (0,1,b) or b in (0,1) or not root(a) or not root(b)):continue
        if chart=='piezas': ok,hits=reg.decode_piezas(tuple(m['key']),a,b)
        elif chart=='piezas-scale':ok,hits=reg.decode_piezas_scale(m,a,b)
        elif chart=='dkms':ok,hits=reg.decode_dkms(m,a,b)
        else:ok,hits=reg.decode_dkms_ratio(m,a,b)
        if not ok:unresolved.append([str(a),str(b)])
        out.extend(dict(pair=[str(a),str(b)],**v) for v in hits)
    assert not (set(tuple(t) for t in unresolved if inside(Fraction(t[axis])))-{tuple(t) for t in stage['unresolved'] if isinstance(t,list)})
    assert {tuple(t['values']) for t in out if t['ordinary'] and inside(Fraction(t['pair'][axis]))}=={tuple(t['values']) for t in stage['septuples'] if t.get('ordinary',True)}
    return dict(stamp=tag(m['factors'][i]+' '+json.dumps(stage,sort_keys=True)),chart=chart,projection=stage['projection'],height=H,archived_pairs=stage['points'],all_height=global_search and not unresolved and not any(t['ordinary'] for t in out),pairs=[list(map(str,q)) for q in pairs],tuples=out)

def main():
    save=json.loads(DEST.read_text()) if DEST.exists() else {}
    for p in sorted(Path('../regconf/four_mark_batch').glob('*/model.json')):
        m=json.loads(p.read_text());row=p.parent.name;chart=m['chart'];ctx=fmpq_mpoly_ctx.get(tuple(m['variables']))
        res=p.with_name('result.json');allres=json.loads(res.read_text()) if res.exists() else None
        if not m['factors']:continue
        rowrec=save.setdefault(row,{})
        for i,s in enumerate(m['factors']):
            f=p.with_name(str(i)+'.json')
            stage=allres[i] if allres is not None else json.loads(f.read_text()) if f.exists() else {}
            if 'projection' not in stage:continue
            stamp=tag(s+' '+json.dumps(stage,sort_keys=True));idx=str(i)
            if rowrec.get(idx,{}).get('stamp')==stamp:continue
            rec=replay_stage(m,i,fmpq_mpoly(s,ctx),stage,p)
            rowrec[idx]=rec
            tmp=DEST.with_suffix('.tmp');tmp.write_text(json.dumps(save));tmp.replace(DEST)
            print(row,i,len(rec['pairs']),sum(t['ordinary'] for t in rec['tuples']),len(rec['tuples']),flush=True)
if __name__=="__main__":main()
