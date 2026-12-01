"""Build the 21 constructive square witnesses using the central certificate emitter."""
from exceptional_marks import ALL_MARKS,GROUPS,Path,json
root=Path(__file__).resolve().parent.parent
src=(root/'lean/c0_work/gen_census.py').read_text().split('rowsj=json.load')[0]
mark='        elif mk[0]==\'4\':'
extra='''        elif mk[0]=='F':
            tau=mk[1]; orbs=mk[2]; T=X[tau]
            hyps.append(f'(h : ℚ) (hh : h^2=1+{T}^2)')
            for a,b in orbs:
                hyps.append(f'(h{a}{b} : {X[a]}+{X[b]}={T}*(1-{X[a]}*{X[b]}))')
                rows.append((f'm{a}{b}',frozenset([ek(tau,a),ek(tau,b)]),f'show IsSquare (q {T} {X[a]} * q {T} {X[b]}) from ExceptionalIdentities.refl_spoke {T} {X[a]} {X[b]} h h{a}{b} hh'))
            for (a,b),(c,d) in combinations(orbs,2):
                args=f'{T} {X[a]} {X[b]} {X[c]} {X[d]}'
                spokes=[ek(tau,a),ek(tau,c)]
                rows.append((f'm{a}{c}',frozenset([ek(a,c),ek(b,d),*spokes]),f'show IsSquare (q {X[a]} {X[c]} * q {X[b]} {X[d]} * q {T} {X[a]} * q {T} {X[c]}) from ExceptionalIdentities.refl_parallel {args} h h{a}{b} h{c}{d} hh'))
                rows.append((f'm{a}{d}',frozenset([ek(a,d),ek(b,c),*spokes]),f'show IsSquare (q {X[a]} {X[d]} * q {X[b]} {X[c]} * q {T} {X[a]} * q {T} {X[c]}) from ExceptionalIdentities.refl_cross {args} h{a}{b} h{c}{d}'))
'''
src=src.replace(mark,extra+mark).replace("def fmt(mk):", "def fmt(mk):\n    if mk[0]=='F': return 'full strong-anchor reflection'")
ctx={};exec(src,ctx);gen=ctx['gen']
base='''import Septuple.C0Census
import ExceptionalIdentities

/-! Generated constructive certificates for new four-mark configurations. -/
namespace ExceptionalRows
open Septuple.C0 DiophantineTuple
'''
rows=json.loads(Path('exceptional_mirror_local.json').read_text()); reflected=[r['key'] for r in rows if r['Cinc']==0]; weak=[r['ids'] for r in json.loads(Path('exceptional_seed_rows.json').read_text()) if r['C']==0]
strong=json.loads(Path('exceptional_strong_seeds.json').read_text())
strong_zero=[r['key'] for r in strong if r['C']==0]
wide=[k for k,c in json.loads(Path('exceptional_four_rank.json').read_text()) if c==0 and k not in weak+strong_zero]
extra=sorted({tuple(x) for x in strong_zero if x not in weak})
jobs=[('ExceptionalMirrorA',reflected[:22],True),('ExceptionalMirrorB',reflected[22:],True),('ExceptionalFour',weak,False),('ExceptionalStrong',extra,False)]
jobs.extend((f'ExceptionalBatch{i//20:02d}',wide[i:i+20],False) for i in range(0,len(wide),20))
multi=[k for k,c,_ in json.loads(Path('exceptional_multi_rows.json').read_text()) if c==0 and tuple(k) not in extra]
jobs.extend((f'ExceptionalMulti{i//14:02d}',multi[i:i+14],False) for i in range(0,len(multi),14))
import sys
for filename,keys,is_mirror in jobs:
    if len(sys.argv)>1 and not filename.startswith(sys.argv[1]):continue
    with Path(filename+'.lean').open('w') as fd:
        fd.write(base)
        for key in keys:
            marks=([GROUPS['F'][0]] if is_mirror else [])+[ALL_MARKS[i] for i in key]
            fd.write(gen(','.join(map(str,key)),marks))
        fd.write('\nend ExceptionalRows\n')
