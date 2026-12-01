# Generate Lean theorems proving C=0 (all 21 radicands square) for every census row with C_inc=0.
import json, ast
from itertools import combinations
X=[f'x{chr(0x2080+i)}' for i in range(7)]
E=[(i,j) for i in range(7) for j in range(i+1,7)]
idx={e:k for k,e in enumerate(E)}
def ek(i,j): return idx[(min(i,j),max(i,j))]
V5=['a','b','c','d','e']; V4=['a','b','c','d']
R5L=[]
for pr in combinations(range(5),2):
    T=[k for k in range(5) if k not in pr]
    R5L.append((f'r5_tp_{V5[pr[0]]}{V5[pr[1]]}', list(combinations(T,2))+[pr]))
for om in range(5):
    B=[k for k in range(5) if k!=om]
    R5L.append((f'r5_bd_{V5[om]}', list(combinations(B,2))))
R4L=[('r4_pr_ab',[(0,1),(2,3)]),('r4_pr_ac',[(0,2),(1,3)]),('r4_pr_ad',[(0,3),(1,2)])]
for om in range(4):
    T=[k for k in range(4) if k!=om]
    R4L.append((f'r4_tr_{V4[om]}', list(combinations(T,2))))
qa=lambda k: f'q {X[E[k][0]]} {X[E[k][1]]}'
nn=lambda k: f'n{E[k][0]}{E[k][1]}'
def nonzero(ks):
    t=nn(ks[0])
    for k in ks[1:]: t=f'mul_ne_zero ({t}) {nn(k)}'
    return t
def gen(ids, marks):
    tag=ids.replace(',','_')
    hyps=[]; pre=[]; rows=[]; blocks=[]
    def addR5(vars_, hname):
        B=sorted(vars_)
        bn=f'b{"".join(map(str,B))}'
        if bn in [b for b,_ in blocks]: return
        blocks.append((bn,B))
        args=' '.join(X[i] for i in vars_); sargs=' '.join(X[i] for i in B)
        if list(vars_)==B: pre.append(f'  have h{bn} : R5 {sargs} = 0 := {hname}')
        else: pre.append(f'  have h{bn} : R5 {sargs} = 0 := by rw [← {hname}]; unfold R5; ring')
        for ln,edges in R5L:
            rows.append((f'{bn}_{ln[3:]}', frozenset(ek(B[u],B[v]) for u,v in edges), f'{ln} h{bn}'))
    def addR4(vars_, hname):
        B=sorted(vars_); bn=f'c{"".join(map(str,B))}'
        if bn in [b for b,_ in blocks]: return
        blocks.append((bn,B))
        sargs=' '.join(X[i] for i in B)
        if list(vars_)==B: pre.append(f'  have h{bn} : R4 {sargs} = 0 := {hname}')
        else: pre.append(f'  have h{bn} : R4 {sargs} = 0 := by rw [← {hname}]; unfold R4; ring')
        for ln,edges in R4L:
            rows.append((f'{bn}_{ln[3:]}', frozenset(ek(B[u],B[v]) for u,v in edges), f'{ln} h{bn}'))
    dists=[]
    for n,mk in enumerate(marks):
        if mk[0]=='P':
            _,sp,(e,f),((a,b),(c,d))=mk
            assert a<b and c<d and e<f
            P=f'hP{n}'
            xa,xb,xc,xd,xe,xf=(X[i] for i in (a,b,c,d,e,f))
            hyps.append(f'({P}m : ({xa} * {xb} * {xc} * {xd} - 1) ^ 2 = 4 * q {xa} {xb} * q {xc} {xd})')
            hyps.append(f'({P}M : {xa} * {xb} * {xc} * {xd} ≠ 1)')
            hyps.append(f'({P}e : R5 {xa} {xb} {xc} {xd} {xe} = 0) ({P}f : R5 {xa} {xb} {xc} {xd} {xf} = 0)')
            dists.append((e,f))
            rows.append((f's{a}{b}_{n}', frozenset([ek(a,b)]), f'piezas_single {P}m {P}M'))
            rows.append((f's{c}{d}_{n}', frozenset([ek(c,d)]), f"piezas_single' {P}m {P}M"))
            rows.append((f's{e}{f}_{n}', frozenset([ek(e,f)]), f'piezas_fifths {P}m {P}M {P}e {P}f d{e}{f}'))
            addR5([a,b,c,d,e], f'{P}e'); addR5([a,b,c,d,f], f'{P}f')
        elif mk[0]=='4':
            vs=list(mk[1]); H=f'hQ{n}'
            hyps.append(f'({H} : R4 {" ".join(X[i] for i in vs)} = 0)')
            addR4(vs,H)
        elif mk[0]=='5':
            vs=list(mk[1]); H=f'hF{n}'
            hyps.append(f'({H} : R5 {" ".join(X[i] for i in vs)} = 0)')
            addR5(vs,H)
        elif mk[0]=='D':
            _,s,(u,v,w)=mk
            B=[x for x in range(7) if x not in (s,u,v,w)]
            for p1,p2 in [(u,v),(u,w),(v,w)]:
                vs=sorted(B+[p1,p2]); H=f'hD{n}_{p1}{p2}'
                hyps.append(f'({H} : R5 {" ".join(X[i] for i in vs)} = 0)')
                addR5(vs,H)
        elif mk[0]=='R':
            hyps.append('(hK : 1 + x₀ ^ 2 = K ^ 2)')
            orbs=[(1,2),(3,4),(5,6)]
            hyps.append(' '.join(f'(hr{i+1} : q x₀ {X[a]} = r{i+1} ^ 2)' for i,(a,b) in enumerate(orbs)))
            hyps.append(' '.join(f'(hι{i+1} : {X[b]} * q x₀ {X[a]} = x₀ - {X[a]})' for i,(a,b) in enumerate(orbs)))
            for i,(a,b) in enumerate(orbs):
                rows.append((f'sp{a}', frozenset([ek(0,a)]), f'refl_spoke hr{i+1}'))
                rows.append((f'pr{a}{b}', frozenset([ek(0,a),ek(0,b)]), f'refl_pair hK hι{i+1}'))
            for (i,(a,b)),(j,(c,d)) in combinations(list(enumerate(orbs)),2):
                rows.append((f'cs{a}{c}', frozenset([ek(a,c),ek(b,d),ek(0,a),ek(0,c)]), f'refl_cross_same hK hι{i+1} hι{j+1}'))
                rows.append((f'co{a}{d}', frozenset([ek(a,d),ek(b,c),ek(0,a),ek(0,c)]), f'refl_cross_opp hι{i+1} hι{j+1}'))
        else: raise Exception(mk)
    # elimination
    basis={}
    for r,(nm,m,t) in enumerate(rows):
        mm=0
        for k in m: mm^=1<<k
        comb=1<<r
        while mm:
            top=mm.bit_length()-1
            if top in basis: bm,bc=basis[top]; mm^=bm; comb^=bc
            else: basis[top]=(mm,comb); break
    def express(h):
        mm=1<<h; comb=0
        while mm:
            top=mm.bit_length()-1
            if top not in basis: raise Exception(f'{ids}: edge {E[h]} not in span')
            bm,bc=basis[top]; mm^=bm; comb^=bc
        return [r for r in range(len(rows)) if comb>>r&1]
    used=set(); edge_code=[]
    for h in range(21):
        combo=express(h); cnt={}
        for r in combo:
            for k in rows[r][1]: cnt[k]=cnt.get(k,0)+1
        Zf=[]
        for k in sorted(cnt):
            m=(cnt[k]-1)//2 if k==h else cnt[k]//2
            Zf+=[k]*m
        i,j=E[h]; name=f'e{i}{j}'
        for r in combo: used.add(r)
        if len(combo)==1 and rows[combo[0]][1]==frozenset([h]):
            edge_code.append(f'  have {name} : IsSquare ({qa(h)}) := {rows[combo[0]][0]}'); continue
        pt=rows[combo[0]][0]
        for r in combo[1:]: pt=f'({pt}).mul {rows[r][0]}'
        if Zf:
            edge_code.append(f'''  have {name} : IsSquare ({qa(h)}) := by
    refine sq_cancel (Z := {' * '.join(qa(k) for k in Zf)}) ({nonzero(Zf)}) ?_
    convert {pt} using 1 <;> first | ring | rfl''')
        else:
            edge_code.append(f'''  have {name} : IsSquare ({qa(h)}) := by
    convert {pt} using 1 <;> first | ring | rfl''')
    row_code=[f'  have {nm} := {t}' for r,(nm,m,t) in enumerate(rows) if r in used]
    xs=', '.join(X)
    groups=[[ek(i,j) for j in range(i+1,7)] for i in range(6)]
    pat=lambda g: '⟨'+', '.join(nn(k) for k in g)+'⟩' if len(g)>1 else nn(g[0])
    guard_pat='⟨'+', '.join(pat(g) for g in groups)+'⟩'
    ex_pat='⟨'+', '.join(('⟨'+', '.join(f'sq_of_q e{E[k][0]}{E[k][1]}' for k in g)+'⟩') if len(g)>1 else f'sq_of_q e{E[g[0]][0]}{E[g[0]][1]}' for g in groups)+'⟩'
    dist_code=[f'  have d{e}{f} : {X[e]} ≠ {X[f]} := fun h => by rw [h] at hnd; simp at hnd' for e,f in sorted(set(dists))]
    hyp_text='\n    '.join(hyps)
    desc=', '.join(fmt(mk) for mk in marks)
    thm=f'''
/-- **`C = 0` for the reflected Piezas configuration {ids}**: {desc}. On the guarded chart all 21
radicands are squares. -/
theorem c0_reflected_{tag} {{{' '.join(X)} K r1 r2 r3 : ℚ}}
    {hyp_text}
    (hq : [{xs}].Pairwise fun x y => q x y ≠ 0)
    (hnd : [{xs}].Nodup) (h0 : ∀ x ∈ [{xs}], x ≠ 0) :
    IsRationalDiophantineTuple [{xs}].toFinset ∧ [{xs}].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain {guard_pat} := hq
''' + '\n'.join(dist_code + pre + row_code + edge_code) + f'''
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact {ex_pat}
'''
    return thm
def fmt(mk):
    if mk[0]=='R': return 'reflection in `x₀` with orbits `(1,2), (3,4), (5,6)`'
    if mk[0]=='P':
        _,sp,(e,f),((a,b),(c,d))=mk; return f'Piezas `P({sp};{e}{f};{a}{b}|{c}{d})`'
    if mk[0]=='4': return f'`R4({"".join(map(str,mk[1]))})`'
    if mk[0]=='5': return f'`R5({"".join(map(str,mk[1]))})`'
    if mk[0]=='D':
        _,s,(u,v,w)=mk; return f'DKMS star `D({s};{u}{v}{w})`'
base=open('lean/c0_work/base.lean').read()
body=base[base.index('/-- The radicand'):]
header='''import FormalConjectures.Wikipedia.DiophantineTuple
import Mathlib

/-!
# C = 0 for the two reflected Piezas configurations (regconf §6, CONTEXT fact 11)

Coordinates `x₀ = τ, x₁, …, x₆` with the reflection in `τ` pairing the orbits `(1,2), (3,4), (5,6)`:
`1 + τ² = K²`, spokes `1 + τ x₂ᵢ₋₁ = rᵢ²` and `x₂ᵢ (1 + τ x₂ᵢ₋₁) = τ - x₂ᵢ₋₁` (so `x₂ᵢ = ι_τ x₂ᵢ₋₁`).
Marks: the Piezas board `2456` with fifths `1, 3`, matching `24|56` (I) or `25|46` (II):
`(x₂x₄x₅x₆ - 1)² = 4 q q`, board product `≠ 1`, `R5(12456) = R5(23456) = 0`.

`c0_reflected_I`, `c0_reflected_II`: on the guarded chart (all 21 radicands nonzero, entries
distinct and nonzero) all 21 radicands are rational squares, so the seven entries form a rational
Diophantine septuple. `c0_reflected_I_chart`, `c0_reflected_II_chart` restate this in regconf's
parameters `t, r₁, r₂, r₃` (`τ = 2t/(1 - t²)`, `x₂ᵢ₋₁ = (rᵢ² - 1)/τ`, `x₂ᵢ = (τ - x₂ᵢ₋₁)/rᵢ²`).
These curves have no `ℚ₂`-points (`Disproof/Dyadic.lean`), so over `ℚ` the hypotheses are never
met; the theorems certify the `C = 0` claim itself.

Rows: spokes (`refl_spoke`, `refl_pair`), the two reflection cross rows per pair of orbits
(`refl_cross_same`, `refl_cross_opp`), the Piezas singletons and the 30 rows of the two `R5` blocks;
the `𝔽₂` combinations are generated by `ROOT/lean/c0_work/gen_reflected.py` (rank 21 for both
matchings, without the induced `R4` rows).
-/

namespace Septuple.C0R

open DiophantineTuple

'''
extra='''
theorem sq_of_q {x y : ℚ} (h : IsSquare (q x y)) : IsSquare (x * y + 1) := by
  unfold q at h
  rwa [add_comm] at h

/-- Spoke row `{0a}`: `1 + τ x_a = r²`. -/
theorem refl_spoke {τ x r : ℚ} (h : q τ x = r ^ 2) : IsSquare (q τ x) := ⟨r, by rw [h]; ring⟩

/-- Spoke pair `{0a, 0b}` of a reflected orbit: `q(τ,a) q(τ,ι a) = 1 + τ² = K²`. -/
theorem refl_pair {τ K xa xb : ℚ} (hK : 1 + τ ^ 2 = K ^ 2) (hb : xb * q τ xa = τ - xa) :
    IsSquare (q τ xa * q τ xb) :=
  ⟨K, by unfold q at hb ⊢; linear_combination τ * hb + hK⟩

/-- Cross row `{ac, bd, 0a, 0c}` for orbits `(a,b), (c,d)`: witness `K q(a,c)`. -/
theorem refl_cross_same {τ K xa xb xc xd : ℚ} (hK : 1 + τ ^ 2 = K ^ 2)
    (hb : xb * q τ xa = τ - xa) (hd : xd * q τ xc = τ - xc) :
    IsSquare (q xa xc * q xb xd * q τ xa * q τ xc) :=
  ⟨K * q xa xc, by
    unfold q at hb hd ⊢
    linear_combination ((1 + xa * xc) * (xd * (1 + τ * xc))) * hb +
      ((1 + xa * xc) * (τ - xa)) * hd + (1 + xa * xc) ^ 2 * hK⟩

/-- Cross row `{ad, bc, 0a, 0c}` for orbits `(a,b), (c,d)`: witness `1 + τ(x_a + x_c) - x_a x_c`. -/
theorem refl_cross_opp {τ xa xb xc xd : ℚ} (hb : xb * q τ xa = τ - xa)
    (hd : xd * q τ xc = τ - xc) :
    IsSquare (q xa xd * q xb xc * q τ xa * q τ xc) :=
  ⟨1 + τ * (xa + xc) - xa * xc, by
    unfold q at hb hd ⊢
    linear_combination ((1 + τ * (xa + xc) - xa * xc) * xa +
      xa * xc * (xb * (1 + τ * xa) - (τ - xa))) * hd + ((1 + τ * (xa + xc) - xa * xc) * xc) * hb⟩
'''
def chart(tag, match):
    (a,b),(c,d)=match
    Xs=['τ','X₁','X₂','X₃','X₄','X₅','X₆']
    L='['+', '.join(Xs)+']'
    pm=f'(X₂ * X₄ * X₅ * X₆ - 1) ^ 2 = 4 * q {Xs[a]} {Xs[b]} * q {Xs[c]} {Xs[d]}'
    prod_main=f'{Xs[a]} * {Xs[b]} * {Xs[c]} * {Xs[d]}'
    return f'''
/-- regconf's chart for configuration {tag}: parameters `t, r₁, r₂, r₃`. -/
theorem c0_reflected_{tag}_chart {{t r₁ r₂ r₃ : ℚ}} (ht : t ≠ 0) (ht1 : 1 - t ^ 2 ≠ 0)
    (h₁ : r₁ ≠ 0) (h₂ : r₂ ≠ 0) (h₃ : r₃ ≠ 0) :
    let τ := 2 * t / (1 - t ^ 2)
    let X₁ := (r₁ ^ 2 - 1) / τ
    let X₂ := (τ - X₁) / r₁ ^ 2
    let X₃ := (r₂ ^ 2 - 1) / τ
    let X₄ := (τ - X₃) / r₂ ^ 2
    let X₅ := (r₃ ^ 2 - 1) / τ
    let X₆ := (τ - X₅) / r₃ ^ 2
    {L}.Nodup → (∀ x ∈ {L}, x ≠ 0) → {L}.Pairwise (fun x y => q x y ≠ 0) →
    X₂ * X₄ * X₅ * X₆ ≠ 1 → R5 X₁ X₂ X₄ X₅ X₆ = 0 → R5 X₂ X₃ X₄ X₅ X₆ = 0 →
    {pm} →
    IsRationalDiophantineTuple {L}.toFinset ∧ {L}.toFinset.card = 7 := by
  intro τ X₁ X₂ X₃ X₄ X₅ X₆ hnd h0 hq hM he hf hm
  have hτ : τ ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero ht) ht1
  have hX₁ : q τ X₁ = r₁ ^ 2 := by simp only [q, X₁]; field_simp; ring
  have hX₃ : q τ X₃ = r₂ ^ 2 := by simp only [q, X₃]; field_simp; ring
  have hX₅ : q τ X₅ = r₃ ^ 2 := by simp only [q, X₅]; field_simp; ring
  refine c0_reflected_{tag} (K := (1 + t ^ 2) / (1 - t ^ 2)) (r1 := r₁) (r2 := r₂) (r3 := r₃)
    (by simp only [τ]; field_simp; ring) hX₁ hX₃ hX₅
    (by rw [hX₁]; simp only [X₂]; field_simp) (by rw [hX₃]; simp only [X₄]; field_simp)
    (by rw [hX₅]; simp only [X₆]; field_simp)
    (by rw [show ({prod_main} - 1) ^ 2 = (X₂ * X₄ * X₅ * X₆ - 1) ^ 2 by ring]; exact hm)
    (by rwa [show {prod_main} = X₂ * X₄ * X₅ * X₆ by ring])
    (by rw [← he]; unfold R5; ring) (by rw [← hf]; unfold R5; ring) hq hnd h0
'''
thms=[gen('I',[('R',),('P',0,(1,3),((2,4),(5,6)))]), gen('II',[('R',),('P',0,(1,3),((2,5),(4,6)))])]
out=header+body+extra+''.join(thms)+chart('I',((2,4),(5,6)))+chart('II',((2,5),(4,6)))+'\nend Septuple.C0R\n'
open('lean/Septuple/C0Reflected.lean','w').write(out)
print('ok', len(out))
