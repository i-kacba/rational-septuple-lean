# Generate lean/Septuple/FourEmpty.lean: emptiness of the ten four-mark rows of refl/four_empty.json.
import json, re, glob, os
ROOT=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..')
REFL=os.path.join(ROOT,'refl')
X=[f'x{chr(0x2080+i)}' for i in range(7)]
d=json.load(open(os.path.join(REFL,'four_empty.json')))
src={f:open(f,encoding='utf-8').read() for f in glob.glob(os.path.join(REFL,'Exceptional*.lean'))}
def var(tok): return X.index(tok)
out=[]
for key,wit in d.items():
    (B,(f1,f2)),=wit
    name='c0_row_'+key.replace(',','_')
    fs=[f for f,s in src.items() if re.search(r'^theorem '+name+r' ',s,re.M)]
    assert len(fs)==1,(key,fs)
    s=src[fs[0]]
    i=s.index('theorem '+name+' ')
    doc=re.search(r'\*\*`C = 0` for census row `'+re.escape(key)+r'`\*\*: (.*?)\. On the guarded',s[:i][-600:]).group(1)
    head=s[i:s.index(':\n    IsRationalDiophantineTuple',i)]
    hyps=head[head.index('\n')+1:]
    # equations available
    R5s={}; R4s={}; boards=[]
    for m in re.finditer(r'\((h\w+) : R5 ((?:x\S+ ?){5}) = 0\)',hyps):
        R5s[frozenset(var(t) for t in m.group(2).split())]=(m.group(1),m.group(2).split())
    for m in re.finditer(r'\((h\w+) : R4 ((?:x\S+ ?){4}) = 0\)',hyps):
        R4s[frozenset(var(t) for t in m.group(2).split())]=(m.group(1),m.group(2).split())
    for m in re.finditer(r'\((hP\d+)m : \((x\S+) \* (x\S+) \* (x\S+) \* (x\S+) - 1\) \^ 2 = 4 \* q (x\S+) (x\S+) \* q (x\S+) (x\S+)\)',hyps):
        P=m.group(1); a,b,c,dd=(var(t) for t in m.group(2,3,4,5))
        e5=re.search(r'\('+P+r'e : R5 (?:x\S+ ){4}(x\S+) = 0\)',hyps).group(1)
        f5=re.search(r'\('+P+r'f : R5 (?:x\S+ ){4}(x\S+) = 0\)',hyps).group(1)
        boards.append((P,(a,b),(c,dd),(var(e5),var(f5))))
    Bs=frozenset(B)
    Bl=list(B)
    proof=[]
    # regular block
    if Bs in R4s:
        h,_=R4s[Bs]; order=Bl
        proof.append(f'  have hB : FourLocalGeometry.quad {" ".join(X[i] for i in order)} = 0 := by\n    have h := {h}\n    unfold R4 at h; unfold FourLocalGeometry.quad; linear_combination h')
        src_B=f'`R4` mark `{h}`'
    else:
        hit=None
        for P,(a,b),(c,dd),(e,f) in boards:
            for (p,q2),(r,s2) in (((a,b),(c,dd)),((c,dd),(a,b))):
                if Bs==frozenset([p,q2,e,f]): hit=(P,(p,q2),(r,s2),(e,f))
        assert hit,(key,B)
        P,(p,q2),(r,s2),(e,f)=hit
        order=[p,q2,e,f]
        A=lambda *ix: ' '.join(X[i] for i in ix)
        proof.append(f'''  have hB : FourLocalGeometry.quad {A(p,q2,e,f)} = 0 := by
    refine FourLocalGeometry.induced_four {A(p,q2,r,s2)} {X[e]} {X[f]} ?_ ?_ (fun h => by rw [h] at hnd; simp at hnd) ?_ ?_
    · have h := {P}e
      unfold R5 at h
      unfold FourLocalGeometry.fifth FourLocalGeometry.lead FourLocalGeometry.mid FourLocalGeometry.quad
      linear_combination h
    · have h := {P}f
      unfold R5 at h
      unfold FourLocalGeometry.fifth FourLocalGeometry.lead FourLocalGeometry.mid FourLocalGeometry.quad
      linear_combination h
    · intro h
      apply {P}M
      linear_combination -h
    · have h := {P}m
      unfold q at h
      unfold FourLocalGeometry.lead
      linear_combination h''')
        src_B=f'`R4` induced by the Piezas board ({"".join(map(str,[p,q2]))}|{"".join(map(str,[r,s2]))}, fifths {e},{f})'
    Bo=' '.join(X[i] for i in order)
    for tag,fx in (('hu',f1),('hv',f2)):
        S=Bs|{fx}; assert S in R5s,(key,S)
        h,_=R5s[S]
        proof.append(f'''  have {tag} : FourLocalGeometry.fifth {Bo} {X[fx]} = 0 := by
    have h := {h}
    unfold R5 at h
    unfold FourLocalGeometry.fifth FourLocalGeometry.lead FourLocalGeometry.mid FourLocalGeometry.quad
    linear_combination h''')
    pairs=[(order[i],order[j]) for i in range(4) for j in range(i+1,4)]
    nz=' '.join(f'n{min(a,b)}{max(a,b)}' for a,b in pairs)
    proof.append(f'''  have hq6 : (1 + {X[order[0]]} * {X[order[1]]}) * (1 + {X[order[0]]} * {X[order[2]]}) * (1 + {X[order[0]]} * {X[order[3]]}) *
      (1 + {X[order[1]]} * {X[order[2]]}) * (1 + {X[order[1]]} * {X[order[3]]}) * (1 + {X[order[2]]} * {X[order[3]]}) ≠ 0 := by
    simp only [q] at *
    repeat' apply mul_ne_zero
    all_goals first | assumption | (rw [mul_comm]; assumption)
  exact FourLocalGeometry.no_three_fifths {Bo} {X[f1]} {X[f2]} hq6 hB hu hv
    (h0 _ (by simp)) (h0 _ (by simp)) (fun h => by rw [h] at hnd; simp at hnd)''')
    out.append(f'''
/-- **Row `{key}` is empty** ({doc}). The block `{"".join(map(str,B))}` is regular ({src_B}) and has the
two distinct nonzero regular fifths `x{f1}`, `x{f2}` (`R5` marks), impossible by `no_three_fifths`. -/
theorem empty_row_{key.replace(",","_")} {{{" ".join(X)} : ℚ}}
{hyps}:
    False := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩,
    ⟨n45, n46⟩, n56⟩ := hq
''' + '\n'.join(proof) + '\n')
header='''import Septuple.C0Census
import Septuple.RegularFifth
import FourLocalGeometry

/-!
# Emptiness of ten four-mark rows (refl `four_empty.json`)

refl's argument (`refl/REPORT.md`, `refl/FourLocalGeometry.lean`): `R5(a,b,c,d,z) = L z² - 2N z + R4(a,b,c,d)`
with discriminant `16 ∏ (1 + xᵢxⱼ)`. If the block is regular (`R4 = 0`), `0` is a root, so with nonzero
radicands the block has at most one nonzero regular fifth (`FourLocalGeometry.no_three_fifths`).

* `no_two_nonzero_fifths`: the lemma for the census polynomials `Septuple.C0.R4`, `Septuple.C0.R5`;
* `regularFifth_R5`, `regularFifth_unique`: the same for Dujella's regular fifths
  (`Septuple.IsRegularFifth` of `RegularFifth.lean`): a regular block has at most one nonzero one;
* `regular_block_two_fifths`: any configuration with a regular four-block inside two distinct regular
  five-blocks (nonzero extra entries, nonzero block radicands) is impossible;
* `empty_row_<ids>`: the ten rows of `refl/four_empty.json`, with the hypotheses of refl's
  `c0_row_<ids>` declarations, are empty (generated by `ROOT/lean/c0_work/gen_four_empty.py`).
-/

namespace FourEmpty

open Septuple.C0

theorem fifth_eq_R5 (a b c d z : ℚ) : FourLocalGeometry.fifth a b c d z = R5 a b c d z := by
  unfold FourLocalGeometry.fifth FourLocalGeometry.lead FourLocalGeometry.mid FourLocalGeometry.quad R5
  ring

theorem quad_eq_R4 (a b c d : ℚ) : FourLocalGeometry.quad a b c d = R4 a b c d := by
  unfold FourLocalGeometry.quad R4
  ring

/-- A regular block (`R4 = 0`) with nonzero radicands has at most one nonzero regular fifth. -/
theorem no_two_nonzero_fifths {a b c d e f : ℚ} (hB : R4 a b c d = 0)
    (hq : (1 + a * b) * (1 + a * c) * (1 + a * d) * (1 + b * c) * (1 + b * d) * (1 + c * d) ≠ 0)
    (he : R5 a b c d e = 0) (hf : R5 a b c d f = 0) (he0 : e ≠ 0) (hf0 : f ≠ 0) : e = f := by
  by_contra hef
  exact FourLocalGeometry.no_three_fifths a b c d e f hq (by rw [quad_eq_R4]; exact hB)
    (by rw [fifth_eq_R5]; exact he) (by rw [fifth_eq_R5]; exact hf) he0 hf0 hef

/-- A Dujella regular fifth (`RegularFifth.lean`) is a root of the regular-fifth polynomial. -/
theorem regularFifth_R5 {a b c d x : ℚ} (h : Septuple.IsRegularFifth a b c d x) :
    R5 a b c d x = 0 := by
  obtain ⟨hP, t₁₂, t₁₃, t₁₄, t₂₃, t₂₄, t₃₄, h₁₂, h₁₃, h₁₄, h₂₃, h₂₄, h₃₄, rfl⟩ := h
  have hL : (a * b * c * d - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hP)
  set x := Septuple.regFifth a b c d t₁₂ t₁₃ t₁₄ t₂₃ t₂₄ t₃₄ with hxdef
  have hx : (a * b * c * d - 1) ^ 2 * x = ((a + b + c + d) * (a * b * c * d + 1) +
      2 * (a * b * c + a * b * d + a * c * d + b * c * d)) + 2 * (t₁₂ * t₁₃ * t₁₄ * t₂₃ * t₂₄ * t₃₄) := by
    have hP' : a * b * c * d - 1 ≠ 0 := sub_ne_zero.mpr hP
    rw [hxdef]
    unfold Septuple.regFifth
    field_simp
    try ring
  have hT : (t₁₂ * t₁₃ * t₁₄ * t₂₃ * t₂₄ * t₃₄) ^ 2 =
      (a * b + 1) * (a * c + 1) * (a * d + 1) * (b * c + 1) * (b * d + 1) * (c * d + 1) := by
    rw [h₁₂, h₁₃, h₁₄, h₂₃, h₂₄, h₃₄]
    ring
  have key : (a * b * c * d - 1) ^ 2 * R5 a b c d x = 0 := by
    unfold R5
    linear_combination ((a * b * c * d - 1) ^ 2 * x - ((a + b + c + d) * (a * b * c * d + 1) +
      2 * (a * b * c + a * b * d + a * c * d + b * c * d)) +
        2 * (t₁₂ * t₁₃ * t₁₄ * t₂₃ * t₂₄ * t₃₄)) * hx + 4 * hT
  exact (mul_eq_zero.mp key).resolve_left hL

/-- A regular block with nonzero radicands has at most one nonzero Dujella regular fifth. -/
theorem regularFifth_unique {a b c d x y : ℚ} (hB : R4 a b c d = 0)
    (hq : (1 + a * b) * (1 + a * c) * (1 + a * d) * (1 + b * c) * (1 + b * d) * (1 + c * d) ≠ 0)
    (hx : Septuple.IsRegularFifth a b c d x) (hy : Septuple.IsRegularFifth a b c d y)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) : x = y :=
  no_two_nonzero_fifths hB hq (regularFifth_R5 hx) (regularFifth_R5 hy) hx0 hy0

/-- A regular four-block inside two distinct regular five-blocks, with nonzero extra entries and
nonzero block radicands, is impossible. -/
theorem regular_block_two_fifths {a b c d e f : ℚ} (hB : R4 a b c d = 0)
    (he : R5 a b c d e = 0) (hf : R5 a b c d f = 0) (hef : e ≠ f) (he0 : e ≠ 0) (hf0 : f ≠ 0)
    (hab : q a b ≠ 0) (hac : q a c ≠ 0) (had : q a d ≠ 0) (hbc : q b c ≠ 0) (hbd : q b d ≠ 0)
    (hcd : q c d ≠ 0) : False := by
  have hq : (1 + a * b) * (1 + a * c) * (1 + a * d) * (1 + b * c) * (1 + b * d) * (1 + c * d) ≠ 0 := by
    unfold q at hab hac had hbc hbd hcd
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hab hac) had) hbc) hbd) hcd
  exact hef (no_two_nonzero_fifths hB hq he hf he0 hf0)
'''
text=header+''.join(out)+'\nend FourEmpty\n'
open(os.path.join(ROOT,'lean','Septuple','FourEmpty.lean'),'w',encoding='utf-8').write(text)
print('rows',len(out))
