# Generate TorsionFinite.proofs.lean: FiniteMinimum by per-prime certificates.
from sympy import factorint
def issq(x,p): return pow(x%p,(p-1)//2,p) in (0,1)
def roots(A,p): return [r for r in range(p) if ((3*r*r-4)%p==0 if A else (r*r+4)%p==0)]
def split(A,p): return any(issq(1+r,p) and issq(1-r,p) for r in roots(A,p))
def plan(A,bound):
    out=[]
    for k in range(0,(bound-1)//24+1):
        d=24*k+1
        if d>=bound: break
        if d<=1: out.append((k,d,'trivial',None)); continue
        f=factorint(d)
        if any(e>1 for e in f.values()):
            out.append((k,d,'sq',[q for q,e in f.items() if e>1][0])); continue
        bp=[q for q in sorted(f) if not (q>3 and split(A,q))]
        assert bp, d
        out.append((k,d,'prime',bp[0]))
    return out
B=lambda A: 'true' if A else 'false'
plans={A:plan(A,b) for A,b in [(True,193),(False,769)]}
need=sorted({(A,p) for A in plans for (k,d,kind,p) in plans[A] if kind=='prime'}, key=lambda t:(not t[0],t[1]))
L=['''/- FiniteMinimum by finite certificates. For each `d < 193` (resp. `769`) with `d % 24 = 1`, either
`d` is not squarefree or some prime factor `p` has `¬ splitSupport A p`. For a prime with roots `±ρ`
of the defining condition, the certificate is a non-square `1 ± ρ`, checked by Euler's criterion. -/

theorem nonsq_of_euler {p : ℕ} [Fact p.Prime] {a : ZMod p} (h0 : a ≠ 0) (h1 : a ^ (p / 2) ≠ 1) :
    ¬ IsSquare a := fun h => h1 ((ZMod.euler_criterion p h0).mp h)

theorem not_split_noroot {A : Bool} {p : ℕ}
    (h : ∀ r : ZMod p, ¬ (if A then 3 * r ^ 2 = 4 else r ^ 2 = -4)) : ¬ splitSupport A p := by
  rintro ⟨r, u, v, hr, -, -⟩
  exact h r hr

theorem not_split_of_cert {p : ℕ} [Fact p.Prime] (A : Bool) (ρ : ZMod p)
    (hρ : if A then 3 * ρ ^ 2 = 4 else ρ ^ 2 = -4) (h3 : (3 : ZMod p) ≠ 0)
    (hns : ¬ IsSquare (1 + ρ) ∨ ¬ IsSquare (1 - ρ)) : ¬ splitSupport A p := by
  rintro ⟨r, u, v, hr, hu, hv⟩
  have hr2 : r ^ 2 = ρ ^ 2 := by
    cases A
    · simp only [Bool.false_eq_true, ↓reduceIte] at hr hρ
      rw [hr, hρ]
    · simp only [↓reduceIte] at hr hρ
      have : (3 : ZMod p) * (r ^ 2 - ρ ^ 2) = 0 := by linear_combination hr - hρ
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h h3
      · exact sub_eq_zero.mp h
  have : (r - ρ) * (r + ρ) = 0 := by linear_combination hr2
  rcases mul_eq_zero.mp this with h | h
  · have hrρ : r = ρ := sub_eq_zero.mp h
    subst hrρ
    rcases hns with hn | hn
    · exact hn ⟨u, by linear_combination (-1 : ZMod p) * hu⟩
    · exact hn ⟨v, by linear_combination (-1 : ZMod p) * hv⟩
  · have hrρ : r = -ρ := eq_neg_of_add_eq_zero_left h
    subst hrρ
    rcases hns with hn | hn
    · exact hn ⟨v, by linear_combination (-1 : ZMod p) * hv⟩
    · exact hn ⟨u, by linear_combination (-1 : ZMod p) * hu⟩
''']
for p in sorted({p for (A,p) in need}):
    L.append(f'instance fact_{p} : Fact (Nat.Prime {p}) := ⟨by norm_num⟩')
L.append('')
for (A,p) in need:
    rs=roots(A,p); name=f'ns_{B(A)}_{p}'
    if not rs:
        L.append(f'''set_option maxRecDepth 100000 in
theorem {name} : ¬ splitSupport {B(A)} {p} :=
  not_split_noroot (by decide)
''')
    else:
        rho=rs[0]
        which='Or.inl' if not issq(1+rho,p) else 'Or.inr'
        if which=='Or.inr': assert not issq(1-rho,p)
        L.append(f'''set_option maxRecDepth 100000 in
theorem {name} : ¬ splitSupport {B(A)} {p} :=
  not_split_of_cert {B(A)} ({rho} : ZMod {p}) (by decide) (by decide)
    ({which} (nonsq_of_euler (by decide) (by decide)))
''')
def branch(A, plan_, bound):
    lines=[]
    lines.append(f'''  · obtain ⟨h1, hsf, hmod, hp⟩ := hd
    by_contra hlt
    push Not at hlt
    obtain ⟨k, rfl⟩ : ∃ k, d = 24 * k + 1 := ⟨d / 24, by omega⟩
    have hk : k < {len(plan_)} := by omega
    interval_cases k''')
    for k,d,kind,p in plan_:
        if kind=='trivial': lines.append('    · omega')
        elif kind=='sq': lines.append(f'    · exact absurd (Nat.isUnit_iff.mp (hsf {p} (by norm_num))) (by norm_num)')
        else: lines.append(f'    · exact ns_{B(A)}_{p} (hp {p} (by norm_num) (by norm_num)).2')
    return '\n'.join(lines)
L.append('''theorem finiteMinimum : FiniteMinimum := by
  refine ⟨fun d hd => ?_, fun d hd => ?_⟩
'''+branch(True,plans[True],193)+'\n'+branch(False,plans[False],769))
open('lean/torsion_work/TorsionFinite.proofs.lean','w').write('\n'.join(L)+'\n')
print('certs',len(need))
