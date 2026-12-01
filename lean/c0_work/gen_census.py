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
/-- **`C = 0` for census row `{ids}`**: {desc}. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_{tag} {{{' '.join(X)} : ℚ}}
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
    if mk[0]=='P':
        _,sp,(e,f),((a,b),(c,d))=mk; return f'Piezas `P({sp};{e}{f};{a}{b}|{c}{d})`'
    if mk[0]=='4': return f'`R4({"".join(map(str,mk[1]))})`'
    if mk[0]=='5': return f'`R5({"".join(map(str,mk[1]))})`'
    if mk[0]=='D':
        _,s,(u,v,w)=mk; return f'DKMS star `D({s};{u}{v}{w})`'
rowsj=json.load(open('lean/c0_work/c0_rows.json'))
base=open('lean/c0_work/base.lean').read()
r4='''
theorem sq_of_q {x y : ℚ} (h : IsSquare (q x y)) : IsSquare (x * y + 1) := by
  unfold q at h
  rwa [add_comm] at h

/-- The regular-quadruple polynomial `σ₁² - 4(1 + σ₂ + σ₄)`, equal to `(a+b-c-d)² - 4 q(a,b) q(c,d)`. -/
def R4 (a b c d : ℚ) : ℚ :=
  (a + b + c + d) ^ 2 - 4 * (1 + (a * b + a * c + a * d + b * c + b * d + c * d) + a * b * c * d)

theorem r4_pr_ab {a b c d : ℚ} (h : R4 a b c d = 0) : IsSquare (q a b * q c d) :=
  ⟨(a + b - c - d) / 2, by unfold q; unfold R4 at h; linear_combination (-1 / 4 : ℚ) * h⟩

theorem r4_pr_ac {a b c d : ℚ} (h : R4 a b c d = 0) : IsSquare (q a c * q b d) :=
  ⟨(a + c - b - d) / 2, by unfold q; unfold R4 at h; linear_combination (-1 / 4 : ℚ) * h⟩

theorem r4_pr_ad {a b c d : ℚ} (h : R4 a b c d = 0) : IsSquare (q a d * q b c) :=
  ⟨(a + d - b - c) / 2, by unfold q; unfold R4 at h; linear_combination (-1 / 4 : ℚ) * h⟩

theorem r4_tr_d {a b c d : ℚ} (h : R4 a b c d = 0) : IsSquare (q a b * q a c * q b c) :=
  ⟨(d - a - b - c - 2 * a * b * c) / 2, by unfold q; unfold R4 at h; linear_combination (-1 / 4 : ℚ) * h⟩

theorem r4_tr_c {a b c d : ℚ} (h : R4 a b c d = 0) : IsSquare (q a b * q a d * q b d) :=
  ⟨(c - a - b - d - 2 * a * b * d) / 2, by unfold q; unfold R4 at h; linear_combination (-1 / 4 : ℚ) * h⟩

theorem r4_tr_b {a b c d : ℚ} (h : R4 a b c d = 0) : IsSquare (q a c * q a d * q c d) :=
  ⟨(b - a - c - d - 2 * a * c * d) / 2, by unfold q; unfold R4 at h; linear_combination (-1 / 4 : ℚ) * h⟩

theorem r4_tr_a {a b c d : ℚ} (h : R4 a b c d = 0) : IsSquare (q b c * q b d * q c d) :=
  ⟨(a - b - c - d - 2 * b * c * d) / 2, by unfold q; unfold R4 at h; linear_combination (-1 / 4 : ℚ) * h⟩
'''
header_doc=base
thms=[gen(r['ids'],ast.literal_eval(r['marks']) if isinstance(r['marks'],str) else r['marks']) for r in rowsj]
open('lean/Septuple/C0Census.lean','w').write(header_doc+r4+''.join(thms)+'\nend Septuple.C0\n')
print('theorems',len(thms))
