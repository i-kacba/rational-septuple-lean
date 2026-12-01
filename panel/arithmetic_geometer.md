# Panel — arithmetic geometer: where can rational septuples live?

Perspective: rigor about where rational points can and cannot be on V7 = X_7 (the variety t_ij² = 1 + x_i x_j), on its
subvarieties, and on the covers we build. I formed the view below from the literature first (DKMS, Dujella–Kazalicki
1609.09356, Kazalicki–Naskręcki 2101.11705, rStation 20/21/25/93/95/151, Dujella's open-problem list of 14 Nov 2026).
Only then did I read our record (CONTEXT facts 1–21; the piezsurf, nearfam, torsion, regconf, disproof and local reports).
One quick experiment (§5) is new. rStation papers are unrefereed AI-agent work, and they are cited as such.

## 0. Verdict

1. **No global obstruction can exist for the full problem.** X_7 has smooth rational points, for example {0} ∪ sextuple,
   where all t_ij ≠ 0. Near such points Q_p-points are dense, so nothing local or Brauer–Manin can exclude the
   non-degenerate locus (local/REPORT Thm 9 is the same fact).
   - Unconditional non-existence is therefore possible only at two levels: **(a) curves** (Faltings, Chabauty, descent,
     Mordell–Weil sieve) and **(b) families**, that is function-field rigidity.
   - Everything in between, meaning positive-dimensional classes of general type, needs Lang's conjecture.
   - So "a meaningful non-existence theorem for a large class" realistically means a **function-field theorem** (no
     families of type X). It does not mean another census of excluded curves.
2. **Under (weak) Bombieri–Lang:**
   - X_7 is of general type (rStation 151: X_m is of general type for m ≥ 5; κ(X_4) = 0).
   - So septuples are finite outside the special set: the positive-dimensional subvarieties that are not of general type.
   - A rational septuple is therefore either on a **special subvariety defined over Q with dense points**, giving
     infinitely many, or **sporadic**.
3. **Every known special subvariety of X_7 (non-degenerate) lies over a field containing √−1.**
   - These are the Q(i) families of rStation 21/25/89 and the degree-24 elliptic families of rStation 93 (row E).
   - Isolated septuples over real quadratic fields exist, but no real *family* is known.
   - New supporting evidence: the transcendental cohomology carrying this geometry has **CM by Q(i)**.
     - The weight-5 newform in the count of Diophantine quadruples over F_p (Dujella–Kazalicki Thm 1) is
       η⁴(τ)η²(2τ)η⁴(4τ) ∈ S_5(Γ0(4), χ₋₄). Its coefficients e(p) vanish for p ≡ 3 (mod 4). It is the natural
       candidate for H^{4,0}(X_4), since h^{4,0} = 1 (rStation 151 calls this consistent, not proved).
     - I checked that the Piezas base K3 E_M (piezsurf §2.3, ρ = 20) also has CM by Q(i) (§5).
   - Caveat: CM alone does not obstruct Q-rational curves. Singular K3s over Q can have all of NS over Q (Elkies–Schütt).
     It is a pattern, not a proof.
4. **Heuristic.** On a family whose rational points grow like H^α, imposing c residual square conditions leaves an
   expected count of about Σ H^{α − cβ}, with β ∈ [½, 1].
   - Elliptic families (Croatian olive, Konavle) have growth (log H)^{r/2}. Their expectation converges, dominated by
     the first few points, which are already checked.
   - Divergence, and hence possibly infinitely many septuples, needs **polynomial point growth, which means dimension
     ≥ 2 or a rational base, together with a single residual square**.
   - That region is exactly where nobody has done the Kodaira classification. Its residual completions have never been
     examined (see #1).
5. **My numbers.**
   - P(a rational septuple exists) ≈ 10–15%.
   - P(this team finds one in the next days) ≈ 1–2%.
   - P(we prove a clean, meaningful class theorem) ≈ 30–40%, mostly through #2 and #3.

## 1. Rigor map: which subvarieties can carry infinitely many rational points

| Locus | Geometry | Q-points | Status |
|---|---|---|---|
| Degenerate loci (x_i = 0, x_i = x_j, x_i = ∞) | contain copies of X_6 and its special loci | dense | excluded by definition |
| Fixed triple {a,b,c}: other 4 entries | (Z/2)^6-cover Y → E_abc⁴, entries in the coset P0 + 2E(Q) | q(Y) = 4, so Alb = E⁴ and Faltings gives nothing; ramified covers of abelian varieties are Lang-open | every **curve** in Y has genus ≥ 1. Genus-one curves are translation or multiplication graphs (CM curves with j = 1728 add [i]-graphs over Q(i)), classified for 3 constants (rStation 20: size ≤ 6). A dense locus maps onto a translate B + P (Faltings). If dim B ≥ 2, some pair cover over B is branched along preimages of the irreducible genus-5 curve {x_i x_j = −h²}, which has positive self-intersection. So that cover is of general type, and 2-dim dense loci are excluded **under Lang** (generic triple, distinct branch points) |
| 3 constant entries, genus-0 source | entries are C(t)-points of the genus-1 curve C_abc | — | **no non-constant family over C(t)** (no rational curves on E). Trivial but rigorous |
| 2 constant entries {a,b} | moving entries on the conic C_ab, d(u) = 4u(1−u)(au−b)/(b−au²)² of degree 4; each pair lives on the **K3** double cover of P¹×P¹ branched in a (4,4) curve (the two-anchor elliptic K3 of rStation 26/31) | K3s have infinitely many rational curves | open: 5-cliques of rational curves |
| 1 constant entry a | d = (u²−1)/a; each pair lives on the **del Pezzo of degree 4** w² = a² + (u²−1)(v²−1) (branch (2,2)) | dense, unirational | open: 6-cliques. The likeliest home of a Q(t)-septuple, if one exists |
| Known Q(i) families (rows B, B′, B″) | genus-one fibres over genus-one bases | infinite over Q(i) | over Q only W ∩ W̄ survives. On the class-54 order-4 locus the rational points lie on six curves, five of genus ≥ 9 and one with no real points (rStation 25) |
| Row E (1 constant, six order-6 translates) | elliptic curves over degree-24 totally complex fields | infinite over K | √−1 sits in the coefficients of u |
| C=0 curves from marks (regconf, refl) | genus 11–26 (and more) | finite (Faltings) | many excluded; the rest are sporadic lottery tickets |
| C=0 surface S (piezsurf) | κ ≥ 0 proved, expected 2 | conjecturally not dense | slices have genus ≥ 13 |
| **2-dim almost-septuple surfaces W_T (atlas rank 5, 0 residual classes; 11 types, 13 census rows)** and higher-dim populated types | **not classified** | unknown | **open: see #1** |

Brauer–Manin and descent: they are useful only on curves, where they are already used well (H27 598, shared 596,
conductor-66). For surfaces and up, every class we care about contains smooth rational boundary points, so there is no
obstruction to exploit.

## 2. Top 3 (ranked)

### #1 — Special-subvariety triage of the populated almost-septuple region (construction first)

**Idea.**
- nearfam/atlas.tsv sorts the 100 known 20/21 sets into 54 regularity types.
  - 11 types have Jacobian rank 5 and **0 residual good-edge classes**: surfaces W_T on which all 20 good edges are
    automatically squares. They hold 13 of the 100 census rows. 9 more rank-5 types have 1 residual class.
  - The most populated types are higher-dimensional: type 26 (dim 4, 6 residual, 12 rows), type 47 (dim 3, 2 residual,
    9 rows) and type 52 (dim 4, 6 residual, 6 rows).
- nearfam/REPORT.md ("What remains open") says that most atlas types have **no Kodaira classification**.
- Each W_T has a completion W'_T = W_T(√(1+fg)) ⊂ X_7, a surface of septuples.
- If some W_T has dense points (κ ≤ 1) and its completion is not of general type, we get infinitely many septuples.
- Even without that, a W_T with dense points is a **2-parameter family of almost septuples**. That would be new:
  Dujella's Problem 3.3 was solved by a 1-dim family, the Croatian olive, and I know of no 2-parameter family.

**Why it could work.**
- §0.4: this is the only region where the expected count can diverge.
- The configuration program (regconf/refl) did something different. It forced the 21st edge with more marks, which cuts
  the dimension to 1. That produced curves of genus ≥ 11, whose points are sporadic.
- The double-cover completions of dense 2-dim families have never been examined.
- The sextuple world did gain its families (DKMS, Piezas) from special 3-folds. The analogous step here is untested.

**First steps (hours, on compute-host; reuse piezsurf/genus_bound.py, slice_full.py and nearfam/atlas.py).**
1. For each of the 11 r=0 types and the 3 rank-6 curve types (30, 31, 35): build W_T from its P_j equations in Singular
   and isolate the component through each control.
2. Slice through the control by fixing x_k, x_ix_j or x_i/x_j, as piezsurf did. Get geometric-genus bounds of each slice
   mod p.
   - A slice of genus ≤ 1 is a 1-dim almost-septuple family. Then compute its rank and the genus of the 21st cover along
     it (Croatian-olive style).
3. Test density directly: search rational points of small height on W_T near the control (Hensel or tangent-direction
   lifting). Many points mean W_T is special; only the control means it is sporadic.
4. For any W_T with dense points:
   - compute the branch divisor of 1+fg on a birational model, from its odd-order zeros and poles;
   - classify the completion: on a rational surface a plane branch curve of degree ≤ 4 gives a rational surface,
     a sextic with ADE singularities a K3, and ≥ 8 general type;
   - otherwise use pencil-genus growth;
   - hunt points on any completion with κ ≤ 1.
5. Then run the same pipeline on the 20/21-loci of types 47, 26 and 52, which are (Z/2)^r-covers of the regularity
   variety.
6. A side branch on the dense sextuple 3-folds:
   - restrict the Piezas abelian surfaces A_r ≈ C_M² to their elliptic curves (graphs of [n]+T) and the DKMS family to
     its elliptic fibres;
   - decide whether the genus-2 quotient y² = ∏_{i≤5}(x_i e+1) acquires a point over Q̄(E).
   - nearfam's audit (50 regular extensions and 884 group-law expressions per surface) tested explicit candidate
     formulas, not all functions on the curves of A_r.

**Assumptions and risks.**
- The atlas "residual 0" is computed from square-class identities and may miss component subtleties; check this at the
  controls.
- 7th entries of high degree make branch curves large, so the most likely outcome is general type everywhere.

**Probability and payoff.**
- P(some W_T has dense points, giving a new 2-dim almost-septuple family) ≈ 15%.
- P(a special completion) ≈ 3%. P(honest septuples) ≈ 2%.
- Cost ≈ 1 agent-day. Highest expected value of anything left on the construction side.

**Drop when:**
- every slice through every control of the 14 r=0 types and of types 47, 26 and 52 has genus ≥ 2, and
- the small-height searches return only the controls.

Then record "almost-septuple regions are sporadic" and stop construction-by-search altogether.

### #2 — Function-field program with ≤ 2 constant entries (both directions; sharpen funcfield/)

**Idea.** A septuple over Q(t), or over Q(E) with E(Q) infinite, gives infinitely many rational septuples. A
classification of such families is the only realistic **unconditional class theorem**. The §1 table gives a clean ladder:
- 3 constants: genus 0 is impossible (trivial); genus 1 over Q is done (rStation 20).
- 2 constants: 5-cliques on the two-anchor K3.
- 1 constant: 6-cliques on the dP4 pair surface.
- 0 constants: everything.

**Why it could work.**
- Rational curves exist in X_6 over Q (the Piezas one-parameter family; DKMS). Genus-one families of septuples exist over
  Q(i) and over degree-24 fields.
- The K3 and dP4 pair surfaces carry many rational curves, so clique questions on them are finite lattice and Gröbner
  problems once degrees are bounded.
- rStation has covered mainly *translation* architectures (rows A–F of paper 93) and specific anchors (26, 31).
  Non-translation genus-0 families with 1–2 constants are largely open.

**First steps.**
1. **One anchor, rational source, search over F_p(t).** Normalize u₁ = t.
   - Every other u_j comes from the conic w² − (t²−1)u² = a² − (t²−1) through (1, a), parametrized by λ_j ∈ F_p[t]_{≤1,2}.
   - Test pair squareness with python-flint nmod_poly or C++ on compute-host.
   - Search for 5-cliques at p ∈ {11, 13, 17, 19, 23}, over all a ∈ F_p*.
   - Consistent hits across p mean you should lift to characteristic 0 and check whether i is needed.
2. **Two anchors, MW lattice.**
   - For anchor pairs {a,b} taken from known sextuples and almost septuples (a few hundred), compute the Mordell–Weil
     rank of K_ab → P¹_u (Shioda–Tate plus specialization ranks), as rStation 26/31 did for single anchors.
   - Enumerate small-height sections in the coset P0 + 2E and test pairwise goodness, d(u_i)d(u_j)+1 = □ in Q(u).
   - A 4-clique is a septuple over Q(u).
3. **Symmetric (1,6) ansatz over Q.**
   - Set u_k = u(σ^k t) with σ(t) = (t−1)/(t+2) of order 6 over Q (tr²/det = 3), and deg u ≤ 3.
   - Only 3 conditions remain (j = 1, 2, 3). Solve by Gröbner in Singular over Q and mod p.
   - This is the genus-0 analogue of row E; there the order-6 translation needed degree-24 fields.
4. **Theorem attempt.** For 2 constants and deg u₁ = 1, bound the good-section graph using the MW lattice for generic
   anchors (generic Picard number of K_ab). Write up the 3-constant genus-0 statement as a lemma (Lean-able).

**Risks.** Degree bounds make negative results conditional on degree ("no family of degree ≤ n"). A genuine theorem
needs an a-priori degree bound (abc for function fields alone does not give one: any three hyperplanes of the
arrangement are independent, so the relations are 4-term).

**Probability and payoff.**
- P(a Q(t)-septuple) ≈ 1%; P(a Q̄(t)-family that needs i) ≈ 5%.
- P(a clean low-degree classification) ≈ 50%; P(an unconditional theorem for the 2-constant class) ≈ 15–20%.

**Drop when:**
- there are no 5-cliques for deg λ ≤ 2 at 5 primes;
- no 3-clique of good sections turns up among ≥ 100 anchor pairs; and
- the (1,6) Gröbner systems are empty over Q up to deg u = 3.

Keep only a theorem thread if one is in sight.

### #3 — The √−1 law: Galois descent classes and the real place (structural, mostly disproof)

**Idea.** Make the pattern of §0.3 precise.
- Every known family W ⊂ X_7⊗Q̄ satisfies W̄ = g·W for some g in ⟨−1⟩ × (Z/2)^21 × S_7: negation, root signs,
  permutations.
- So W descends to Q only as a family of a **twisted** problem. Examples:
  - The split model Y_7: 1 − r_ir_j = □. This is the linear model of rStation 136/151 read over Q, and it is the twist of
    X_7 by negation over Q(i).
  - The mixed systems of rStation 89, with a forced K₄ of minus signs.
- Conjecture: for every special family the descent class g is non-trivial, forced by a real-place definiteness argument.
  The prototype is rStation 21 Thm 1 together with torsion/REPORT §1: a non-±S good difference needs its edge
  function's zeros at halves with X = ±ih, i.e. X² + h² = 0, which is non-real.
- Proving this for translation-type genus-one families with k = 0, 1, 2 constants would complete rows D–F of rStation 93
  over all real fields: "no genus-one translation family of rational septuples". That is a meaningful, natural-class
  theorem.

**Why it could work.**
- The mechanism is already proved in two places: rStation 21 (good differences ⊂ {±S} without i) and torsion/REPORT §1
  (real-place exclusion of order-4 edges).
- rStation 95's edge-class options (i), (ii) and (iii′) reduce the remaining cases to explicit polynomial systems.
- The CM-by-Q(i) data (X_4's form; the E_M K3, §5) say the whole geometry is "Q(i)-flavoured".

**First steps.**
1. **CM checks (30–60 min).** Run the §5 test on:
   - the reflected K3 over the m-line (CONTEXT fact 10);
   - the two-anchor K3s at the special anchors of rStation 31;
   - the elliptic surfaces E_A, E_F, E_G of nearfam (AS025).
   Record each CM field. A K3 carrying families with CM by a field other than Q(i) would break the pattern; note it.
2. **Descent classes (1–2 h, exact arithmetic).**
   - For the 12 published Q(i)-septuples (rStation 21 §6), the class-54 family (25), the B″ layer (89) and the row-E
     controls (93), compute the conjugate and find the g with W̄ = g·W.
   - Tabulate g and the real-place sign pattern it forces.
3. **Proof attempt.**
   - Generalize rStation 21 Thm 1 to k = 0, 1, 2 constants with arbitrary translation edges over a real field: show that
     option (ii) and (iii′) edges force a non-real zero and that option-(i)-only cliques of size ≥ 6 do not exist.
   - Lean-formalize the polynomial identities (the policy requires this for reductions).

**Risks.** Duplicates live rStation threads (93, 95, 98, 100), so read their latest versions first. The law may be false
for non-translation families; that would be a good outcome, see the drop rule.

**Probability and payoff.**
- P(a theorem for translation families over real fields) ≈ 20–25%.
- P(constructive surprise: a family with trivial descent class) ≈ 0.5%.

**Drop when:**
- the descent classes are heterogeneous with no uniform sign mechanism, or
- the proof stalls on the P4 (Z/2×Z/4) case of rStation 95 (their Conjecture 6.1) after a day.
If a real-field family appears instead, drop the proof and exploit the family at once.

## 3. What to STOP (and why), and what to finish first

- **STOP the marks → C=0 curve → sieve/Chabauty/Lean pipeline (regconf, refl, disproof) now, not after the 22
  five-mark surfaces.**
  - Each object is a curve of genus ≥ 4 or a surface of general type. Its prior chance of holding a septuple beyond the
    heights already searched is ≈ 0 (§0.4).
  - An exclusion removes a measure-zero class, so the 1242 open factor occurrences do not change the picture.
  - **Finish one cheap item first:** the 5 zero-dim five-mark rows with guarded F_p-points at all 18 tested primes
    (CONTEXT fact 19).
    - By Chebotarev, that means either a rational point or an **intersective** Galois structure (or an orbit with a
      tiny density of split primes).
    - Given √−1, expect the classic Q(i), Q(√2), Q(√−2) biquadratic pattern, where every Frobenius fixes one of the three
      quadratic orbits.
    - Compute the orbit fields (1–2 h). A Q-orbit is a candidate septuple; check it exactly.
- **STOP sextext/ for isolated known sextuples.**
  - rStation 5/15/109/110/111 already proved 14 non-extendable, computed ranks for 308 and ran a 4388-sextuple descent
    census.
  - The random-model chance that a sextuple of height H extends is ≈ H^{−3}, and summed over the known corpus it is ≪ 1%.
  - Fold the *family* version, extending DKMS, Piezas or DKP over function fields, into #2.
- **Narrow numfield/.**
  - Septuples over number fields are trivial: adjoin the 21 roots.
  - Keep only the Galois structure of the zero-dim rows (above) and the descent-class table (#3 step 2).
- **STOP height and MW sweeps on general-type loci.** This covers the RegularSeven sieve (4.6·10^14 pairs),
  reflsweep, the piezsurf fibre and slice searches, and the per-u genus-3 fibres planned to height 10^4. Their expected
  yield beyond the current bounds is ≈ 0.
- **Pause Lean formalization of individual exclusions.** Keep Lean for:
  - the witness, if one appears;
  - reductions used in constructions;
  - any class-level theorem from #2 or #3.
- The zero-pair/degenerate sector is already closed (CONTEXT fact 8, rStation 1/2/52/132); keep it closed.

## 4. One-paragraph rationale for the ordering

#1 is first because it is the only unexamined place where §0.4 allows divergence. It is anchored in the observed
rational points (all 100 known almost septuples) and comes with a mechanical kill criterion; even a partial success
(a 2-dim almost-septuple family) is new. #2 is the only source of unconditional theorems about large classes and the
only route to a *family* over Q; funcfield/ is already running, and this plan gives it concrete targets. #3 turns the
single most consistent empirical fact (√−1 in every family) into a theorem attempt. It also tells #1 and #2 where *not*
to look: anything whose special structure needs a 4-torsion point or a non-real tangency.

## 5. New evidence: the Piezas base K3 has CM by Q(i)

Script: [k3_cm_test.py](ag_scripts/k3_cm_test.py), pure Python, < 1 s. For E_M: Y² = Z(Z+1)(Z+M(r)),
M = (r+1)(2r−1)/(r−1) (piezsurf §2.3, ρ = 20), compute S(p) = Σ_{r,Z} χ(Z(Z+1)(Z+M(r))). Since
#X(F_p) ≡ 1 + a_p(T) (mod p) up to a small boundary constant, S(p) mod p tracks the transcendental trace a_p(T).

- ρ = 20 already forces CM (T has rank 2). The test identifies the CM field.
- S(p) ≡ 0 (mod p) for **all 18 primes p ≡ 3 (mod 4)** in 7…151.
- For p ≡ 1 (mod 4) the residue is nonzero. It matches a_p(T) = ±2(x²−y²) with p = x²+y²:

  | p | x²+y² | a_p(T) | S(p) mod p |
  |---:|---|---:|---:|
  | 5 | 1+4 | −6 | −1 |
  | 13 | 4+9 | 10 | −3 |
  | 17 | 1+16 | −30 | 4 |
  | 29 | 4+25 | 42 | 13 |
  | 37 | 1+36 | −70 | 4 |

So T(E_M) is the weight-3 CM-by-Q(i) motive: the η(4τ)⁶ family, up to twist. Status: computational, unformalized.
Together with Dujella–Kazalicki Thm 1 this gives two independent spots where the septuple geometry is CM by Q(i).
