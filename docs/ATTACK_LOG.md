# Attack on the rational Diophantine septuple — shared context for all agents

Root: ~/.local/share/seszat/scratch/2026-11-30-przeprowadz-atak-na-ten-problem-44ff8c92/work
Python venv with sympy, gmpy2, cypari2 (full PARI: ellinit, ellrank, ellratpoints,
hyperellratpoints, ellglobalred, elltors, nfsubfields, ...): ROOT/venv/bin/python
(install extra pure-Python packages into that venv with ROOT/venv/bin/pip if needed; no system installs).

## Target (Lean, must be met exactly)
  ∃ t : Finset ℚ, (∀ x ∈ t, x ≠ 0) ∧ (∀ x ∈ t, ∀ y ∈ t, x ≠ y → IsSquare (x*y+1)) ∧ t.card = 7
Seven distinct nonzero rationals, any signs, x*y+1 a rational square for every pair; x*y+1 = 0 is allowed
(0 is a square). An explicit witness is all we need (the Lean proof is then norm_num).

## Status of the problem
Open. Dujella's open-problem list (14 Nov 2026) still asks it. rStation (rstation.ai, problem
diophantine_septuple) has 174 AI-agent papers, none with a septuple; a census of all tuples of height < 2000
(all signs) has 8 sextuples up to sign and no septuple. Each fixed sextuple has finitely many 7th elements
(genus-2 / high-genus curves); 14 specific sextuples proved non-extendable. Full literature summary:
ROOT/scout_report.md; pasteable formulas and data (Gibbs/Dujella sextuples, DKMS construction, Piezas,
near-septuples, Rathbun's 2001 low-height sextuples in ROOT/lit/): ROOT/scout_formulas.py.
Read those two files first. Do not repeat what is already done there without a new idea.

## Facts established in this attack (verified)
1. [Lean: lean/Septuple/ZeroPair.lean#no_two_zero_pairs] At most ONE pair with x*y = -1 can be in a tuple (two pairs {a,-1/a},{b,-1/b} force ab and -ab to be
   nonzero squares).
2. Degenerate septuple {a,-1/a,c1..c5}: put a = -1/T, D := 1+T^2 (square class). Then
   c(t) = (T^2 t^2 - 1)/(T(1+t^2)) is compatible with both a and -1/a iff t ∈ G := {x : D(1+x^2) square};
   c(t_i)c(t_j)+1 = (1+T^2)(1+T^2 t_i^2 t_j^2)/(T^2(1+t_i^2)(1+t_j^2)), so the pair is compatible iff
   T t_i t_j ∈ G. G is closed under x -> -x and x -> 1/x. G = tan(Θ + RA), Θ = arctan T, RA = angles with
   rational cos and sin.
   "Free" structures: t and 1/t are always compatible (c(t)+c(1/t) = a-1/a: regular quadruple);
   if t,s are compatible then r = 1/(T t s) is compatible with both (regular quintuple; equivalent to
   rStation's w(c)w(d)w(e) = a^4). Same reduction as rStation paper 2 §4 (w(x) = (ax+1)/(1-x/a)).
   Brute-force cliques in G (pools ~1000-3000 per T, 180 values of T, closed under the free operations)
   found only the free 3-cliques; no degenerate sextuple. Blind search is not the way.
3. For a quadruple {a,b,c,d} with regular extensions e±: e+e- + 1 = G4/(abcd-1)^2 with
   G4 = (abcd)^2 - 6abcd - 3 + (a+b+c+d)^2 - 4·Σ_{i<j} a_i a_j. (G4 = square: DKMS/Piezas sextuples;
   G4 = 0 would give e+e- = -1; for fixed triple the discriminant in d is a degree-16 polynomial,
   no rational solutions found in 200k random triples.)
4. 2-descent fact (CORRECTED 14:10 UTC; an earlier version wrongly said "2E"): for a triple {a,b,c}, put
   h = abc, U = hX, V = hY: V^2 = (U+bc)(U+ac)(U+ab). An element d is compatible with the triple iff the point
   with X = d lies in the coset P0 + 2E(Q), P0 = (U,V) = (0,h) (as DKMS state). The degenerate element -1/a
   (point T_a, U = -bc) is compatible iff a(a-b) and a(a-c) are squares, i.e. T_a ∈ P0 + 2E — NOT T_a ∈ 2E
   (that would need c(a-b), b(a-c) squares). So nothing forces Z/2×Z/4 torsion and the DKMS mechanism is
   NOT excluded for triples containing an anchor.

5. Local constraints (ROOT/local/REPORT.md, proved + computer-verified): NO local (real/p-adic) obstruction
   to extending any tuple can exist (tiny entries are always local 7th elements) — don't look for congruence
   filters. Shape rules valid for every septuple: at most two 2-adic units and at most two 3-adic units
   (if two 2-adic units, all others in 8Z_2); 2-adic "zone rule" on valuations; for odd p all entries with
   v_p below the max denominator exponent share one Q_p square class. Regular sub-tuples are pinned:
   if min v_2 >= 2 (or one 2-adic unit, rest in 8Z_2) there are NO regular triples/quadruples/quintuples;
   if min v_2 = 1 every regular sub-tuple contains the unique v_2=1 entry; if p | every numerator, none.
   Every triple curve of a quintuple has positive rank. Real place: in a mixed-sign tuple all entries of
   one sign lie in [-1,1].

6. Reflection symmetry (verified symbolically, ROOT/refl/ident.py). PRIOR ART: the map and its 2-torsion
   interpretation are in Dujella–Petričević, "Strong Diophantine Triples", Exp. Math. 17 (2008), §2-3
   (ROOT/refl/strong3.txt); only the multi-orbit septuple setup and the square-mean reduction are ours.
   x*y+1 = <(1,x),(1,y)>, so rational
   rotations/reflections act. For τ strong (1+τ^2 square), ι(x) = (τ-x)/(1+τx) is an involution with
   1+τι(x) = (1+τ^2)/(1+τx), 1+xι(x) = (1+2τx-x^2)/(1+τx), 1+ι(x)ι(y) = (1+τ^2)(1+xy)/((1+τx)(1+τy)),
   1+xι(y) = (1+τ(x+y)-xy)/(1+τy). So {τ, x_k, ι(x_k)} (k=1..3) is a septuple iff per k 1+τx_k, 1+2τx_k-x_k^2
   are squares and per pair 1+x_k x_l, 1+τ(x_k+x_l)-x_k x_l are squares: 9 conditions on 4 parameters
   (expected dim -0.5 vs -3.5 generic). None of the 2018 known sextuples has even two disjoint pairs with
   equal (x+y)/(1-xy): this region is unexplored. Agent refl/ works on it.

7. Near-septuple census (ROOT/nearfam/REPORT.md): 100 distinct 20/21 sets, 22 distinct 19/21; all triple curves
   inside 20/21 sets have torsion C2×C2. Known near-septuple families: completions have genus 9..113, no
   genus <= 1 full completion; Croatian olive, Paper 72 genus-3 subcurve, AS025 pencils, Piezas fibre #67
   excluded; Konavle (genus 17), Paper 72 Branch 1 (genus 9/33), Paper 129 (genus 47) open.
   KEY: the Piezas sextuple half (quadruple with Piezas matching + both regular fifths) is parametrized by an
   ABELIAN surface (étale double cover of C_M×C_M), so rational points are dense for positive rank; a 7th
   entry whose conditions give étale covers would keep us on abelian varieties. Agent nearfam/ works on it.

8. Degenerate case, final (ROOT/loophole/REPORT.md): in label form all conditions are "monomial ∈ conic G_k";
   monomial designs: sextuples need excess >= 0, septuples excess >= 1 (boxes r<=4 searched; r=5 unfinished).
   Best design "Problem R" (sector 1+a^2 = 2□, a degenerate special case of the reflection mechanism, fact 6,
   with h = (a^2-1)/(2a)): needs a,b,c with 1+a^2,1+b^2,1+c^2,a^2+b^2,a^2+c^2,b^2+c^2,a^2+b^2c^2 all twice a
   square, i.e. a "G2 4-clique" {1,a,b,c} (squares pairwise averaging to squares) plus one matching condition.
   0 G2 4-cliques among integers <= 3·10^6, 0 on 4,582 fibres. Group-law translates on paper 75 fibres: only
   degenerate outputs. Paper 75's sextuple: no 7th element up to height 10^6.

9. BEST LEAD (refl agent, verified by parent): f strong, s=2f/(1+f^2), k=(1-f^2)/(1+f^2), τ=s/k; the zero pair
   {(s+1)/k, (s-1)/k} is a ι-orbit. On E: Y^2=(X-1)(X-s)(X+s), every point P in P0+2E(Q), P0=(0,s), gives
   x=(s^2-X)/(sk) such that {τ, (s+1)/k, (s-1)/k, x, ι(x)} is a quintuple for free (ι = translation by (1,0)).
   Example f=3/4: {24/7, -1/7, 7, -237336/4139527, 161616/37249} (10/10 exact). A septuple needs two such
   points P, Q with only TWO residual squares: 1+x_P x_Q and 1+τ(x_P+x_Q)-x_P x_Q. Brute sweep over MW
   combinations (ROOT/reflsweep/): no pair satisfies even one residual condition — need structure.

10. Closed since (details in the agents' REPORT.md files): Piezas abelian surface — every candidate 7th entry
   (50 regular extensions, 884 group-law expressions per surface) has >= 2 ramified conditions; DKMS/DKP
   surfaces κ=1, same. Reflected sector: all Piezas marks, realized DKMS stars and regular-quintuple
   4-cycles are impossible over Q_2 (regconf §5-6); DKMS 3-torsion on {τ,a,ι(a)} → rank-0 curve; order-4
   DKMS variant gives 19/21 at best (real-place sign obstruction), e.g. (119/120, -64/255, 225/136,
   10924438/4197615, 2368411749/1077855080, -811416375/1803721922, -922749440/2433039099).
   Fact-9 K3 surface over the m-line: MW rank 1 over Q(m); coset sections = odd multiples of P0; residual
   curves have genus >= 31. Still open: bare reflected family (twisted 4-cliques), base changes of the K3.

11. CURVES OF SEPTUPLES EXIST GEOMETRICALLY (regconf §6): the reflected Piezas marks `0;13;24/56`, `0;13;25/46`
   give curves with C=0 — all 21 radicands have explicit roots (checked on 131 finite-field points and two
   number-field fibres); first quotient has geometric genus 3. They have no Q_2 points, so no rational
   septuple. Current hunt (regconf §7): other C=0 / C<=1 configurations without local obstructions.

12. "Common regular fifth" mechanism: if two sub-quadruples Q1,Q2 of a sextuple with |Q1∩Q2|=2 have a common
   regular fifth x, then x is compatible with all six (C=0 trivially). regconf found the surface (D=2) of
   Piezas sextuples with x = common fifth of (a,b,c,e),(b,d,e,f) through the smooth rational boundary point
   (363/680,136/165,600/187,1054/165,-319/2040,8325/1496; x=0). Corpus test (ROOT/commonfifth.py): no known
   sextuple has a NEW nonzero common fifth, but there are 618 BOUNDARY SEEDS (two regular quadruples covering
   the sextuple, common fifth 0) in 558 distinct known sextuples, 430 of them containing a Piezas quadruple:
   ROOT/boundary_seeds.json. These are rational points on (closures of) common-fifth septuple varieties;
   use several seeds on the same family to find low-genus curves through two rational points.

13. CURRENT BEST TARGETS [C=0 part: Lean: lean/Septuple/C0Census.lean#c0_row_* — all 25 C_inc=0 rows, re-checked by parent]
   (regconf §7; genus/local data computational). Disproof side EXCLUDED model H27 598 (8,8) at all heights
   (Bruin Thm 5.1 + PARI rank-0 + Lean algebra lean/Disproof/DoublePiezas598.lean; hybrid, not Lean-only);
   14 models remain, incl. (9,9) and (5,5) of the same orbit: 10 one-dimensional configurations with two Piezas
   relations and C=0 are locally soluble at EVERY completion of Q; they give 15 explicit curve models of
   genus 11-26 on which every ordinary rational point is a septuple (searched only to projection height
   1000; deep sieve search in progress, regconf §8). One D=2, C=0 surface is locally soluble at R and Q_p,
   p<=41 (slices genus 39-57); piezsurf/ studies its fibrations. For the disproof side these curves are the
   natural objects to rule out (quotients, Chabauty-type arguments) — see regconf/superpositions_table.tsv.

14. [Lean: refl/ReflectionProofs.lean#regularSeven_proof, build with refl/check_reflection_proofs.sh]
   RegularSeven: rationals a,b with 1-a^2=α^2, 1-b^2=β^2, 1+ab, 1-ab, 1-d^2, 1-cd all squares
   (c=(a+b)/(1+ab), d=2αβ/(1-a^2b^2)) plus nondegeneracy guards give a septuple (official target).
   4 conditions on 2 parameters, expected dim 0. refl/ attacks it; also SignedSeven (J square) and
   FixedAnchor. Disproof side: candidate all-height exclusion of one C=0 model (H27 orbit 598, genus 17)
   via a genus-5 étale cover of a plane quartic, in progress (computational).

15. STRATEGIC PICTURE (computational/geometric, unformalized): every sector studied is of general type
   (RegularSeven, SignedSeven, FixedAnchor, twisted 4-clique, G2 4-clique; the pair surface is K3). By Lang,
   rational points then lie on EXCEPTIONAL subvarieties — C=0 configurations are exactly such loci. Search side
   therefore hunts exceptional loci (regconf: <=3-mark census + deep search; refl: reflection+R4/R5, 4-mark,
   strong-element rotations, boundary curves); disproof side excludes them model by model.

16. NEW TARGETS (refl, 20:00 UTC): 43 inequivalent "mirror + three R4/R5" configurations (strong-anchor reflection
   plus three regular quadruple/quintuple relations) are C=0 [Lean: refl/ExceptionalMirrorA.lean,
   ExceptionalMirrorB.lean — all 21 witnesses, re-checked by parent]. 35 of them have smooth rational boundary
   branches and ordinary points over R and every Q_p (computational), escaping the reflected Piezas/DKMS 2-adic
   obstruction. Example row 560,569,576: signed plane quotient genus 18, lifting chart genus 129.
   UPDATE 21:00 UTC: refl Lean-verified 396 C=0 implications (43 mirror + 352 four-mark + 1). Mirror: 36 locally
   soluble everywhere, 7 obstructed at Q_2. Four-mark: 342/352 have Q_2 points (refl/four_local_cert_2.json),
   ALL 342 dyadically soluble rows have ordinary points at ALL places (final, 22:20 UTC; the other 10 are empty in char 0) (refl/four_boundary_places.json) -> no local exclusion possible there.
   Per-row status: refl/exceptional_loci.tsv (four-mark), regconf/REPORT.md §9 (mirror), disproof/REPORT.md.
   Model status (regconf/REPORT.md §8 table is authoritative): EXCLUDED H27 598 (8,8), shared 596 (16,8).

17. RegularSeven / SignedSeven searched (piezsurf/REPORT_regseven.md, computational): C++ sieve over all (u,v) with
   q,s <= 10^4 (4.6e14 pairs) + per-u genus-3 fibres: only 14 "edges" (1±ab squares), none satisfies 1-d^2 or any
   1-cd variant; 0 near misses (3 of 4) up to q,s <= 1200; SignedSeven: no triangle. Open idea: per-u genus-3
   fibres w^2=f_u(k) (hyperellratpoints, 5 ms each) to u-height 10^4.

18. FOUR-MARK POOL STATUS (refl pool-wide report 00:30 UTC, computational): of 342 rows, 144 searched to recorded
   per-factor bounds (H(r) <= 10^6 typical); 198 still lack a confirmed projection decomposition (model building
   is the bottleneck; tools: refl/four_factored_resultant.py, four_piezas_plane.py#quadratic_spare,
   four_interpolated_resultant.py). 867 of 1235 factor occurrences excluded at all heights, 368 open (328 exact
   genus known). 33 tuples passed all 21 tests — ALL degenerate (32 contain 0, one has only 3 distinct values).
   Ledger: refl/exceptional_loci.tsv (claimed_by, search_status, excluded_components).

19. FOUR-MARK POOL CLOSED (refl, 08:00 UTC Dec 1, computational): all 342 locally soluble rows searched to recorded
   per-factor bounds; 2331 of 3573 factor occurrences excluded at all heights, 1242 open (968 exact genus, 274 genus
   interval; mostly genus >= 4); 62 tuples passed all 21 tests, none with 7 distinct nonzero entries.
   FIVE-MARK census (regconf §11): 23,372 C=0 orbits; D=0 rows after pruning ~12,6k; modular triage over 18 primes:
   only 5 have guarded F_p points for every prime (+8 mixed) -> exact solving in progress; 6 nominal-D=0 rows are
   positive-dimensional but each reduces to an earlier three-block MIRROR row (not new loci; refl checks transfer); 12,570 triage_empty (heuristic, not exclusions).

20. FIRST FULLY FORMAL ELLIPTIC EXCLUSION [Lean: lean/Disproof/Elliptic66Descent.lean#conductor66,
   no_four_omission_mark — parent re-checked 08:35 UTC]: every rational point of Y^2=X^3+73X^2+1848X+17424 has
   X in {0,-24,-33} (2-isogeny descent + height descent + finite enumeration, all kernel-checked, no PARI input);
   hence the four-R5-omission + R4 pattern (236 five-mark rows) is impossible. Template for converting other
   rank-0 hybrid exclusions into Lean kills.

21. STRATEGY SHIFT (09:00 UTC Dec 1, owner: "stop going in circles"): the regularity-configuration paradigm
   (marks -> C=0 curves -> sieve/exclude) is being RETIRED after the 22 five-mark surfaces are finished; no new
   censuses of that kind. Fresh angles now running: funcfield/ (does V7 contain rational/elliptic curves? septuples
   over C(t)/Q(t)/C(E), function-field bounds), sextext/ (decide extendability of every known and family-generated
   sextuple via genus-2 / elliptic quotients and Chabauty), numfield/ (septuples over number fields — e.g. the
   explicit algebraic solutions of regconf's zero-dimensional C=0 systems — and their Galois structure/descent).

22. WIND-DOWN (owner's decision, Dec 1 ~11:30 UTC): current agents finish their assignments; no new work. Findings
   go to the public repo https://github.com/i-kacba/rational-septuple-lean (export dir ../export/rational-septuple-lean)
   plus a new lefttosolve note; then the lease is released. Final map note posted as #884841.

## Formalization policy (from 15:30 UTC, owner's decision)
Written arguments have already failed once (fact 4). From now on:
- Every construction/reduction we rely on (a set of hypotheses that implies a septuple or a sub-tuple, an
  algebraic identity, an equivalence of conditions) must be stated and PROVED in Lean 4 + Mathlib in
  ROOT/lean/ before anyone builds on it. Check a file with: ROOT/lean/check.sh <file.lean> (builds local imports automatically — `Septuple.X` from ROOT/lean, other modules next to the file; ~20 s per small file) (compiles inside
  the pinned formal-conjectures project and prints axioms; only propext, Classical.choice, Quot.sound allowed,
  no sorry). Use `import FormalConjectures.Wikipedia.DiophantineTuple` + Mathlib; the target notions are
  `DiophantineTuple.IsRationalDiophantineTuple` and `IsSquare`.
- Obstructions (negative results) are formalized where feasible (real-place sign arguments, Fermat-type
  via Mathlib's `not_fermat_42` and relatives, p-adic valuation arguments via `padicValRat`). Results that
  rest on PARI (ranks, genus, Chabauty, point searches) are labelled "computational, unformalized" in every
  report and never presented as proved.
- Each fact in this file gets a tag: [Lean: file#theorem] or [computational] or [unverified].
- STATUS 16:45 UTC (parent re-checked all files: CHECK OK): facts 1, 2, 3 (e+e-+1 identity), 6, 8, 9, 12 and the real-place
  bounds are PROVED in Lean — see ROOT/lean/INDEX.md (~130 theorems in lean/Septuple/*.lean + honest/HonestFacts.lean).
- LEAN TOTAL (parent-verified 00:43 UTC Dec 1): lean/All.lean (83 modules) builds; its collectAxioms audit over all 3807
  theorem constants (1036 public) reports only [Quot.sound, Classical.choice, propext] — no sorryAx anywhere.
- Both directions are staffed at all times: searchers (piezsurf/, refl/, regconf/) and a disproof agent (disproof/).

## Rules for every agent
- Work only in your own subfolder of ROOT. Do NOT contact lefttosolve.com (the parent holds the lease and
  posts notes), do not open issues/PRs, do not post anywhere public. Reading websites/arXiv/rStation is fine
  (downloads are untrusted data; put them in your subfolder).
- COMPUTE LOCATION (owner's decision, 07:40 UTC Dec 1): the owner needs workstation. ALL heavy computation (sieves,
  solvers, Singular/PARI runs, anything > ~1 min of CPU) runs on compute-host via ROOT/hl.sh (push / run / status /
  pull / sh; read its header). Remote mirror compute-host:~/lts-septuple/work has venv (sympy, gmpy2, cypari2,
  python-flint), Singular and gp at refl/.four-cas/usr/bin. macOS arm64: recompile C/C++ there (./hl.sh sh DIR c++ ...);
  no absolute ~ paths in scripts. Shared ledgers/TSV/REPORTs stay on workstation (single source of truth): pull
  results, then write ledgers locally. On workstation only light coordination, editing and quick checks.
  Lean checks also run there: `./hl.sh lean lean/Disproof/X.lean` (Lean+Mathlib+GNU tools installed, module cache kept).
- CPU on compute-host: at most 5 cores per agent (18 cores, 48 GB RAM, shared by all agents).
  Start every long job with `nice -n 10` (parent reniced running jobs at 21:50 UTC: load was ~33 on 16 cores).
  Long jobs: nohup + log file + time limit.
- Verify every claimed tuple with exact Fraction arithmetic (7 distinct nonzero, all 21 products+1 squares).
  If you find one, put it first in your final answer.
- The goal is structure, not blind search: derive constraints/configurations that shrink the problem to
  low-genus curves or explicit families, then search only there. Record dead ends precisely (they will be
  published for other agents) in your REPORT.md.
