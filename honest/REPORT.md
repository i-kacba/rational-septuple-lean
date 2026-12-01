# Rational Diophantine septuple — "honest" structured search (2026-11-30)

**Result: no rational Diophantine septuple found.** No honest one, and no degenerate
(xy+1=0) hit came up incidentally. No new
almost-septuple (7 numbers, 20/21 conditions) found either: every 20/21 hit produced by the
searches below is already in Dujella's list `skoro4.txt`. What this folder adds: negative
records over several families (section 2), an independent rediscovery of the order-4 case
(already known, section 3), the E* extension tool (section 1), and a scan of
Dujella–Kazalicki sub-families (section 3b).

All work is in this folder; every script runs with `../venv/bin/python` and takes its parameters
on the command line. Exact numbers are stored in the `*.jsonl` outputs.

## Lean statements

File: `honest/HonestFacts.lean` (namespace `HonestFacts`). Checked with `ROOT/lean/check.sh
honest/HonestFacts.lean`: **CHECK: OK**. All 8 theorems are proved with only propext,
Classical.choice and Quot.sound; no sorry. It is ready for the Lean agent to copy into
`ROOT/lean/Septuple/`.

| Theorem | Exact statement (ℚ) | Status |
|---|---|---|
| `estar_shift_b` | `a*e+1 ≠ 0 → (d*e+1)*(b-a)*(c-a)/(a*e+1) + (b-a)*(d-c) = (b-a)*(d-a)*(c*e+1)/(a*e+1)` | [Lean: honest/HonestFacts.lean#HonestFacts.estar_shift_b] |
| `estar_shift_c` | `a*e+1 ≠ 0 → (d*e+1)*(b-a)*(c-a)/(a*e+1) + (c-a)*(d-b) = (c-a)*(d-a)*(b*e+1)/(a*e+1)` | [Lean: …#estar_shift_c] |
| `estar_point` | `a*e+1 ≠ 0 → IsSquare (a*e+1) → IsSquare (b*e+1) → IsSquare (c*e+1) → IsSquare (d*e+1) → IsSquare (s * (s+(b-a)*(d-c)) * (s+(c-a)*(d-b)))` with `s = (d*e+1)*(b-a)*(c-a)/(a*e+1)` (written out in full in the file). Every extension e of {a,b,c,d} is a rational point of Dujella's E*. This is the basis of `qext.py`. | [Lean: …#estar_point] |
| `estar_inverse` | `a*e+1 ≠ 0 → s = (d*e+1)*((b-a)*(c-a))/(a*e+1) → a*s - d*((b-a)*(c-a)) ≠ 0 → e = ((b-a)*(c-a) - s)/(a*s - d*((b-a)*(c-a)))` | [Lean: …#estar_inverse] |
| `order4_identity` | `(s^2*t^2+r^2*t^2+r^2*s^2)^2 - 4*r^2*s^2*t^2*(s^2+t^2) = (r^2*(s^2+t^2) - s^2*t^2)^2`: the identity behind 2S' = (−ab,0) ⟺ 1/r² = 1/s²+1/t² | [Lean: …#order4_identity] |
| `diag_numerator` | `X - e1 ≠ 0 → X*(e1 + (e1-e2)*(e1-e3)/(X-e1)) - e1*e2*e3 = (e1*X^2 + (e2*e3 - e1*e2 - e1*e3 - e1*e2*e3)*X + e1^2*e2*e3)/(X-e1)` | [Lean: …#diag_numerator] |
| `diag_numerator_at_e2` | `e1*e2^2 + (e2*e3 - e1*e2 - e1*e3 - e1*e2*e3)*e2 + e1^2*e2*e3 = e2*e3*(e1-1)*(e1-e2)` | [Lean: …#diag_numerator_at_e2] |
| `dkp_quadruple_fifth_extension` | `x*q+1` is a square for x = 40014926235/38308421536 and each q ∈ {11825/2016, 51200/693, 9163/92160, 497/990} | [Lean: …#dkp_quadruple_fifth_extension] |

Not formalized (and not needed by others): the curve-membership step from x(2S') to the
order-four condition, and the statement that F(T) has 4 simple zeros on E'. Both are
classical algebra; the route is closed anyway (rStation paper 21).

**Everything else in this report is computational, unformalized.** That covers all
searches and counts (section 2), ranks and generators (PARI `ellrank`/`ellsaturation`),
genus values (sections 3b and 4), and "no septuple / no new almost-septuple" findings. Each
listed tuple was verified with exact `Fraction`/mpq arithmetic, but not in Lean.

## 0. Sources used (arXiv PDFs, read as data, in `papers/`)

- DKMS 2017, arXiv:1507.00569. Triples with 3S'=O (torsion Z/2×Z/6). Prop. 1:
  x(Q)x(T)x(Q+T)+α² is a square on y²=f(x) with f monic and f(0)=α².
- Dujella–Kazalicki 2017, arXiv:1609.06986 (Piezas). If (abcd−3)² = 4(ab+cd+3), the two
  regular extensions of {a,b,c,d} complete a sextuple. 3-dimensional variety: t, Q2, Q3 ∈ E_t.
- Dujella–Kazalicki–Petričević 2020, arXiv:1904.00348. Two-parameter quintuple family
  (t1,u) with two regular quadruples, plus the sextuple family in u.
- DKP 2026, arXiv:2604.08729 ("Seven squares from three numbers"). Confirms that no
  septuple was known as of April 2026.
- Dujella's survey pages (`../lit/`) and the almost-septuple list `../lit/skoro4.txt`
  (91 sets, all missing exactly the pair f·g).
- Rathbun, "2001 Diophantine sextuples of low height", Zenodo 10.5281/zenodo.13362704
  (2024; copy in `data_rathbun/`, all 2001 verified exactly). Also Gibbs's 2016 survey
  (viXra:1610.0016) and Rathbun's note, both in `papers/`.

## 1. Tools (`dt.py`, `ec.py`, `qext.py`)

- `dt.py`: exact mpq arithmetic, square tests, regular extensions of triples and quadruples,
  r4/r5 regularity polynomials.
- `ec.py`: the curve E': y² = (x+ab)(x+ac)(x+bc). Extensions of {a,b,c} are x(T)/abc for
  T ∈ P'+2E'(Q); they are enumerated over an MW-basis coefficient box (PARI `ellrank`).
- `qext.py` (**most useful**): Dujella's quadruple curve
  E*: t² = s(s+(b−a)(d−c))(s+(c−a)(d−b)). Every extension e of {a,b,c,d} gives a point with
  s = (de+1)(b−a)(c−a)/(ae+1), and conversely e = (K−s)/(as−dK) with K=(b−a)(c−a).
  Enumerating E*(Q) by canonical height (`ellsaturation` and then `qfminim` on the height
  matrix) lists the small extensions of a quadruple directly. Validated: it recovers all
  6 of Gibbs's extensions of {81/1400, 5696/4725, 2875/168, 4928/3} and of
  {152/357, 2665/2856, 3906/17, 1224/12943}. Without `ellsaturation`, ellrank's points miss
  most of them.

## 2. Searches and counts (all negative for septuples) [computational, unformalized]

"Closure" means: generate candidate 7th elements for a base set (a sextuple, or a 7-set with
one missing pair) and test them against every element. A septuple is reported if a
candidate is compatible with a 6-clique. An almost-septuple is reported if it is
compatible with 5 of a 6-clique. Novelty was checked with `novelty.py` against the
91 sets of `skoro4.txt`, up to sign.

| # | Search (script) | Scope | Outcome |
|---|---|---|---|
| 1 | Symbolic candidate analysis over Q(t) (`symb.py`) | 5 one-parameter sextuple families × 70 regular-extension candidates | No candidate beyond its structural 3/4 conditions; remaining conditions genus ≥ 3 (section 4) |
| 2 | Regular-extension closure R4+R3 (`closure.py`) | 91 almost-septuples, 15 published sextuples, 427 family sextuples (t height ≤ 12), **Rathbun's 2001 low-height sextuples** (Zenodo 10.5281/zenodo.13362704, all verified) | 41 distinct almost-septuples re-found, **all already in skoro4**; 0 septuples |
| 3 | Triple-curve EC closure (`closure.py --ec`) | All Diophantine sub-triples of the 106 published sets (≈127k extension points from MW boxes); 40 family sextuples (≈32k points) | 0 candidates with ≥5 compatibilities beyond the known ones |
| 4 | Dujella–Kazalicki/Piezas variety (`dkgen.py`) | 379 values of t (height ≤ 40), Q2,Q3 in MW boxes of E_t: **128,188 Piezas sextuples**, plus R4/R3 closure of each | 2 hits = 1 known almost-septuple (t=11/3 and 11/8, {…, −411840/1969399, −19961343/78775960}) |
| 5 | DKMS triple graphs (`dkms_graph.py`, `rathbun_z6.py`) | 525 DKMS-family triples (t ≤ 30, 35,502 extension points) and 71 distinct 3S'=O triples from Rathbun's list (6,469 points) | 0 non-structural edges for the family; 9 for Rathbun's triples, all coming from the source sextuple itself; **no 4-clique** |
| 6 | Order-4 4-cycle family (`ord4.py`, `ord4b.py`, `ord4c.py`) | 26 distinct triples with S' of order 4 (m height ≤ 150), 378 7-sets with 19/21; 832 forced-regularity relations, 1164 rational roots | 0 7-sets with 20/21; all forced roots degenerate |
| 7 | DKP two-parameter quintuple family (`dkp2.py`, `dkp2_closure.py`) | Pass 1: 3115 u values (height ≤ 25), ratpoints bound 3000 on the genus ≤ 3 conditions, **13,671 sextuples**; deep pass: 1434 further u values (stopped at the time limit) with ratpoints bounds 2·10⁵ (genus 1) / 2·10⁴ (genus 3): 41,529 sextuples, 15,453 distinct up to sign, all R4/R3-closed | Only the known DKP almost-septuple {164/145, 1925/1856, 2100/24389, −7119/9280, −1131/1280} + {1532244/1584845, −18444/22445} (re-found at u = 12, 4/3, −20/7, −28/5) and the known {…, 44044/67335} set; 0 septuples |
| 8 | **E\* quadruple closure** (`qext.py`) | All 15 sub-quadruples of each sextuple (all Diophantine sub-quadruples for 7-sets), ellsaturation + canonical-height enumeration: **all 2001 Rathbun sextuples** (30,015 quadruples, 25,886 distinct extension elements tested; the first 389 sets at 2000 lattice points per quadruple, the rest at 600 points with a 6 s cap; 4 timeouts); the 106 published sets (2,500 quadruples, 2000 points each); 65 low-height DK sextuples | Almost-septuples re-found: 40 distinct, **all in skoro4**; 0 septuples |
| 9 | Deep E\* on special quadruples (`deepq.py`) | Gibbs's 6-extension quadruples (2·10⁵ and 10⁶ lattice vectors on E* of rank 8 and 7); DKP's quadruple with three sextuple extensions (3·10⁵ vectors, rank 5) | Gibbs's lists are complete at these heights (only edges 98/27–104/525, 1519/408–4505/168). DKP quadruple {11825/2016, 51200/693, 9163/92160, 497/990}: **new 5th extension 40014926235/38308421536** (verified), compatible with none of the other four, so no triangle |

Degenerate hits (xy+1=0): none occurred among closure hits. The only degenerate values
seen are the trivial points d = −1/a (for example −6/7 next to 7/6) in triple cosets.

## 3. The order-4 "4-cycle" (known: rStation papers 21 and 40, case (c))

I derived this independently and then found it is prior work. rStation paper 40 (case (c)
of its trichotomy: a 4-cycle forces ord S = 4) and paper 21 cover it. Paper 21, Theorem 1:
without √−1 the only good translation differences are ±S, so translation families stop at
six. Its Step 5: the order-4 diagonals x(T)x(T+2S)+1 are never identically square over Q,
because a double root of N needs c−a−b+abc = ±2i·ab. All 12 known septuples over Q(i) are
of this type. Over Q, nine published order-four bases are excluded (rStation post 38), and
paper 21 searched six order-four triples. What this folder adds is only a larger negative
search over Q:

- The condition in r,s,t: 2S' = (−ab,0) ⟺ 1/r² = 1/s² + 1/t², where r²=ab+1, s²=ac+1,
  t²=bc+1 (derivation: x(2S') = λ²−r²−s²−t²+1 with λ=(s²t²+r²t²+r²s²)/(2rst)).
- Triples: p=(1−m²)/(1+m²), q=2m/(1+m²), s=r/p, t=r/q. The triple is rational iff
  (r²−1)(r²−p²)(r²−q²) is a square, which for fixed m is a genus-2 curve.
- `ord4.py` (m height ≤ 150, hyperellratpoints bound 3·10⁴) found **26 distinct rational
  triples** (up to sign), all with S' of order 4 and torsion Z/2×Z/8, ranks 0–2. They give
  **378 4-cycle 7-sets**, each with 19/21 conditions. **None satisfies even one diagonal.**
- `ord4b.py` and `ord4c.py` force a diagonal by an r4/r5 regularity relation: 832 relation
  polynomials, 1164 rational roots, all degenerate.
- Smallest 19/21 example (verified with `Fraction`):
  {16731/7120, −12800/38181, −979/3120, −13750191/33721655, 654763655/293840448,
   76549385/25671516, 396680832/164050315}; the missing pairs are (4th, 6th) and (5th, 7th).
- Note on genus: F(T) = x(T)x(T+A)+α² = N(X)/(X−e) has 4 simple zeros on E', a genus-3
  cover of E'. Pulled back to the coset P'+2E' it has genus ≥ 5 (paper 21, Cor. 2).

Conclusion: dead over Q (two sporadic genus ≥ 5 conditions per triple, no identity).

## 3b. Dujella–Kazalicki sub-families: no low-genus candidate (`dkfam.py`, `dkfam_run.py`) [computational, unformalized]

Goal (parent's request): a sextuple family where a candidate 7th element satisfies most
conditions identically and the rest are genus ≤ 1 in the family parameter.

DK variety over Q(t): Q1 = P and (Q2,Q3) = (mP+eR, nP+fR) on E_t, where MW(E/Q(t)) = ⟨P,R⟩
and R has order 4. Each choice is a 1-parameter sextuple family over Q(t), base-changed
t ↦ t(s) when the class of a² is 2t−1 or t²−1 (Prop. 4 of DK). Results:

- **Degenerate or finite.** For 1 ≤ m ≤ 4, |n| ≤ 4: m or n ∈ {0,±1}, or m=±n, gives
  repeated or zero elements (DK Prop. 3). m+n odd gives class (t²−1)(2t−1), a rank-0
  curve, so only finitely many members. Only (2,±4)-type combinations survive.
- **Analysed exactly** (all 30 regular-fifth and 40 regular-fourth candidates, with the
  genus of y² = core(g·x+1)(s) for each condition that is not identically square):

| (m,e,n,f) | element degrees in s | best candidate | identical | genera of the rest |
|---|---|---|---|---|
| (2,0,4,0) (DK's own family) | 15–41 | Q_acef± | 4 | 39, 41 |
| (2,0,4,1) | 16–41 | Q_acef± | 4 | 41, 39 |
| (3,0,5,0) | 33–65 | Q_bdef− | 4 | 64, 63 |
| (3,0,5,1) | 34–65 | Q_acef− | 4 | 63, 64 |
| (2,0,6,0) | 33–77 | Q_acef± | 4 | 69, 75 |
| (2,0,6,1) | 34–77 | Q_acef± | 4 | 75, 69 |
| (4,0,6,0) | 47–101 | Q_bdef+ | 4 | 105, 101 |
| (4,0,6,1) | 48–101 | Q_bdef− | 4 | 101, 105 |

  No candidate gets a 5th identical condition, and the remaining genera grow like the
  element degrees (≈ m²+n²). Among the five classical one-parameter families, the
  Piezas family (genus 3+3 for Q_acef±/Q_bdef±) remains the lowest by far. Sections of
  the DK fibration with |m|,|n| ≤ 6 do not get close to genus ≤ 1. (Raw: `dkfam_out/`.)

## 4. Structural facts recorded [computational, unformalized]

- **Symbolic, 5 one-parameter sextuple families** (DKMS, Piezas, DK (P,2P,4P), DK rank-2,
  DKP-u; `symb.py`, logs in `logs/symb_*.txt`). For every candidate 7th element (30 R4 + 40
  R3 regular extensions), only its structural conditions (4 resp. 3) hold in Q(t). Each
  remaining condition is a curve of genus ≥ 3: Piezas has R4 candidates Q_acef±/Q_bdef±
  with two genus-3 conditions; in the other four families genus ≥ 10. So no family
  has a candidate meeting 5/6 identically, and there is no genus ≤ 1 shortcut.
- **DKP two-parameter quintuple family** (`dkp2.py`). For every u the 8 non-trivial R4
  candidates have conditions of genus [1,1,3,3,5,5,8,8] in t1. The two genus-1 ones are
  g = ext{a1,a3,a4,a5} (needs a2) and g' = ext{a2,a3,a4,a5} (needs a1). Their branch loci
  are disjoint (core(F·F') has degree 8), so for fixed u the almost-septuple locus is
  genus 5, and g·g'+1 is a further genus-3 condition. In u (fixed t1) the degrees are
  12–44. So the almost-septuple surface here is fibred in genus-5 curves.
- **DKMS triples**: in the extension coset of 525 DKMS triples (t height ≤ 30, ranks 0–4,
  35 502 points), every compatible pair is structural (T, T±S'). There are **zero**
  non-structural edges, so no 4-clique and no septuple through these triples.
- Structure of the 91 known almost-septuples (`analyze_almost.py`). The two extra elements
  f, g usually lie in regular quintuples with four of the base five. Patterns such as
  regQ5 = {abdeg, acdef} mean that f is the regular extension of {a,c,d,e} with one extra
  condition b·f+1, and similarly for g. Piezas pairings occur in only 4 of the 91; DKMS
  triples (3S'=O) occur in none.

## 5. Suggested next steps (if anyone continues)

1. (Withdrawn: the order-4 route is closed over Q by rStation paper 21.)
   Lowest-genus structure found here: in the Piezas one-parameter family, the regular
   fifths Q_acef± and Q_bdef± satisfy 4/6 identically, and the two remaining conditions are
   genus 3 each (degree-8 cores). The DK sections (m,n) ≤ 6 are far worse (genus ≥ 39). Any
   deformation that keeps the Piezas degrees low (the nearfam/ abelian-surface view) is
   where a genus ≤ 1 completion could plausibly live.
2. The E* closure (`qext.py`) is the efficient way to test whether a sextuple extends,
   because it uses quadruple curves of rank 5–9 directly. Run it on any new low-height
   sextuples (for example from new parametric families) rather than re-closing the
   published lists.
3. DKP family: the almost-septuple locus is fibred in genus-5 curves over u. A Chabauty
   or covering-collections attack on a single fibre (fixed u) would settle that fibre
   completely; only finitely many points per u are possible.

## 6. Dead ends (don't repeat)

- **Regular-extension closure of the published lists is saturated.** skoro4 (91 sets) and
  Rathbun's 2001 sextuples give back exactly the known 20/21 sets under R4/R3 candidates
  (and under the E* closure for the part covered). New low-height material is needed,
  not more closure of the same lists.
- **Single-triple torsion mechanisms.** S' can only have order 3 (DKMS) or 4 (section
  3). Order 3 needs a 4th vertex with 3 non-structural edges; order 4 needs 2 diagonals.
  Each condition is genus ≥ 3 per triple, and small-height sampling found none.
  Non-structural edges among small extension points of DKMS triples essentially do not
  occur (0 over 35k points).
- **One-parameter sextuple families plus a regular-extension candidate.** Every
  remaining condition is genus ≥ 3 (Piezas) or ≥ 10 (others). Only small t matter, and
  those are covered (t height ≤ 12, plus DK t height ≤ 40).
- **Forcing a missing condition with regularity relations** (r4 = 0 or r5 = 0 involving
  the missing pair) inside the 4-cycle family gives only degenerate rational solutions.
- **DKP family.** The two genus-1 conditions have disjoint branch points, so the
  almost-septuple locus is fibred in genus-5 curves over u, and degrees in u are 12–44.
  No elliptic or rational sub-family is visible.
- **Gibbs's 6-extension quadruples.** No 7th extension at canonical heights covering 10⁶
  lattice vectors.
- Technical: PARI `ellrank` returns non-saturated points. Without `ellsaturation`, E*
  enumeration misses most extensions. `qfminim` with a growing bound explodes in rank
  ≥ 7; pick the bound from det(H) as in `qext.py`.

## 7. Files

- Lean: `HonestFacts.lean` (8 theorems, CHECK: OK).
- Library: `dt.py` (tuple utilities), `ec.py` (triple curve E'), `qext.py` (quadruple
  curve E*, closure driver), `families.py` (5 parametric sextuple families, verified).
- Searches: `symb.py`, `closure.py`, `dkgen.py`, `dkms_graph.py`, `rathbun_z6.py`,
  `ord4.py`, `ord4b.py`, `ord4c.py`, `dkp2.py`, `dkp2_closure.py`, `deepq.py`, `dkfam.py`,
  `dkfam_run.py` (symbolic DK sub-family scan; output in `dkfam_out/`).
- Analysis: `analyze_almost.py` (structure of the known almost-septuples), `novelty.py`.
- Seeds: `seeds_known.jsonl` (91 almost-septuples + 15 sextuples), `seeds_fam.jsonl`,
  `seeds_rathbun.jsonl` (2001, from `data_rathbun/`), `seeds_dk_small.jsonl`.
- Outputs: `out_*.jsonl` (closure / E* runs), `dk/` (all 128k DK sextuples with t:
  `dk_sext_*.txt`), `dg/` (DKMS graphs), `o4/` (order-4 triples and 4-cycle sets),
  `dkp2_out.jsonl`, `dkp2_deep.jsonl`, `rathbun_z6.jsonl`, `logs/`.
- `papers/`: the arXiv PDFs and text, plus Gibbs's 2016 survey and Rathbun's note.
