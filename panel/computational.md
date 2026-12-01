# Computational strategist: where a septuple could be, and what compute is worth

Panelist perspective: protect against wasted compute and wishful searching. Every number below is
**computational / heuristic, unformalized**. The scripts are in `panel/comp/`, and every figure can be reproduced
from them (§8). "Height" means max |numerator|, denominator over the tuple, as in rStation paper 9.

## 0. Bottom line

1. **A brute-force search cannot be expected to find a septuple.** Four independent estimates agree:
   - extrapolating the census growth laws (§1);
   - converting near-septuples, after calibrating the "last condition" model on 11k structural candidates (§2);
   - the 7th-element rate per known sextuple (§2.4);
   - where points actually sit on the curves we searched (§3).

   Each gives **≈ 0.01–0.3 expected septuples of height ≤ 10⁶ in total**. That is mostly in regions nobody has
   searched completely, and every search we can run in a day reaches only a fraction of them. If septuples follow the
   trend of m ≤ 6, the first one sits at height **~10⁷ (optimistic) to ≥ 10¹⁷**.
2. **Depth is wasted; breadth at small height is the only search currency.** The refl four-mark sweeps (271 fibres)
   and regconf's 13+2 double-Piezas models were searched in boxes up to 10⁵–10⁶ and found 428 rational points. Every
   one has coordinate height ≤ 11. The random-model tail beyond the searched height H₀ on a genus-g curve is about
   H₀^(2−g): below 10⁻²⁰ for every open model.
3. **The data single out a profile.** If a septuple exists in a structured family, the near-septuple data point to:
   - mixed signs;
   - 2–3 regular quintuples and 1–3 regular quadruples;
   - every triple curve with torsion Z/2×Z/2 (no DKMS 3-torsion, no order-4 torsion);
   - **no xy = −1 pair**.

   A zero pair suppresses extension by about 150× at small height: 89% of the zero-pair quadruples below height 100
   have no fifth element, against 0.6% of the others. 0 of 100 near-septuples contain one.
4. **Stop:**
   - every height extension of a fixed curve or fixed fibre beyond ~10⁴ (regconf §8, refl four-mark, the 10⁵–10⁶
     band job now running);
   - RegularSeven / SignedSeven: height exponent α = −20, so its points can only be tiny, and those have been
     searched;
   - the degenerate (zero-pair) sector as a search target;
   - family generation plus regular closure (Piezas, DKP, DKMS). That yields about 2·10⁻⁹ septuples per generated
     sextuple.

   §6 has the full ledger.
5. **If cores must be spent on the search side**, the best ticket is **an all-sign, triple-based extension census in
   the 10⁴–10⁶ window** (Top 1). It is still only about 1–8% (central ~3%) to find a septuple per run, but it is the one search that
   also produces the data needed to sharpen these numbers. All other compute is better spent on structure detection
   (Top 2) and on certifying exclusions where the residual septuple mass is largest (Top 3).

## 1. Growth of m-tuple counts with height, and the septuple extrapolation

**Data.** I used two sources:
- rStation paper 9, Table 1: a complete all-sign census of pairs through sextuples below height 2000, which matches
  Gibbs's positive counts to 1500;
- for sextuples above 2000, the union of Rathbun's 2001-row Zenodo table and paper 9's 77-row Table 2: 2010 distinct
  classes up to sign.

Paper 9 found only 9 of its 77 sextuples missing from Rathbun, the lowest at height 2760. So the union is close to
complete up to about 10⁴.

| m | N_m(<2000), all signs | local exponent d log N / d log T (500→2000) | fitted α_m |
|---|---:|---|---:|
| 2 | 150,180,957 | 2.38, 2.33, 2.34 | 2.36 |
| 3 | 40,063,784 | 2.31, 2.23, 2.22 | 2.27 |
| 4 | 2,089,849 | 2.11, 2.06, 1.98 | 2.07 |
| 5 | 15,780 | 1.93, 1.85, 1.75 | 1.88 |
| 6 | 16 (= 8 up to sign) | union, up to sign: 8 / 31 / 74 below 2·10³ / 5·10³ / 10⁴ | **1.46** (2·10³–10⁴) |

Above 10⁴ the union's local α₆ collapses to 0.86 → 0.61 → 0.55. That is incompleteness, not the true law. If α₆ ≈ 1.4
held, the union would hold only **~20% of the sextuples below 10⁵ and ~2–10% below 10⁶** (the low end for α₆ = 1.4, the
high end if α₆ drifts down to 1.0). This matters for §2.

**Ladder extrapolation.** The values of log₁₀ N_m(2000) are 8.18, 7.60, 6.32, 4.20, 1.20. The drops between levels
are 0.57, 1.28, 2.12, 2.99, with second differences 0.71, 0.84, 0.87. The next drop is therefore 3.70–3.87, giving
**N₇(2000) ≈ 1.1–1.6·10⁻³ up to sign**. The paper-9 census found no septuple below 2000, which is consistent. The
exponents fall by 0.09, 0.20, 0.19 and 0.5 per level, and fall further with T at fixed m. So α₇ is somewhere in
[0, 0.8], and it is ≤ 0 if X₇ behaves like a variety of general type with no special subvarieties.

| α₇ | N₇(<10⁴) | N₇(<10⁶) | height where N₇ = 1 |
|---:|---:|---:|---:|
| 0.8 | 0.004–0.006 | 0.16–0.23 | 6·10⁶–1·10⁷ |
| 0.6 | 0.003–0.004 | 0.05–0.07 | 9·10⁷–2·10⁸ |
| 0.4 | 0.002–0.003 | 0.01–0.02 | 2–5·10¹⁰ |
| 0.2 | 0.002 | 0.004–0.006 | 2·10¹⁷–10¹⁸ |
| ≤ 0 | ≤ 0.002 | ≤ 0.002 | never: the total expectation is ~10⁻³ |

**Cost of exhaustive enumeration.** Paper 9 needed 3 core-hours for T = 2000, and the cost grows like the pair count,
T^2.36. Memory grows the same way: 1.5·10⁸ pairs at 2000 becomes ~2·10⁹ at 6000 and ~7·10⁹ at 10⁴.
- T = 6000: ~40 core-hours. Expected septuple gain ~10⁻³.
- T = 10⁴: ~130 core-hours, plus about 100 GB of adjacency. Expected gain ~2·10⁻³.

**Verdict: a census extension is not a septuple search.** Its value is only a cleaner α₆ and a "no septuple below X"
statement.

## 2. Converting near misses: a calibrated "last condition" model

### 2.1 Calibration experiment (new)

The random model says a candidate that already satisfies all structural conditions passes one more condition
v = N/D (D a square) with probability about 1/(2√N). I tested this on an **unbiased** population: every quadruple
and quintuple of height < T (all signs, complete enumeration by paper 9's Lemma 4). It reproduces paper 9's counts
exactly: 5,710,943 pairs, 59,611 quadruple and 591 quintuple sign classes below 500, the same at 300, and 1401
quadruples below 100.
- At level 4 the candidates are the regular fourths of every sub-triple, against the remaining element.
- At level 5 they are the regular fifths of every sub-quadruple, against the remaining element.

| population | candidates with D = □, v > 0 | predicted Σ 1/(2√N) | observed passes | ratio |
|---|---:|---:|---:|---:|
| level 4→5, T < 150 | 11,251 | 97.8 | 503 | 5.1 |
| level 4→5, T < 300 | 59,884 | 321.4 | 2,080 | 6.5 |
| level 5→6, T < 150 | 203 | 0.2 | 0 | – |
| level 5→6, T < 300 | 1,014 | 0.8 | 1 | ~1 |
| two regular fifths of one quadruple, e₊e₋+1 (14/15 → 15/15), T < 300 | 2,728 | 0.1 | 10 | **~100** |
| level 4→5, T < 500 | 189,557 | 698.2 | 5,376 | 7.7 |
| level 5→6, T < 500 | 3,209 | 2.0 | 7 | 3.5 |
| two regular fifths of one quadruple, T < 500 | 8,695 | 0.2 | 17 | **~85** |

Boost by log₁₀ N at T < 300, level 4:

| log₁₀ N | 0–1 | 1–2 | 2–3 | 3–4 | 4–5 | 5–6 | 6–7 | 7–8 |
|---|---|---|---|---|---|---|---|---|
| boost | 2.4 | 3.4 | 6.1 | 8.0 | 12.6 | 11.7 | 8.7 | (1 event) |

So regular fourths carry a real structural boost of up to ~12×, presumably square factors forced by the regular
quadruple. At level 5, regular fifths carry a smaller boost: 7 observed against 2.0 predicted at T < 500, i.e. 3.5.

**Calibrated rule:** P(one more condition) ≈ κ/(2√N), with **κ between 1 and 10, central value 5**. Even κ = 10 does
not rescue candidates with N ≳ 10⁹.

**The closing-pair row is the important exception.** It is the exact analog of a near-septuple closing, one level
down. The closing condition e₊e₋+1 = G₄/(abcd−1)² holds about 100× more often than the model predicts, because a known
identity makes G₄ a square on a codimension-one locus: the Piezas/DKMS mechanism (CONTEXT fact 3). When such an
identity exists, it dominates everything, and it already shows up at height < 300 in a complete census.

No identity of that kind is known for the 21st condition. Gibbs (viXra:1609.0425) and DKMS Remark 5 argue none
exists. With κ = 500, the known near-septuples would carry ~0.7 expected septuples, and seeing 0 would have
probability ~0.5. So **the data cannot exclude a hidden septuple identity. They can only say it is not visible among
the 100 near-septuples.** This is why Top 2 (find or rule out a codimension-one closing locus) outranks every height
search.

### 2.2 The world's near-septuples, priced

`nearfam/census.json` holds 100 distinct 20/21 sets:
- 91 have a square denominator on the failing radicand;
- 7 are dead at the real place (negative value);
- the failing numerators run from 10^4.8 to 10^204, median 10^9.1.

Removing square parts by trial division to 10⁵ changes almost nothing: the mean square part is 10^1.2.

| height of the 20/21 set | sets | septuple mass Σ κ/(2√N), κ = 5 |
|---|---:|---:|
| 10⁴–10⁵ | 7 | 0.0075 |
| 10⁵–10⁶ | 21 | 0.0203 |
| 10⁶–10⁷ | 26 | 0.0061 |
| 10⁷–10⁸ | 13 | 0.0021 |
| ≥ 10⁸ | 33 | 0.0001 |
| **all** | 100 | **0.036** |

All the near-septuples ever found, by Gibbs, DKP, Dujella, Rathbun, rStation and us, were together "worth" about
0.04 septuples (0.007–0.07 for κ between 1 and 10), so seeing none is expected. **77% of that mass lies at heights 10⁴–10⁶, and near-septuples above
10⁸ are worth nothing.** If sextuples (and near-septuples, about 2% of sextuples) are 3–15× under-collected in
10⁴–10⁶ (§1), the missing mass there is **~0.05–0.4**. That is the single largest pot of sporadic expectation anyone
can reach. It is also the only reason for Top 1.

### 2.3 Production cost of near-septuples by family generation (honest/ runs 4 and 7)

- 128,188 Piezas sextuples plus closure gave 1 near-septuple, already known.
- 41,529 DKP sextuples gave 2, both known.

That is about 2·10⁻⁵ near-septuples per generated sextuple. At heights ≥ 10⁸, each near-septuple is worth ≤ 10⁻⁵.
**Yield ≈ 10⁻⁹–10⁻¹⁰ septuples per generated family sextuple: stop.**

### 2.4 Seventh elements of known sextuples

**Searched so far, with no 7th element found:**
- 77 sextuples certified to h ≤ 28061 (paper 9);
- 759 to h ≤ 2477 (paper 5);
- the 2001 Rathbun sextuples with shallow E\* boxes (honest/ run 8);
- 15 of 4388 proved non-extendable by genus-2 Chabauty (papers 15, 109).

**Two estimates of the rate per sextuple, r₆:**
- (a) Ladder: r₆(T) ≈ 7·N₇/N₆ ≈ 10⁻³ at T = 2000, falling like T^(α₇−α₆) ≈ T^(−0.7…−1.4). At the corpus median
  height (2·10⁶) that is ≈ 10⁻⁵–10⁻⁷.
- (b) Near-miss chain: about 2% of corpus sextuples have a 5/6 near miss (Rathbun: 37 joins over 2001 rows), times
  κ/(2√N) ≈ 10⁻⁴, giving about 2·10⁻⁶.

**The whole 4388-row corpus is worth ≈ 0.005–0.05 septuples.** More deep 7th-element sieves on high-height family
sextuples are worth ≤ 10⁻⁵ each. The smallest sextuples are already exhausted to astronomical heights.

## 3. Where rational points live on the curves we searched

**Empirical.** I took every point logged by the plane sweeps:
- refl four-mark fibres: 271 searched, boxes of 10⁵ and 10⁶, 10 points;
- regconf double-Piezas models: boxes of 10⁵, 3·10⁵ and 10⁶, 418 points.

**Coordinate heights:** 189 points at height 1, 112 at 2, 63 at 3, …, 18 at 9; the overall maximum is 11. Nothing
was found above height 11 in boxes up to 10⁶.

**Random model.** On a curve y² = f(x) of genus g with coefficient size C, the expected number of points with
H(x) ≥ H₀ is about C^(−1/2)·H₀^(2−g)/(g−2).

| object | H₀ searched | g | expected yield of going deeper |
|---|---|---|---|
| regconf §8 open models | 10⁶ | 14–26 | < 10⁻⁷⁰ |
| refl four-mark open factors | 10⁵–10⁶ | mostly ≥ 4 | < 10⁻¹⁰ |
| RegularSeven, all (u,v) with q,s ≤ 10⁴ | 10⁴ | surface, α = −20 | ~10⁻⁸⁰ |

The RegularSeven exponent comes from `regseven_degrees.py`: after the conic parametrizations, the residual square
classes have bidegrees (4,4), (4,4), (8,8), (8,8). Then α = 4 − 48/2 = −20, so its points can only be tiny.

**What a box can still detect** is a hidden low-genus curve, not sporadic points.
- A rational curve of degree k in the search coordinates has about H^(2/k) points in a box of height H. A box of
  10⁴ already shows ≥ 10 points for every k ≤ 4.
- An elliptic curve of rank r has only about (log H)^(r/2) points in the box, so deeper boxes barely help.

**Rule:** cap fixed-object searches at 10³–10⁴, then decide structure by geometry (genus, quotients, ranks), never
by a bigger box.

**Families.** Members are parametrized; the residual radicand has degree δ.
- Over P¹ (rational curve): the mass Σ H^(1−δ/2) is infinite iff δ ≤ 4, i.e. residual genus ≤ 1. Otherwise it is
  dominated by parameter height ≲ 10.
- Over a rational surface: infinite iff total bidegree ≤ 8, i.e. a K3 or rational double cover.
- Over a rational 3-fold: infinite iff δ ≤ 12.
- Over an elliptic curve or abelian surface (Croatian olive, Konavle, the Piezas abelian surface, DKMS): heights
  grow like exp(c·n²), so the mass converges after the first 3–5 multiples. Once those are checked, **stop**.

## 4. Which structured families, if any, would carry the first septuple

**Near-septuple profile** (100 sets, from `nearfam/census.json`):
- **regularity:** 100/100 contain a regular quintuple (58 have two, 26 have three); 88/100 contain a regular
  quadruple; 13 are Gibbs-regular (P6), against 93 of the 4388 corpus sextuples (2.1%), a 6× enrichment; 5 have a
  Piezas match;
- **torsion:** every one of the 3000 complete triples has torsion Z/2×Z/2. DKMS 3-torsion and order-4 torsion appear
  only in 19/21 sets (8 and 11 triples), never in 20/21;
- **types:** 54 distinct regularity types among 100 sets, the largest `|abcd|abcef,abdeg|` with 12 members. Mass is
  dispersed; no single family dominates.

**Signs.** 59% of Rathbun's sextuples are mixed-sign, and all of paper 9's new low-height sextuples are mixed-sign.

**Zero pairs (new count).**
- 57 of the 1401 quadruples below height 100 (4.1%) contain an xy = −1 pair (`zeropair.py`).
- Paper 9 reports 51 of its 59 empty-extension quadruples below 100 contain such a pair. So 89% of zero-pair
  quadruples are dead ends, against 8/1344 = 0.6% of the others: **≈150× suppression**.
- 0 of the 100 near-septuples contain a zero pair; 2 of the 22 19/21 sets do.

The degenerate sector is the worst-yielding sector in the data.

**Prediction.** If septuples exist, the first one is either:
- **sporadic, at height ≳ 10⁷**, in a mixed-sign, regularity-rich, Z/2×Z/2-only configuration; this is out of reach
  for us; or
- **on a positive-dimensional special locus**: a genus ≤ 1 curve, or a rational/K3-type double cover over a
  near-septuple family. Then its height is set by that locus, and **geometry finds it, not a height search**.

The regularity-configuration census (C = 0 loci) has already shown that all its loci are high-genus with only tiny
degenerate points.

## 5. Cost-effectiveness of searches (expected septuples per run, κ = 5)

| search | cost | expected septuples | other value |
|---|---|---:|---|
| census 2000 → 6000, all signs | ~40 core-h | ~10⁻³ | α₆, "none below 6000" |
| quintuple-Ext census 2000 → 4000 (paper 9 method) | ~160 core-h | ~5·10⁻⁴ | weak bound |
| quadruple-Ext census 500 → 2000 | 300–1400 core-h | ~10⁻³–10⁻² | complete triangle check, ~hundreds of new sextuples |
| **all-sign triple-based E′ census, triples < 700, extension points to height ~10⁷** | ~150–500 core-h (to be timed) | **~0.01–0.08** | completes the 10⁴–10⁶ window; calibrates α₆ and the near-septuple density |
| 7th-element sieve on 4388 corpus sextuples | ~100 core-h | 0.005–0.05 | near-miss rates for the ladder |
| deeper boxes on any fixed curve or fibre | any | < 10⁻¹⁰ | none |
| family generation plus closure | any | ~10⁻⁹ per sextuple | none |

## 6. Ongoing directions: keep, cap or stop

| direction (CONTEXT fact) | verdict | reason |
|---|---|---|
| regconf §8 deep projection sieves (13 open models, 10⁶) | **STOP raising heights** | 418 points, all of height ≤ 9; tail < 10⁻⁷⁰. Keep only all-height exclusions, and only as disproof bookkeeping. |
| refl four-mark open factors (1242), H ≤ 10⁶ | **STOP** (already closed) | same argument; 62 passing tuples, all degenerate |
| refl/regconf five-mark rows and surfaces (`five_surface_nested.py`) | **FINISH at boxes ≤ 10⁴, then stop** | 0 of ~400 C = 0 loci gave a nondegenerate point; per-locus rate < 0.75% (95%) |
| the running `witness_fixed_sum_band 1e5–1e6` job | **CAP at 10⁴–10⁵** if it is a fixed-locus box | §3 |
| piezsurf RegularSeven per-u genus-3 fibres to 10⁴ | **DON'T START** | α = −20; q,s ≤ 10⁴ (4.6·10¹⁴ pairs) already covers it many times over |
| loophole / degenerate zero-pair search (G2 4-cliques, fact 2 cliques) | **STOP** | 150× extension suppression; 0/100 near-septuples |
| reflsweep MW combinations, fact-9 K3 residual curves (genus ≥ 31) | **STOP** | elliptic parametrization: mass converges after the first multiples |
| sextext `gen_dkms.py` (DKMS family generation) | **STOP** generation | DKMS Remark 5; 0/3000 near-septuple triples have Z/6; family sextuples worth ≤ 10⁻⁷ each |
| sextext genus-2 descent and Chabauty on known sextuples | **KEEP, smallest heights first** | cheapest certain results; per-object mass is highest at small height |
| funcfield (curves on X₇) | **KEEP, top priority with Top 2** | the only route not capped by §1–§2 |
| numfield | (out of my lens) | zero direct yield; structural only |

## 7. Top 3 from the computational lens

### Top 1: an all-sign, triple-based extension census of the 10⁴–10⁶ window (search side)

**Idea.** Take every Diophantine triple τ of height < T_τ, with all signs and one per sign class: ~0.9M classes for
T_τ = 500, ~4.3M for 1000. For each:
- compute E′_τ with a proven rank and a saturated basis;
- enumerate Ext(τ) = the X-coordinates in P₀ + 2E′ with naive height ≤ 10⁷, as in paper 9 §3.2;
- build the compatibility graph;
- record every 3-clique (sextuple), every 4-clique (**septuple**), and every 4-set with 5/6 cross edges (20/21).

This is Gibbs's 2016 method, but with **all signs** (where every new small sextuple lives) and **complete E′ sets**
(Gibbs mostly used regular extensions).

**Why.**
- 77% of the world's near-septuple mass is at 10⁴–10⁶, and the corpus there is ~3–20% complete (§1, §2.2).
- 32% of the known near-septuple mass has a complete sub-triple below 1000, and 50% below 3000.
- Among known sextuples at 10⁴–10⁵, 36% have a sub-triple below 1000 and 71% below 3000.

**First steps.**
1. Reuse `honest/ec.py` and `qext.py` (ellrank + ellsaturation + qfminim), plus the pair enumeration in
   `panel/comp/calib.py`.
2. Time 1000 random triples below 500 on compute-host and extrapolate the full cost.
3. Run triples < 500 at 5 cores. Write every sextuple and every 20/21 set with its failing numerator N.
4. Record by-products: a sharpened α₆ above 10⁴, the near-septuple density, and κ measured on fresh 20/21 sets.

**Assumptions and risks.**
- ellrank can stall on some curves. Cap it and log timeouts, as paper 9 does.
- The 10⁴–10⁶ window may already be fairly complete. Check against Rathbun after 10% of the run.

**Probability.** ~1–8% of a septuple, central ~3%. This is 0.05–0.4 of missing mass times the ~20–25% of it that
triples below 500–700 reach; triples below 500 already reach 18% of the known near-septuple mass, and below 1000,
32%. Near-certain: hundreds of new sextuples and tens of near-septuples.

**Drop it if** the first 10% of triples reproduces the known corpus with < 1.5× new sextuples. Then the window is
not under-collected, the missing mass is < 0.05, and the run should stop.

### Top 2: price every family by residual septuple mass, and look for an uncapped locus

**Idea.** The only way §1–§2 fail is a positive-dimensional locus where 20 conditions hold structurally and the 21st
radicand has low degree (§3, families). The criteria are:
- residual genus ≤ 1 over P¹;
- total bidegree ≤ 8 over a rational surface;
- δ ≤ 12 over a rational 3-fold.

The nearfam atlas has 54 near-septuple types. Its modular Jacobian ranks show several of them are 2- and
3-dimensional families (rank 5 or 4), with "residual independent good-edge classes" of 1–3.

**First steps.**
1. For each atlas type, take a unirational chart where one exists. Lasić triple plus regular fourths and fifths, and
   E′ points where needed.
2. Compute the multidegrees δ_res of the residual good-edge radicands and δ₂₁ of the failing one, by sampling lines
   over F_p, which is cheap.
3. Compute α_near = 2D − Σδ_res/2 and α_sept = α_near − δ₂₁/2.
4. Check that α_near ranks the types like their observed member counts (12, 9, 6, 4, …), which validates the
   heuristic.
5. Hand any type with α_sept ≥ 0, or any genus ≤ 1 / K3-type residual, to search and geometry. Mark every other type
   computationally dead.

The funcfield work (rational curves on X₇) is the same question from the other side.

**Assumptions and risks.**
- Charts may not be unirational: elliptic fibres appear wherever an extension of a triple is needed. In that case the
  type falls under the elliptic rule, and its mass is concentrated on a few small members.

**Probability.** About 5% (subjective) that some type has α_sept ≥ 0. Payoff: a family with infinitely many expected septuples,
the only realistic construction route. Otherwise a quantified "all known near-septuple mechanisms are dead", which is
publishable and lets the team stop.

**Drop it if** all 54 types have α_sept < −2 and no genus ≤ 1 residual.

### Top 3: disproof effort ordered by removed mass

**Idea.** Every exclusion removes some septuple probability. The mass removed by excluding a locus is its residual
expected count (§3), which is largest for:
- the smallest sextuples and quintuples (r₆ falls like T^(−0.7…−1.4));
- rational-parametrized families with the lowest δ.

So:
1. Run sextext genus-2 descent and Chabauty in **height order**.
2. Run the disproof Lean-able exclusions (the template of fact 20) on the open models and families with the largest
   mass, not in discovery order.

A natural class theorem within reach is **"no septuple contains any of the 74 sextuples below height 10⁴"**. Paper 109
already has 15 rank-bound-1 kills; the rest need elliptic-quotient arguments. "No septuple below height 6000" is a
40-core-hour census, if a clean statement is wanted.

**Probability.** High that the theorems are reached. Low mathematical weight; still the best certain return per
core-hour.

**Drop it if** a class needs Magma-only machinery, such as two-cover descent with elliptic Chabauty over number
fields, for most of its members.

## 8. Reproduction

All scripts are in `panel/comp/`. Run them from ROOT with `venv/bin/python -I`.

| script | what it produces | time |
|---|---|---|
| `stats.py .` | Rathbun height histogram, census exponents, ladder drops, near-septuple radicand sizes | seconds |
| `p9table.py .`, `ladder.py .` | union with paper 9 Table 2, α₆ fit, first-septuple heights | seconds |
| `nearsq.py nearfam/census.json` | square parts of the failing radicands | seconds |
| `pointheights.py refl/*.log` | point heights in refl sweeps | seconds |
| `regseven_degrees.py` | RegularSeven residual bidegrees, α = −20 | seconds |
| `zeropair.py 100` | zero-pair quadruples below 100 (57/1401) | seconds |
| `calib.py T` | random-model calibration, run on compute-host: `panel/calib150.hl.log`, `calib300b.hl.log`, `calib500.hl.log` | 28 s / 4.5 min / 25 min for T = 150 / 300 / 500 |

The regconf point heights came from the `POINT` lines of `regconf/double_piezas_*.log`.
