# sextext — deciding extendability of known and family sextuples

**Result: no rational Diophantine septuple, no new 20/21 almost-septuple and no twisted seventh
element was found. Classical Chabauty proves no new sextuple non-extendable. Across 27,345
sextuples, J(C_X) has 2-Selmer rank bound 1 only for the 13 already-published Rathbun rows
(rStation papers 15/109). Across 100,422 quintic quotient curves the bound is never below 2.**
Everything below is computational and unformalized, except where a classical argument is given.
The run was stopped on the owner's wind-down order, so the stages marked *partial* did not cover
their full planned range.

## 0. Headline numbers

| stage | coverage | outcome |
|---|---|---|
| A: ratpoints on C_X (H ≤ 10⁵) and its 6 quintic quotients (H ≤ 2·10⁴) | 19,838 of the 25,660 rows with H ≤ 10^30 (*partial*) | 0 seventh elements, 0 twisted seventh elements; 30 distinct 20/21 sets, all already in skoro4 / nearfam census; extra non-strong C_X points on 51 rows (50 Rathbun, 1 DKP); 301 strong-entry repeat points |
| B: 2-descent on J(C_X) | 27,345 rows (all Rathbun, 16,271 DKP, 8,599 Piezas-DK, all piezas_t/dkms_t-low, 112 DKMS-gen); H up to ~10^33 (*partial* beyond); all runs complete | bound 1 only on 13 Rathbun rows, all already proved non-extendable (papers 15/109); every family row has bound ≥ 2 |
| B2: 2-descent on the 6 quintic quotients | 16,737 rows = 100,422 curves (*partial*: H ≤ ~10^24) | bound ≥ 2 on every curve; bound 2 **only** when the sub-quintuple is regular (R5 = 0) |
| C: triple-coset search (canonical height ≤ 60, 2 disjoint triples) | 2,560 of a 2,964-row stratified sample (*partial*: 404 highest-height DKMS rows not reached) | 5,242,568 coset points tested exactly; 25 points compatible with 5 of 6 (all known 20/21 sets); 0 with 6 of 6. 277 of 5,120 triple scans found no MW generators (torsion only) |
| rank lower bounds from found points (`lower.jsonl`) | 314 rows | rank exactly 2 proved on 1 row (bound 2 = lower 2); rank ≥ 2 on 51 rows |

Per-sextuple table: `sextuples.tsv` (27,345 rows; family, height, Gibbs flag, n_R4, n_R5,
C_X bound, rank lower bound, six quintic bounds, ratpoints extras, twisted/near hits, EC points).


## 1. Corpus (`corpus.py`, `gen_dkms.py` → `corpus.jsonl`)

Sextuples are deduplicated up to global sign and rechecked exactly (6 distinct nonzero entries,
15 squares). Of 76,871 input classes, 14 rows failed and were dropped.

| source | classes | note |
|---|---|---|
| Piezas / Dujella–Kazalicki variety (`honest/dk`, 128,188 rows) | 56,605 | heights up to 10^1000+; 25,660 rows have H ≤ 10^30 |
| DKP two-parameter family (`honest/dkp2_*.jsonl`) | 16,321 | mostly 10^10–10^25 |
| Rathbun 2001 (Zenodo) | 2,001 | in rStation's 4,388-row descent census (paper 109) |
| DKMS mechanism, triples from the DKMS t-family (`gen_dkms.py`, new) | 1,291 | 10^27–10^80 |
| `dkms(t)`, `piezas(t)` one-parameter members, \|num\|,den ≤ 40 | 489 + 330 | |
| literature lists, sub-sextuples of the 18 almost-septuples | 58 | |
| total | 76,857 | 555 rows also carry a boundary-seed tag |

`H` = largest numerator or denominator. Stages A, B and B2 below were run on all rows up to the
height caps given there (rows are processed in order of increasing H).

## 2. Methods

* **Stage A** (`stageA.py`): exact tags (Gibbs `P6(X)=0` or `P6(−X)=0`; number of regular
  sub-quadruples `n4` and sub-quintuples `n5`), PARI `hyperellratpoints` on
  C_X: y² = ∏(1+x_i e) to naive height 10⁵, and on the six quintic quotients
  C_X^(j): y² = ∏_{i≠j}(1+x_i e) to 2·10⁴. Every point e is tested exactly; a point of C_X^(j)
  with all five factors square is a 20/21 set (a septuple if 1+x_j e is square too). Rows with
  H ≤ 10^30.
* **Stage B** (`descent.py`, `runB.py`): full 2-descent on J(C_X). Model: send −1/x_6 to infinity,
  giving a monic integral quintic U² = ∏(W − W_i). The x−T map is injective on J(Q)/2J(Q).
  Local images come from J[2], random Q_p-points (exact rationals, sampled down to p-adic depth
  max v_p(W_i−W_j)+6) and Q_p-rational divisors cut by random lines (`factorpadic`). A run is
  *complete* when every local image reaches its known dimension (4 at odd p, 6 at 2, 2 at ∞);
  then the Selmer group is exact, and 20 extra random local points are checked to lie in each
  image. Bound = dim Sel − 4 ≥ rank J(Q). Runtime 0.03–0.3 s per sextuple (rStation's runs
  took 120–600 s).
  **Validation:** on Rathbun's 2,001 rows the descent returns bound 1 for exactly the
  published bound-1 sextuples (papers 15 and 109) and for no other row, and the bound
  distribution matches paper 109 Table 2.
* **Stage B2** (`runB2.py`): the same descent on the six quintic quotients C_X^(j)
  (W = (∏x_i)·e model).
* **Stage C** (`ecscan.py`): triple-coset search. For two disjoint triples T of X (the three
  lowest-height entries and the complement), take a saturated Mordell–Weil basis of
  E_T: V² = (U+bc)(U+ac)(U+ab) (`ellrank` + `ellsaturation`). Enumerate Q by canonical height
  (`qfminim` on the height matrix, bound 60) and the torsion. Then e = U(P0+2Q)/abc, and all
  six conditions are tested exactly (CONTEXT fact 4).
* `aggregate.py` writes `sextuples.tsv` (one row per sextuple, all stages) and the tables
  below. `followup.py` computes rank lower bounds from found points and the near-septuple
  quintuple test.

## 3. Structural observation: only the genus-2 quotients can carry classical Chabauty

The seventh elements of X are the rational points of the genus-49 curve D_X: y_i² = 1 + x_i e
(i = 1..6); the target allows y_i = 0. D_X is a (Z/2)⁶-cover of P¹, so by
Kani–Rosen

  J(D_X) ~ ∏_{|S|=3} E_S × ∏_{|S|=4} E_S × ∏_{j} J(C_X^(j)) × J(C_X),

with 20 + 15 elliptic factors E_S: y² = ∏_{i∈S}(1+x_i e) and 6 + 1 genus-2 factors.
The genus-0 factors (|S| ≤ 2) do not contribute.

1. **Every one of the 35 elliptic factors has positive rank, for every sextuple.** The points
   with all factors 1+x_i e square lie in one coset of 2E_S(Q). This holds for |S|=3 by
   fact 4. For |S|=4, send one root to infinity; the x−T map of the resulting cubic is
   injective. The coset contains (e, ±y) for e = 0 and for the 6−|S| ≥ 2 entries outside S.
   That gives at least 6 distinct points (5 if one zero pair occurs; at most one can, by
   fact 1). If rank E_S(Q) = 0, the coset has |2E_S(Q)_tors| ≤ 4 elements: E_S has full
   rational 2-torsion, so by Mazur E_S(Q)_tors ≅ Z/2 × Z/2N with N ≤ 4. Contradiction.
2. Chabauty–Coleman applies to D_X through an abelian quotient A of J(D_X) when
   rank A(Q) < dim A. For a product of the factors above, rank − dim is the sum of the
   per-factor deficits rank − genus, so it is negative only if some single factor has
   rank < genus. By (1), no elliptic factor qualifies.
3. **Hence classical Chabauty over Q, on any fibre product of quotients of D_X, reduces to
   rank J(C_X) = 1 or rank J(C_X^(j)) = 1.** This assumes the genus-2 Jacobians are simple
   over Q. Paper 109 found no Q-split J(C_X) in 60 tested; we did not test splitting.
   This closes the "Chabauty on fibre products of a few quotients" suggestion of rStation
   paper 15 §8. Rank-2 cases would need elliptic Chabauty over number fields or quadratic
   Chabauty, and paper 112 finds End J = Z, so there is no real multiplication to use.

The argument is classical (Kani–Rosen, Mazur), not Lean-formalized; it needs no computation.

## 4. 2-Selmer bounds of J(C_X) (stage B)

| family | rows | bound 1 | 2 | 3 | 4 | 5 | 6+ | mean |
|---|---|---|---|---|---|---|---|---|
| Rathbun 2001 | 2,001 | 13 | 364 | 776 | 555 | 227 | 66 | 3.42 |
| DKP two-parameter | 16,271 | 0 | 3,460 | 6,705 | 4,633 | 1,285 | 188 | 3.27 |
| Piezas / DK variety | 8,599 | 0 | 1,777 | 3,697 | 2,381 | 644 | 100 | 3.26 |
| piezas(t) | 329 | 0 | 69 | 126 | 100 | 29 | 5 | 3.32 |
| dkms(t) | 33 | 0 | 6 | 15 | 10 | 2 | 0 | 3.24 |
| DKMS mechanism (generated) | 112 | 0 | 30 | 38 | 36 | 8 | 0 | 3.20 |

* The 13 bound-1 rows are exactly published sextuples #1–4 and #6 of paper 15 and #7–14 of
  paper 109 (checked by canonical form). This validates the descent.
* **The families carry no structural advantage.** DKP, Piezas and DKMS have the same bound
  profile as the non-regular Rathbun rows: about 21% bound 2 and a mean near 3.27. The mean
  does not move with the number of bad primes (3.24–3.33 for |S| = 30…60). With finite Sha
  and parity (paper 109), bound 2 means rank exactly 2 (D0 is never torsion here, since
  δ(D0) ∉ δ(J[2]) on every row). So about one sextuple in five has rank 2, where classical
  Chabauty cannot apply. The other bounds are ambiguous between rank and Sha[2].
* **Gibbs regularity is the only structural feature that moves the bound.** Rathbun
  Gibbs-regular rows: 88, with bounds 1:13, 2:36, 3:29, 4:9, 5:1 (mean 2.41). Non-regular rows:
  min 2. No family row is Gibbs-regular (P6 is even, so P6(X) = P6(−X)). Gibbs-regular
  sextuples almost never contain a regular quintuple (66/88 have n_R5 = 0, against 14 of 19,750
  non-regular rows). But n_R5 itself is not the cause: non-regular Rathbun rows with
  n_R5 = 0 have mean 3.79.

## 5. Quintic quotients (stage B2) — a "regularity costs one Selmer dimension" law

On all 100,422 curves C_X^(j) (the sub-quintuple X∖{x_j}, which always has the extension x_j):

| sub-quintuple | curves (first 4,000 rows, exact R5 test) | bounds | mean |
|---|---|---|---|
| regular (R5 = 0) | 5,622 | 2: 1,106 · 3: 2,218 · 4: 1,580 · 5: 602 · 6+: 116 | 3.36 |
| not regular | 18,378 | **min 3** · 3: 3,533 · 4: 7,275 · 5: 5,373 · 6+: 2,197 | 4.35 |

(The family split is in `aggregate.py` output; regular vs non-regular differ by 1.0 in every
family.) The quintuples underlying the 99 one-failure 20/21 sets of `nearfam/census.json`
(two rational extensions each; `nearq.jsonl`) all have **bound ≥ 4** (4:16, 5:42, 6:24, 7:11,
8:3, 9:1). Paper 111's matched control (quintuples with no extension) has bound 1 in 15% of
cases. All the data fit

  min bound J(C_T) = 1 + [T not regular] + #(rational extensions of T)

for T a quintuple, and also for T a sextuple (Gibbs regularity, 0 extensions). This is an
empirical pattern, not proved. It holds without exception on the 24,000 regular/non-regular-tested
quintic curves, the 27,345 sextuples and the 99 two-extension quintuples. Each rational
extension f gives P_f ≡ D0 mod 2J(Q) (paper 111), and the half (P_f − D0)/2 is a natural candidate
for the extra class.

The non-regularity term has a natural source. For every quintuple tested (18 quintuples,
36 roots), both roots f of Gibbs's P6(S ∪ {f}) = 0 are rational, and all five 1 + x·f, x ∈ S,
lie in **one common square class d_f** ("twisted sixths"). S ∪ {f} is then a Diophantine
sextuple over Q(√d_f) with f rational, and X = S ∪ {x_j} is Gibbs-regular exactly when one twisted
sixth is the genuine x_j (d = 1). The 400-quintuple confirmation run was stopped by the
wind-down. rStation paper 70 ("weak compatibility" of Gibbs's Vieta involutions) looks like the
prior art for the common-class identity; the link to Selmer rank looks new.

Consequence for the search side: the law says the Selmer rank (hence, heuristically, the number
of rational points on the extension curves) is driven by regularity and by existing
extensions, not by the family. A septuple would make each of its 21 sub-quintuples have two
extensions, so bound ≥ 3 or 4 on all of them. For bulk generation this selects **non-regular**
sextuples. Gibbs-regular ones are the most provably non-extendable, and none of the large
families is Gibbs-regular.

## 6. Searches (stages A and C)

* **Seventh elements:** none (ratpoints on C_X to 10⁵ on 19,838 rows; 5.24M triple-coset points,
  naive heights up to ~e⁶⁰, on 2,560 rows).
* **Twisted seventh elements** (rational e with all six 1+x_i e in one class d ≠ 1, i.e. a
  septuple over Q(√d) with rational entries; paper 150 found one on S1811): none among the
  extra C_X points. Every extra non-strong point of C_X had **all six** factors non-square.
  The histogram of #square factors was {0: 57 points, 6: 301 points (all strong-entry repeats e = x_k)}, with
  nothing in between.
* **20/21 sets:** 30 distinct, all already known (skoro4 + nearfam census).
* **Elliptic quotients:** consistent with §3. No triple curve had ellrank upper bound 0;
  lower bounds are mostly 3–5.

## 7. Dead ends, recorded for other agents

1. Classical Chabauty for seventh elements over Q is exhausted by C_X and C_X^(j) (§3). In the
   family corpora no such curve has rank bound 1, so **no family sextuple is provably
   non-extendable by this route**. Further progress per sextuple needs either (a) proving
   rank 1 for odd bounds (Cassels–Tate as in paper 110: about 40% of rows have bound 3), or
   (b) elliptic Chabauty over number fields or quadratic Chabauty (not available in PARI; End = Z).
2. Bulk 2-descent is cheap: `descent.py` at 0.03–0.3 s per curve, validated against the
   published census. Use it as a filter rather than re-implementing.
3. Shallow ratpoints on family sextuples is useless (H up to 10^1000; only one extra C_X point
   in 14.6k DKP rows). Triple-coset lattice search reaches far greater naive heights at about
   1 s per sextuple, but `ellrank` times out on 30+-digit triples.
4. Not done (wind-down): Chabauty + MW sieve was not implemented, because no new bound-1 curve
   appeared. Stage A for 25,661+ and stage B for H > 10^33 were not run. The proof of the
   §5 law and of the twisted-sixth identity is open.

## Files
`corpus.py`, `gen_dkms.py`, `sx.py` (corpus); `stageA.py`; `descent.py`, `runB.py`, `runB2.py`;
`ecscan.py`; `followup.py`; `selclass.py` (decodes extra Selmer classes); `aggregate.py` →
`sextuples.tsv`. Raw outputs: `stA_*.jsonl`, `stB_*.jsonl`, `stQ_*.jsonl`, `ec_*.jsonl`,
`lower.jsonl`, `nearq.jsonl`. rStation pages read: `rs_dl/` (papers 110–112, 150).

