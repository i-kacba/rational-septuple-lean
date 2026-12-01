# sextext — deciding extendability of known and family sextuples

**Result: no rational Diophantine septuple, no new 20/21 almost-septuple and no twisted seventh
element was found. No sextuple outside the 14 already published by rStation can be proved
non-extendable with classical Chabauty, because none of the new ones has 2-Selmer rank bound ≤ 1.**
Everything below is computational and unformalized, except where a classical argument is given.

@@RESULTS@@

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
(i = 1..6) with all y_i ≠ ±… (the target allows y_i = 0). D_X is a (Z/2)⁶-cover of P¹, so by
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

@@SECTIONS@@
