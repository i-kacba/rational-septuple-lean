# funcfield/ — Diophantine septuples over function fields (does V7 contain rational or elliptic curves?)

**No rational septuple was found.** This angle cannot produce one directly. It asks whether V7 (the
7-fold of septuples, of general type) contains curves of genus 0 or 1, i.e. septuples whose entries are
non-constant functions on a curve. Status labels: **[Lean]** kernel-checked; **[proof]** written proof
here, unformalized; **[computational]** exhaustive search over finite fields, unformalized and
heuristic for characteristic 0; **[lit]** quoted from a source, not re-proved (rStation papers are
unrefereed agent papers).

## 0. Summary

1. **Literature.** Over the *ring* K[X] (K algebraically closed, char 0) every Diophantine tuple of
   polynomials has at most 7 elements (Dujella–Jurasić 2010); over Z[X] and R[X] at most 4 (all
   quadruples regular). Over the *field* K(t) nothing is proved: sextuples exist (Piezas, Dujella–Kazalicki,
   DKP families over Q(t); DKMS over Q(E)), and no septuple over C(t) is known or excluded. rStation papers
   construct septuples over function fields of **elliptic** curves defined over Q(i) and over degree-24
   fields. So V7 contains elliptic curves over Q-bar. Every known positive-dimensional septuple family needs √−1
   (rStation 93's observation).
2. **Structure [proof; §2.3 core in Lean].** Over a function field, the constant entries are bounded: at most 2 for genus 0,
   at most 3 for genus 1. A family containing a fixed rational quadruple (quintuple) lives on curves of
   genus ≥ 5 (≥ 17). A *pole rule* holds: at an odd-order pole of one entry, every other entry has a
   zero or an odd-order pole. With all entries of degree ≤ 1 the maximum is m = 3. With degree ≤ 2 there
   is at most one constant entry. Entries lying in a proper subfield give a "twisted" tuple; the twist is
   supported on ≤ 3 points (Klein four cover).
3. **Searches [computational].** Exhaustive searches over F_p(t) (§3). Entries of degree ≤ 2: the largest
   tuple is a **quintuple** for every p in 11–41 (no sextuple). Symmetric entries of degree 4
   (t ↦ −t or Klein-invariant): **sextuples, but no septuple** for p ≥ 17. Klein-invariant entries of
   degree 8 were searched at p = 13 and 17 only. One sextuple family lifts to characteristic 0 as an explicit
   sextuple over Q(i)(t) of degree 4 (§3.1). It is **[Lean]**-certified, has no real points, and needs √−1
   again. Septuples appeared only at p = 13 and p = 17; both are shown to be artifacts of the characteristic.
4. **Seventh function for the known Q(t) sextuple families [computational].** By the pole rule, every 7th
   element vanishes or has a pole at the family's forcing points, so its degree is ≥ 4 (DKMS, Piezas),
   ≥ 6 (DK rank 2, DKP) or ≥ 14 (DK (P,2P,4P)). There is no 7th rational function of degree ≤ 6 for
   Piezas (F_17, F_23) and DKMS (F_17), of degree ≤ 8 for DK rank 2 (F_17), and of degree ≤ 7 for
   DKP (F_17; the degree-8 run was stopped unfinished); there were not even 5-of-6 near misses (§4). One hit at p = 17 was the Piezas entry a itself
   (1+a² is a square mod 17).
5. **Implications (§5).** No rational curves of low degree were found in V7. The known positive-dimensional
   septuple families are elliptic and defined over fields with √−1. The real-place argument in §5 shows
   that rStation's Q(i) families (rows B, B′, B″) contain **no real nondegenerate septuple**. For the row-E
   curves over degree-24 fields the real points were not computed. So, under Bombieri–Lang, the expected locations of
   rational septuples are isolated points or curves of genus ≥ 2; no infinite family is in sight.
   Families with ≥ 3 constant entries over genus-one curves are capped at 6 over Q (rStation paper 20).

## 1. Literature: what is proved about tuples over polynomial rings and function fields

Downloads are in `funcfield/lit/` (untrusted data; PDFs converted with pdftotext). rStation papers are in
`funcfield/lit/rs/p*.md`.

### 1.1 Polynomial rings (entries are polynomials, at least one non-constant) [lit]

| ring | bound | source |
|---|---|---|
| Z[X] | every D(1)-quadruple is regular, (a+b−c−d)² = 4(ab+1)(cd+1); **no quintuple** | Dujella–Fuchs, *Complete solution of the polynomial version of a problem of Diophantus*, J. Number Theory 106 (2004) 326–344 |
| R[X] | every quadruple is regular, so **m ≤ 4** | Filipin–Jurasić, Glas. Mat. 54 (2019) 21–52, arXiv:1705.09194 (`lit/fj.txt`) |
| K[X], K alg. closed, char 0 | m ≤ 10, improved to **m ≤ 7**; at most one constant entry; irregular quadruples exist, e.g. with √−3 | Dujella–Fuchs–Luca (2007); Dujella–Jurasić, IJNT 6 (2010) 1449–1471 (`lit/dj.txt`): "there does not exist a set of 8 polynomials (not all constant) with coefficients in an algebraically closed field of characteristic 0 with the property that the product of any two of its distinct elements plus 1 is a perfect square" |
| Z[x], D(n) | bound depending only on deg n | Wildner Fraga (Oct 2026), recorded in Dujella's open-problem list (`../lit/dujella_open2.txt`, Problem 1.14) |

These bounds use integrality: Pellian equations and gap principles for polynomials. They say nothing about
the **field** K(t), where entries may have poles.

### 1.2 The field K(t) and other function fields [lit]

* Sextuples over Q(t) exist: Piezas' family and the Dujella–Kazalicki (P,2P,4P) and rank-2 families
  (arXiv:1609.06986), and the DKP families (arXiv:1904.00348). The five families are in `../honest/families.py`;
  Piezas' entries have degree 6 in t. DKMS (arXiv:1507.00569) build sextuples over Q(E) for elliptic curves
  E of positive rank.
* I found no published statement about septuples over C(t) or Q(t), and no bound for m over K(t). Dujella's
  2026 problem list asks the septuple question only over Q (Problem 3.2). Problem 3.4 notes that Lang's
  conjecture gives a non-effective absolute bound.
* rStation (unrefereed agent papers; I re-checked one example exactly):
  - **Paper 20, Thm 2.1:** over the function field of any genus-one curve B/Q, a non-constant tuple with
    **three fixed rational entries** has at most 6 elements (at most 5 with a zero pair). Every sextuple of
    this kind is a pullback of the DKMS order-3 construction. The proof extends to K without √−1 under a
    rank-one Hom hypothesis.
  - **Paper 21:** Theorem 1 says that over fields without √−1 the only "good differences" in 2E(K) on a
    triple curve are ±S, so translation families over one triple stop at 6. §6 builds **septuples over
    Q(i)(E)**: a triple {a,b,c} with c = (a+b+2iab)/(1+ab) and 2S = T₁, plus the four translates x(T+kS).
    The base triples form genus-one curves of ranks 1 and 2 over Q(i). Their displayed example
    i·{9/10, 25/24, 16/15, 480704/547215, 3296631/3433960, 450450/516961, 1374025/1236696} passes all
    21 conditions in exact arithmetic (`check_qi_septuple.py`: 15 values are +squares and 6 are −squares
    in Q, so all are squares in Q(i)).
  - **Paper 93, §2 table** (map of genus-one septuple families): rows B, B′, B″ over Q(i), and row E,
    which gives two elliptic curves of septuples over totally complex fields of degree 24. Over Q all rows
    are negative. Row D's "genus-4 curve over Q" (rStation 43/44) carries 16 of the 21 conditions, not
    septuples. Its "pattern (data, not a theorem)": *every known positive-dimensional septuple family is
    defined over a field containing √−1.*
  - **Paper 151:** κ(X₄) = 0, and X_m is of general type for m ≥ 5. The regular-fifth image R₅ ⊂ X₅
    (κ = 0) lies in the Lang exceptional set.

**Answer to "known upper bounds for m".** For polynomials over C the bound is 7; over R and Z it is 4. For
the field C(t) no bound is known, and sextuples exist. For genus-one function fields over Q with ≥ 3 fixed
entries the bound is 6 (rStation 20, unrefereed). Septuples over C(t) are **neither known nor excluded**.
Over function fields of elliptic curves defined over Q(i), septuples exist (rStation 21/93). So V7
contains elliptic curves over Q-bar. Whether it contains **rational** curves is open; §3 searches for them.

## 2. Structural facts over function fields [proof]

Setting: K = k(C) with C a smooth projective curve over an algebraically closed field k, char k ≠ 2.
A tuple is a set of distinct non-zero x_i ∈ K with x_i x_j + 1 ∈ K² ∪ {0}, not all x_i constant.
For C = P¹, a function is a square iff its divisor is even (constants are squares). For genus g ≥ 1 one
also needs the half-divisor class to be trivial.

**2.1 Pole rule (local parity).** Let P ∈ C and v = ord_P. If v(x) + v(y) < 0 then v(xy+1) = v(x)+v(y),
which must be even. Consequence: if x has a pole of odd order at P, every other entry y has v_P(y) ≥ −v_P(x)
or v_P(y) odd. For a simple pole, every other entry is 0 or ∞ at P. This is the geometric form of the
p-adic "zone rules" in `../local/REPORT.md`, with poles in place of denominators.

**2.2 Constant entries.** Suppose a tuple over k(C) has r distinct constant entries c₁,…,c_r and a
non-constant entry x. Then x defines a non-constant map C → C_r. Here C_r: y_i² = 1 + c_i x is the
(Z/2)^r cover of P¹_x branched with index 2 over the r+1 points −1/c_i and ∞, of genus
g(C_r) = 1 + 2^{r−2}(r−3). So g = 0, 0, 1, 5, 17, 49 for r = 1,…,6. Hence:
* genus-0 base (C = P¹): **r ≤ 2**; genus-1 base: **r ≤ 3**. This explains the shape "3 constants +
  translates" of all genus-one constructions.
* **"Fixed quadruple + 3 moving" families need a base curve of genus ≥ 5, and "fixed quintuple + 2 moving"
  families need genus ≥ 17.** Each moving entry is a non-constant map from the base to C₄ or C₅. So the
  half-generic version asked about in the brief has no curves of genus 0 or 1. By Faltings, each curve of
  septuples through a fixed quadruple has finitely many rational points.
* If r ≥ 1, then c₁x + 1 is a square, so deg x is even. With r = 2 every moving entry factors through the
  degree-4 map P¹ → P¹_x of the conic C₂, so it has degree divisible by 4. With r = 1 each moving entry
  is x = (w² − 1)/a with w ∈ K. The pair condition is then (w_j²−1)(w_k²−1) + a² ∈ K², a double cover of
  P¹×P¹ branched along a (2,2)-curve (a degree-4 del Pezzo surface). With r = 2 the pair surface is a K3
  surface (branch curve of bidegree (4,4)).

**2.3 Degree ≤ 1: m ≤ 3.** A constant cannot coexist with a Möbius entry, since c·x + 1 has degree 1 and
squares have even degree. For Möbius entries with poles π_i and zeros ζ_i, the pole rule gives
π_i ∈ {π_j, ζ_j}. If two poles differ, then π_i = ζ_j and π_j = ζ_i. Every further entry would be
proportional to x_i or x_j, and c·x_i² + 1 has two simple zeros, so m ≤ 2. If all poles coincide (at ∞),
then x_i = α_i(t+γ_i) and x_ix_j + 1 is a square iff its discriminant vanishes:
α_iα_j(γ_i−γ_j)² = 4. Four such entries are impossible. With P = (γ₁−γ₂)(γ₃−γ₄),
Q = (γ₁−γ₃)(γ₂−γ₄), R = (γ₁−γ₄)(γ₂−γ₃) one has P − Q + R = 0, while the six conditions give
P² = Q² = R² = 16/(α₁α₂α₃α₄) ≠ 0, and ±s ± s ± s ≠ 0 in characteristic 0. This core is **[Lean]**:
`funcfield/LinearQuadruple.lean#FuncField.LinearQuadruple.no_four` (CHECK OK). Hence m ≤ 3.
[Computational check: `deg1check.py`, max 3 at p = 11, 13, 17.]

**2.4 Degree ≤ 2: at most one constant.** A constant c and an entry y of degree 2 force
y = (w² − 1)/c with w Möbius, so the branch points of y are {∞, −1/c}. Two constants would give two
different branch sets.

**2.5 Imprimitive families are twisted tuples.** Suppose all entries lie in a subfield k(τ) ⊊ k(t). A
function f ∈ k(τ) becomes a square in k(t) iff √f ∈ k(t). The compositum of all such quadratic subfields
is still rational, so it is a (Z/2)^e cover with e ≤ 2 branched over at most 3 points. Up to Möbius maps
the twists are {1, τ} (cover τ = t², degree 2) or {1, τ, τ−1, τ(τ−1)} (Klein four cover
τ = ((t²+1)/(2t))², degree 4). So a septuple over k(t) whose entries are invariant under t ↦ −t (or under
the Klein group {t, −t, 1/t, −1/t}) is the same as a **twisted septuple** over k(τ). That means
x_ix_j + 1 has all odd-order zeros and poles in {0, ∞} (resp. {0, 1, ∞}). Low-degree twisted tuples
pull back to tuples over k(t) of 2× or 4× the degree. §3 searches them.

**2.6 Linear model.** With x = i(1−s)/(1+s) one has 1 + x_jx_k = 2(s_j+s_k)/((1+s_j)(1+s_k)). V7 is then
the (Z/2)^21 cover of P⁷ branched along the 29 hyperplanes z_a + z_b = 0 (0 ≤ a < b ≤ 7) and z₀ = 0
(rStation 151, after paper 136). In these coordinates a curve lies in V7 iff, at every point, the set of hyperplanes
met with odd multiplicity is a **cut** δ(S) of K₈ (or z₀ plus a co-cut). The "cheapest" special points
are the bipartition points z = (c on S, −c on S^c). In x-coordinates they are points where every entry
vanishes or has a pole. The pole rule 2.1 is the simplest case. *Heuristic, not a proof:* a degree count with
these points (29D incidences against 8D+4 parameters, ≤ 16 incidences per 6 conditions) leaves room only
for very low degree D. Rational curves on V7, if any, should therefore be rigid and highly special.

## 3. Low-degree searches over F_p(t) [computational]

**Method.** The condition is geometric: x_i x_j + 1 is a constant times a square over F_p(t), i.e. a
square over F_p-bar(t). For x = A/B and y = C/D (binary forms) this means (AC + BD)·B·D = c·R² as forms.
* One entry x₁ of maximal degree is normalised by reparametrising t. For degree 2,
  x₁ = M∘q with q ∈ {t², (t²+ν)/(2t)}, one M per orbit of the residual group: about 2p² representatives.
* All neighbours y of x₁ are enumerated. The pole rule 2.1 prunes them: at a simple pole of x₁, y must
  be 0 or ∞.
* Cliques containing x₁ are found by Bron–Kerbosch.
* Twisted searches (§2.5) use the same code with odd parts allowed on T = {0, ∞} or {0, 1, ∞}.
* A family over a number field L appears for every p that splits in L. Several primes of both residue
  classes mod 4 were used. A size seen at only one small prime is treated as an artifact.
* **Caveat.** A family defined over a number field L reduces into F_p(t) only when p has a degree-1
  prime in L. Positive-dimensional moduli of families would show up at every large p. A *rigid*
  family over a field of large degree could escape all the primes used. For example, with [L:Q] = 24
  (the degree of rStation's row-E fields), the chance of missing it at 9 primes is roughly
  (1 − 1/24)⁹ ≈ 0.7. The negative results below therefore exclude families over fields of small degree
  (and all positive-dimensional ones), not every family over Q-bar.

Code: `ffs2.c` (degree ≤ 2), `fftw.c` (twisted, E = degree in τ), `deg1check.py`, `fam7.c` / `fam7_prep.py`
(7th element of a family), `ext7tw.c` (7th element of a twisted tuple), `shape13.py`. Outputs: `*.out`.

| class of septuples over k(t) | degree in t | primes | largest tuple found |
|---|---|---|---|
| all entries of degree ≤ 1 | ≤ 1 | 11, 13, 17 | **3** (matches proof 2.3) |
| all entries of degree ≤ 2 | ≤ 2 | 11, 13, 17, 19, 23, 29, 31, 37, 41 | **5** at every one of these p (6 only at p = 7) |
| invariant under t ↦ −t, Möbius in τ = t² | 2 | 13 | 5 (subclass of the row above) |
| Klein-invariant, Möbius in τ | 4 | 13, 17, 19, 23, 29, 31, 37, 41 | **6** for p = 13, 17, 29, 37, 41 (all p ≡ 1 mod 4: the Q(i) sextuple of §3.1) and for p = 23 (artifact: its shape forces l₃/l₄ = 9/4 = 1/3, true only mod 23); 5 for p = 19, 31 |
| t ↦ −t invariant, degree ≤ 2 in τ = t² | ≤ 4 | 11, 13, 17, 19 | **6** at p = 11, 17, 19; 7 only at p = 13 (artifact, below) |
| Klein-invariant, degree ≤ 2 in τ | ≤ 8 | 13, 17 (too costly beyond: ≈ p⁹/6) | 7 at p = 13 and at p = 17; **both artifacts** (below) |

**Not done:** an unrestricted search with entries of degree 3 (≈ p⁸–p¹⁰ work per prime with the present
normalisation). The symmetric classes above reach degrees 4 and 8 instead.

Quintuples of degree ≤ 2 are plentiful: a few hundred cliques per prime, with entry-degree types
(0,2,2,2,2), (1,1,1,2,2), (1,1,2,2,2), (2,2,2,2,2) (`analyze2.py`). The quintuple is the maximum.

**The p = 13 septuples are an artifact.** All septuples found at p = 13 (one t ↦ −t-invariant
set and 13 Klein-twisted sets) have one shape: a constant a = ±4, with 1 + a² = 17 a square mod 13,
plus three pairs N_k/(e_kτ), N_k/(−a(τ−r_k)²) with N_k = τ² + b_kτ + r_k². `shape13.py` searches this
shape exhaustively. It finds 8 septuples at p = 13 and **none** at p = 17, 19, 23, 29, 31, 37, 41, 43. The
pairwise quartics also show 4-fold roots, typical of a small-characteristic coincidence. So V7 over
F_13-bar contains rational curves (degree-4 entries), but this has no characteristic-0 counterpart in
the searched classes.

**The p = 17 septuples are an artifact too.** They are four S₃-images of one set. That set contains the
Klein-twisted **quadruple over Q**
  Q₄ = { −(τ+1)/(2τ), (τ+1)/2, −(τ+1)/(4(τ−1)), (49τ²−94τ+49)/(12(τ²−1)) }.
In characteristic 0 all six pairs are twisted squares (`klein7.py`). Pulled back via the Klein cover,
Q₄ has entries in Q(t) of degrees 4, 4, 4, 8. It is a quadruple over Q-bar(t); the constants −1/4, 9/8,
… need √−1, √2, √3. The three remaining entries have no characteristic-0 counterpart:
* The lift forced by the pairs with x₁, x₂, x₃ is x₀ = 4(τ² + (−1/2 ± √2)τ + 1)/(τ² − 1). In
  characteristic 0 it fails against the fourth entry of Q₄.
* `baseext.c` lists *all* functions of degree ≤ 2 compatible with Q₄. There are 3 at p = 17 (they give the
  septuple), 2 at p = 13 and 31, and **0** at p = 19, 23, 29, 37, 41, 43, 47.
* The triple {x₁, x₂, x₃} extends to at most a quintuple at p = 19, 23, 29.

### 3.1 The Klein sextuple over Q(i)(t) [Lean]

The Klein-twisted Möbius sextuples lift. From the F_41 data, the entries have poles in pairs at 0, 1, ∞.
Solving exactly (`klein6.py`) gives λ² = −9 and μ² − 6μ + 25 = 0 (μ = 3 ± 4i). With
τ = ((t²+1)/(2t))², the set

  { 3iτ, 3i/τ, i(2−τ)/3, i(2τ−1)/(3τ), ((4−3i)τ+4+3i)/(3(τ−1)), −((4+3i)τ+4−3i)/(3(τ−1)) }

is a Diophantine **sextuple over Q(ζ₈)(t)**. The entries lie in Q(i)(t) and have degree 4 in t; the square
roots need √2 as well. All 15 relations x_a x_b + 1 = (κ_ab·U_ab/V_ab)² are kernel-checked as
cleared-denominator identities in `funcfield/KleinSextuple.lean` (`FuncField.KleinSextuple.pair_ab`,
CHECK OK, axioms propext and Quot.sound only).
* It has no real points. Real values of 3iτ and of i(2−τ)/3 would need τ ∈ iR and τ ∈ 2 + iR at once.
* It does **not** extend: no 7th element exists with degree ≤ 4 in τ (≤ 16 in t) and the forced pole
  structure (poles outside {0,1,∞} of even order), over F_13 or F_17 (`ext7tw.c`; 8.4·10⁷ and 5.1·10⁸
  candidates). There were no 5-of-6 near misses either.

## 4. A seventh rational function for the known Q(t) sextuple families

* The DKMS elliptic families have three fixed entries (a triple) and translates on E_abc. rStation 20
  (Thm 2.1, unrefereed) proves that over Q(E) such tuples have size ≤ 6, and every sextuple of this kind
  is DKMS. So there is no 7th function on the base curve over Q. Over Q(i) the only escape is rStation
  21 §6, which is the 4-torsion locus c(1+ab) = a+b+2iab, not DKMS.
* **One-parameter families over Q(t).** A 7th element x ∈ Q-bar(t) is a K-point (K = Q-bar(t)) of a
  non-isotrivial genus-2 curve, so there are finitely many (Manin–Grauert). By the pole rule, x must be
  0 or ∞ at every *forcing point* (odd-order pole of an entry). For Piezas' family the forcing points are
  the 8 points {0, ±1, ∞, ±1±√2}, so deg x ≥ 4 and the divisor of x is pinned there. `fam7.c` enumerates
  every such x of degree ≤ 6 over F_17 and F_23 (√2 exists there): 3.5·10⁸ and 1.6·10⁹ candidates.
  **No 7th element, and no x compatible with 5 of the 6 entries.** Sanity check: with entry f removed,
  the search recovers f. The first p = 17 run also returned the entry a itself; 1 + a² factors as a square
  mod 17 (the octic factor of 1 + a² splits as a square there), so a is "strong" mod 17 only. Entries are now excluded.
* **All five families (`forcing_bounds.py`, `fam7.c`).** The pole rule is consistent on every family:
  each entry is 0 or ∞ at every forcing point.

  | family | entry degrees | forcing points | min deg of a 7th element | searched (p = 17) |
  |---|---|---|---|---|
  | DKMS | 4, 5, 5, 26, 34, 34 | 8 | ≥ 4 | degree ≤ 6: none (3.5·10⁸ candidates, no 5-of-6 near miss) |
  | Piezas | 6 ×6 | 8 | ≥ 4 | degree ≤ 6 at p = 17, 23: none |
  | DK rank 2 | 7, 9, 7, 9, 10, 12 | 12 | ≥ 6 | degree ≤ 8: none (1.2·10⁸ candidates, no near miss) |
  | DK (P,2P,4P) | 16, 16, 18, 18, 41, 41 | 28 | ≥ 14 | not searched |
  | DKP (u) | 10, 9, 9, 13, 14, 13 | 11 | ≥ 6 | degree ≤ 7: none (6.5·10⁶ candidates); degree 8: **not run to completion** (stopped after 74 min at the wind-down; no result) |

  Sanity checks: dropping one entry and searching recovers it (DKMS entry a at degree 4, DK rank-2 entry a at
  degree 7, Piezas entry f at degree 6).
* This matches `../honest/REPORT.md`, where each of the 70 regular-extension candidates leaves a
  condition curve of genus ≥ 3 in t. A function-field 7th element would be a genus-0 component of
  such a curve. Higher-degree 7th elements (degree ≥ 7) are not excluded here.

## 5. What this implies for rational septuples

1. **Rational curves in V7.** None was found. Every septuple over Q-bar(t) defined over a number field of
   small degree has an entry of degree ≥ 3 in t [computational; see the caveat in §3]. Septuples invariant under t ↦ −t or under the Klein group are excluded
   up to degree 4 in t, and the Klein-invariant class with entries of degree ≤ 2 in τ (degree 8 in t)
   (searched only at p = 13, 17; the septuples found there are artifacts). The only sextuple-level rational curve of low degree found is the Klein
   sextuple; it needs √−1, has no real points, and has no 7th element of degree ≤ 16. A rational curve
   has ≤ 2 constant entries (§2.2). A family through a fixed rational quadruple needs a base of genus ≥ 5.
2. **Elliptic curves in V7 exist, but not over the reals.** In rStation 21 (rows B, B′ of paper 93) the
   base triple satisfies c(1+ab) − a − b = 2iab. For real a, b, c this forces ab = 0, so **no member of
   that family is a real nondegenerate septuple**. Row B′ (rStation 25) has a hub identity forcing
   (abc)² = −1, which is again impossible over R. Row B″ has all entries in iQ. Row E is defined over
   totally complex fields of degree 24. Its real points lie in E_c ∩ conj(E_c), which I did not compute.
   Together with paper 93's observation, every known positive-dimensional septuple family has no
   (or, for row E, at most finitely many) real points.
3. **Where rational septuples can be.** Under Bombieri–Lang (X₇ is of general type, rStation 151), all
   but finitely many rational points lie on the special set. So far the special set has no positive-
   dimensional component with real points. A rational septuple, if one exists, is therefore expected to
   be an **isolated point**, or a point on a curve of genus ≥ 2. It is not expected to be a member of a
   rational or elliptic family over Q. This supports the strategy shift (fact 21):
   * search: zero-dimensional structured systems whose solutions might be real or rational, the numfield/ angle;
   * disproof: genus ≥ 2 curves (Chabauty) and local arguments.
   It argues against further hunts for one-parameter families, which have now failed in every guise
   searched here and in rStation's genus-one map.
4. **Concrete next steps** (if this angle continues):
   * Compute the real points E_c ∩ conj(E_c) on rStation's row-E curves. They are the only known
     septuple curves not yet shown to be free of real points.
   * Run an unrestricted degree-3 search (normalise a degree-3 entry by its pole set) at ≥ 5 primes.
     This would also settle whether sextuples of degree 3 exist; the minimum degree of a sextuple over
     C(t) is currently known only to lie between 3 (degree ≤ 2 is excluded) and 4 (Klein sextuple).
   * Find 7th elements of the one-parameter families up to the function-field height bound (Manin–Grauert /
     Vojta). This would turn "none of degree ≤ 6–8" into "none at all".
5. **The √−1 pattern also appears in genus 0.** In the linear model (§2.6), x = i(1−s)/(1+s), and the
   cheap special points of the branch arrangement sit at entries in {0, ∞, ±i}. All low-degree families
   found here that are larger than the generic size (sextuples beyond degree 2) use i. I have no proof
   that this is forced; it is a heuristic explanation of the pattern.

## 6. Files

* `REPORT.md` (this file)
* `KleinSextuple.lean`: 15 identities for the Klein sextuple [Lean, CHECK OK], generated by `gen_lean_klein6.py`
* `LinearQuadruple.lean`: the algebraic core of §2.3 [Lean, CHECK OK]
* `QiSeptuple.lean`: rStation 21's Q(i) septuple as 21 "±(rational square)" identities, plus
  distinctness and non-vanishing [Lean, CHECK OK]
* `check_qi_septuple.py`: exact Fraction check of the same septuple
* `ffs2.c`, `fftw.c`, `ext7tw.c`, `fam7.c` with `fam7_prep.py` and `forcing_bounds.py`, `deg1check.py`, `shape13.py`, `analyze2.py`, `inspect_clique.py`,
  `klein6.py`, `klein6_certs.py`, `gen_klein6_modp.py`, `piez7_identify.py`, `klein7.py`, `baseext.c`, `gen_base_modp.py`
* `lit/`: Dujella–Jurasić (`dj.txt`), Filipin–Jurasić (`fj.txt`), rStation papers 20, 21, 25, 43, 44,
  55, 87, 90, 91, 93, 95–98, 100, 114–118, 122, 151 (`lit/rs/`)
* outputs: `ffs2_p*.out`, `tw3e1_p*.out`, `tw2e2_p*.out`, `tw3e2_p*.out`, `piez7_p*_D6*.out`,
  `ext7_klein6_p*_d4.out`, `fam7_sanity.out`, `shape13.out`, `dkms7_*.out`, `dkrank2_7_*.out`, `dkp7_*.out`, `baseq_p*.out`, `baset_p*.out`
