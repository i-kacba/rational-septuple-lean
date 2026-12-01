# Local and structural necessary conditions for a rational Diophantine septuple

Agent: local-constraints (real place, p-adic, global combination). Folder: `ROOT/local/`.
All tuple checks use exact `Fraction` arithmetic. No septuple was found, and none was looked for:
this work derives constraints only.

## 0. Summary

1. **No local obstruction can exist, so no cheap filter exists (Theorem 9).** Take any rational
   Diophantine m-tuple X. At every place v, every e ∈ Q_v with 0 < |e|_v small enough is a local 7th
   element, and e = 0 is a rational point of the extension curve. So every known sextuple passes every
   local (real or p-adic) 7-element constraint, at all places at once, and the Brauer–Manin set is
   non-empty. Excluding a 7th element of a given sextuple therefore needs global methods
   (Chabauty / Mordell–Weil sieve plus a height bound). Checked: none of the 2015 known sextuples
   violates any constraint below.
2. **Complete 2-adic classification (Theorem 2, the "zone rule").** Let k = −min v_2 > 0.
   Then every entry has v_2 ≥ k+3 (these are free) or v_2 ∈ {−k, −k+2, …, k}. The middle entries
   obey explicit rules on valuations and square classes. The cases min v_2 ≥ 0 are even simpler:
   at most one entry with v_2 = 1; at most two 2-adic units, and then everything else is in 8Z_2.
   The rule is proved by hand (necessity and an explicit construction). It agrees with an exact
   decision procedure on all **480,681** valuation multisets of size 2–7 in [−7, 10].
3. **Complete odd-p classification (Theorem 3).** Let p^k be the largest power of p in any
   denominator. Then every entry with v_p < k lies in **one** square class of Q_p^* (that of the
   most-divided entry). For p = 3 there is the extra rule that no two such entries have opposite
   valuations. For p ≥ 5 there are no further constraints. Verified exactly on all 116,265
   multisets for p = 3 in [−6, 7] (p = 5, 7, 11: §5.3).
4. **Unit counts (Corollary 4).** At most two entries are 2-adic units, and at most two are 3-adic
   units. If two entries are 2-adic units, every other entry lies in 8Z_2 and their product z has
   1+z ∈ Q_2^2. If two entries are 3-adic units, every other entry lies in 3Z_3 and 9 | 1+xy.
   So every septuple has ≥ 5 entries with 2 | num·den, ≥ 5 with 3 | num·den, and hence ≥ 3 with
   6 | num·den. For p ≥ 5 the number of units is unbounded locally.
5. **Regular sub-tuples are pinned by 2- and 3-adic data (Theorem 5).** This generalises rStation
   paper 1, Thm 3, from the ab = −1 unit-anchor case to every tuple. If min v_2 ≥ 2, or if there is
   exactly one 2-adic unit and everything else is in 8Z_2, the tuple has **no** regular
   triple/quadruple/quintuple at all. If min v_2 = 1, every regular sub-tuple contains the unique
   entry with v_2 = 1. With two 2-adic units, every regular sub-tuple contains both. For odd p:
   if p divides every numerator, there are no regular sub-tuples. If min v_3 = 0, every regular
   sub-tuple contains a 3-adic unit.
6. **Real place (Theorem 1).** X ↦ −X is a symmetry. The only real condition is
   max(X)·max(−X) ≤ 1, so every count of negatives 0…7 is locally possible. In a mixed-sign tuple,
   all entries of one sign lie in [−1, 1].
7. **Global: a correction and a rank statement.** CONTEXT.md fact 4 was **wrong as originally stated** (now corrected in CONTEXT.md, 14:10 UTC)
   (already sent to the parent). The correct statement: d is compatible with {x,y,z} iff
   P_d − P_0 ∈ 2E(Q). With this: every triple curve of a Diophantine quintuple has positive rank
   (Theorem 8), so all 35 triple curves of a septuple do. Hilbert reciprocity gives no constraint
   (§8.3).
8. **Degenerate case (§7).** For p ≡ 3 (mod 4) with v_p(a) = 0, no c_i has negative valuation.
   For p = 3 with v_3(a) = 0, all c_i ∈ 3Z_3, and every regular sub-tuple contains a or −1/a. This
   is the 3-adic analogue of paper 1's 2-adic Thm 1/3. All 233 generated degenerate quintuples and
   paper 1's example satisfy everything.

How to use these when searching. Statements 2–5 are shape restrictions. They are valid for every
septuple and can be applied as O(1) prefilters on candidate entries, or on partial tuples, before
any square testing. Statement 5 tells regular-extension searches which local sectors are dead:
for example, a construction that only produces 2-adically small entries cannot be regular.
Statement 1 tells everyone not to look for local or congruence filters for the extension of a
**given** tuple: none can exist.

---

## 1. Conventions

A *local Diophantine set* over a field K ⊇ Q is a finite X ⊂ K^* with 1+xy ∈ K^2 (0 allowed) for
distinct x, y ∈ X. A rational septuple is a local Diophantine set over R and over every Q_p.
For x ∈ Q_p^*, write x = p^v u with u a unit. For p odd, χ(u) is the Legendre symbol of u mod p.
The *level* of x is v = v_p(x), and for a pair, s = v(x)+v(y).

**Lemma 0 (pairwise criteria).** Put z = xy.
- p odd: if s > 0, always compatible. If s < 0, compatible iff s is even and χ(u_x u_y) = 1,
  i.e. x/y ∈ Q_p^{*2}. If s = 0, compatible iff 1+z ∈ Q_p^2. For that it is necessary that
  1+z mod p is a square, and that z ≡ −1 (mod p^2) whenever z ≡ −1 (mod p).
- p = 2: if s ≥ 3, always compatible. If s ∈ {1, 2}, never (1+z ≡ 3 mod 4, resp. 5 mod 8).
  If s is odd and negative, never. If s = −2, compatible iff u_x u_y ≡ 5 (mod 8), i.e.
  x ∈ 5y·Q_2^{*2}. If s ≤ −4 is even, compatible iff u_x u_y ≡ 1 (mod 8), i.e. x/y ∈ Q_2^{*2}.
  If s = 0, compatible iff z ∈ −1+(2Z_2)^2, i.e. z = −1, or z ≡ 3 (mod 32), or z ≡ 15 (mod 128),
  or (z ≡ −1 mod 64 and deeper conditions). Necessary: z ≡ 3 (mod 4).

Proof: standard. For s < 0, write 1+z = z(1+1/z) with 1+1/z a 1-unit; it is a square for odd p,
and also for p = 2 once v(1/z) ≥ 3. For s = −2 at p = 2, 1+z = (4z+4)/4. ∎

## 2. Real place

**Theorem 1.** Over R the condition is xy ≥ −1. Since (−x)(−y) = xy, X ↦ −X preserves
Diophantine tuples, so the sign patterns with j and 7−j negatives correspond. For a mixed-sign X,
put P = max X and N = max(−X). The whole real condition is **P·N ≤ 1**: every other mixed pair
xy has |x| ≤ P and |y| ≤ N. So min(P, N) ≤ 1, i.e. all positives or all negatives lie in [−1, 1].
Equality P·N = 1 holds iff the extreme elements form the degenerate pair {a, −1/a}. Then every
other entry lies in the open interval (−1/a, a) (a > 0), as in rStation paper 2.
Every count of negatives 0…7 occurs locally (take tiny entries). Known sextuples have 0, 1, 2, 3
or 4 negatives (826/359/495/332/3). No further real constraint exists. The real condition on the
triple curves (E(R) components) is equivalent to the pairwise one.

## 3. The 2-adic zone theorem

Write a 2-adic unit as u ≡ σ·τ (mod 8) with σ = ±1 (σ ≡ u mod 4) and τ ∈ {1, 5}. Lemma 0 then
reads: **s ≤ −4** means σ, τ are equal; **s = −2** means σ equal and τ different; **s = 0** means
σ different (plus a deep condition); **s ∈ {1, 2}** or odd s < 0 is impossible; s ≥ 3 is free.

**Theorem 2.** Let X ⊂ Q_2^* be finite with valuation multiset V and m = min V. X can be a local
Diophantine set (for suitable units) **iff**:
- m ≥ 2: always.
- m = 1: exactly one entry has v = 1 (all others ≥ 2).
- m = 0: at most two entries have v = 0, and all others have v ≥ 3. Two units must have
  u u' ≡ 3 (mod 4), i.e. one is ≡ 1 and the other ≡ 3 (mod 4).
- m = −k < 0: every entry has either v ≥ k+3 (the *free zone* H, compatible with everything) or
  v ∈ {−k, −k+2, …, k} (the middle M). For **k = 1**, M has at most two entries at level −1 (their
  classes differ by 5) and at most one at level 1. For **k ≥ 2**, split M into
  B = level −k (any number), I = levels in (−k, k−4], J = level k−2, T = level k. Then:
  1. no two entries of I have levels summing to −2, 0 or 2;
  2. if J ≠ ∅, all I-levels are ≥ 6−k; and |J| ≤ 1 when k ∈ {2, 3};
  3. if T ≠ ∅, no entry lies at level 2−k.

  Square classes are then forced. B ∪ I all have one class c. J has class 5c. T has σ opposite
  to c's and τ free. H is free.

*Proof of necessity.* A min-level x pairs with y at s = v(y)−k, which must be even ≤ 0 or ≥ 3.
That gives the H/M split, and anything with v ≥ k+3 has s ≥ 3 with every entry. Every
non-T element of M pairs with x at s ≤ −2, so it has σ = σ_c. Two non-T entries at s = 0 would
need opposite σ, which is impossible. s = 2 is always impossible. τ: levels ≤ k−4 have τ_c, and
level k−2 has τ ≠ τ_c. So two entries of I at s = −2 would need different τ, which is impossible.
That proves (1). A J-entry pairs with an I-entry at s ∈ {0, 2} exactly when the I-level is 2−k or
4−k, which proves (2). J-J pairs are at s = 0 (k = 2) or s = 2 (k = 3). (3) is the case s = 2.
For k = 1: three entries at level −1 would need pairwise different τ, and two entries at level 1
have s = 2.

*Proof of sufficiency (construction).* For k ≥ 2: B entries have units ≡ 1 (mod 32), I entries
≡ 1 (mod 8), J entries ≡ 5 (mod 8), T entries ≡ 3 (mod 32), so every B×T product is ≡ 3 (mod 32)
and 1+z = 4·(1 mod 8). H is arbitrary. Every pair is then checked by Lemma 0. For k = 1: use
units 1, 5 at level −1 and 3 at level 1 (3 ≡ 3 mod 32, 15 ≡ 15 mod 128). For m = 0: use 1 and 3.
∎

*Computer verification* (`patterns.py`, `verify_rules.py`). For each multiset, feasibility is
decided independently of the rule. **False** means an exhaustive search over unit residues
mod 32 under the necessary conditions of Lemma 0 found nothing. **True** means an explicit
witness was built from residues mod 128 under sufficient conditions and then checked with exact
Q_2-square tests. All 480,681 multisets of size 2–7 with entries in [−7, 10]: 38,784 feasible and
441,897 infeasible, with **zero disagreements** with Theorem 2 and zero undetermined cases.

**Corollaries at p = 2** (any rational Diophantine tuple):
- at most one entry with v_2 = 1, at most two with v_2 = −1, and at most two with v_2 = 0;
- if the largest 2-power in a denominator is 2^k (k ≥ 1), every entry has v_2 ≥ k+3 or
  v_2 ≡ k (mod 2) with |v_2| ≤ k. Example: with k = 2 (679 of the 2015 known sextuples),
  v_2 ∈ {−2, 0, 2} ∪ [5, ∞); at most one entry has v_2 = 0, and v_2 = 0 and v_2 = 2 never
  occur together;
- if all denominators are odd, then either all numerators are even with at most one ≡ 2 (mod 4),
  or there are ≤ 2 odd numerators and all others are divisible by 8.

## 4. The odd-p zone theorem

**Theorem 3.** Let p be odd, X ⊂ Q_p^* finite with valuation multiset V and m = min V.
- m > 0: always feasible.
- m = 0: for p = 3, at most two units (residues 1 and 2 mod 3). For p ≥ 5, any number.
- m = −k < 0: every entry with v < k (the *C-zone*) lies in the square class C of a min-level
  entry, so v ≡ k (mod 2) and its χ is the same. Entries with v = k satisfy a unit condition
  with each min-level entry. Entries with v > k are free.
  **For p = 3 only:** no two C-zone entries have valuations summing to 0. In particular, at most
  one 3-adic unit when m < 0. Moreover, for p = 3 every v = k entry has χ = −χ(C).
  For p ≥ 5 there is no further condition.

*Proof.* Necessity: pair with a min-level entry (Lemma 0). At p = 3, two C-zone units at s = 0
have a QR product z ≡ 1, so 1+z ≡ 2 is not a square. A top-level unit t needs u_t·u_b ≡ 2
(mod 3) and in fact ≡ 8 (mod 9).
Sufficiency: at p = 3, take C-zone units ≡ 1 (mod 27) and top units ≡ 8 (mod 27); then
1+z = 9·(1 mod 3). For p ≥ 7, give every entry a unit ≡ g (mod p), where 1+g² is a nonzero QR
(the hyperbola y² − x² = 1 has ≥ p − 5 > 0 such points). For p = 5, give every entry the unit
ι(1+25s_j) with ι² ≡ −1 to high precision and s_j ≡ 2 (mod 5). Then
1+u_j u_l = −25(s_j+s_l+25 s_j s_l), with valuation 2 and unit part ≡ 1 (mod 5). ∎

Verification (exact, same method with residues mod p² / p³): p = 3, all 116,265 multisets of
size 2–7 in [−6, 7] give 19,712 feasible, 96,553 infeasible, 0 disagreements. p = 5, 7, 11: §5.3.

**Global form.** For every odd prime p and every rational Diophantine tuple: if p^k (k ≥ 1)
is the largest power of p in any denominator, then every entry with v_p < k (including every
entry with p ∤ num·den) has v_p ≡ k (mod 2) and the same quadratic character of its p-free part.
In particular, **all entries whose denominators are divisible by p lie in a single square class
of Q_p^***. **If k is odd, no entry is a p-adic unit**, and the same holds for p = 2 by
Theorem 2. Then p (resp. 2) divides the numerator or the denominator of every entry.

## 5. Unit counts, product congruences, verification on data

**Corollary 4.** In any rational Diophantine tuple:
(a) at most two entries are 2-adic units. If there are two, x, y, then 1+xy ∈ Q_2^2 (so
xy ≡ 3 mod 32 or xy ≡ −1 mod 16), min v_2 = 0, and **every other entry lies in 8Z_2**;
(b) at most two entries are 3-adic units. If there are two, then xy ≡ −1 (mod 9), min v_3 = 0,
and every other entry lies in 3Z_3;
(c) for p ≥ 5, unit cliques are unbounded locally (p = 5 via ι(1+25s), p ≥ 7 via units
≡ g (mod p) with 1+g² a nonzero QR). So no unit bound exists at p ≥ 5.
(d) Remark, from Theorem 5 below: if min v_p ≥ 0 and no p-adic unit of X is ≡ ±2 (mod p), then
every regular sub-tuple contains at least two p-adic units.

Proof: Theorems 2 and 3. With m < 0, at most one unit (2-adic: level 0 is J or I; 3-adic: the
C-zone rule). ∎

### 5.1 Known sextuples (2015 distinct: Rathbun's 2001 + Gibbs + Dujella mixed + square-denominator + DKMS + Piezas)
`check_data.py` → `logs/check_data.log`. **Zero violations** of Theorems 1–3, Corollary 4, the
2-adic class relations, and the odd-p single-class statement for every prime dividing an entry.
Distributions:
- #2-adic units: 0: 1503, 1: 470, 2: 42. #3-adic units: 0: 1003, 1: 506, 2: 506.
- min v_2: −22 … 1. Mode −2 (679), then −3 (372), −4 (217), −5 (197). min v_2 = 1 in 93 cases,
  min v_2 = 0 in 42 (always with two units), min v_2 ≥ 2 never.
- min v_3: −14 … 0. min v_3 ≥ 1 never.

### 5.2 Almost septuples (93: scout list + Dujella `skoro4.txt`)
Every 6-subset obtained by dropping one end of the failing pair satisfies everything (0
violations). The full 7-sets violate the local rules in many cases: rule2 9, rule3 10, R 7,
class relations at various p. In 60 of 93 the 7-set is nevertheless a local clique at R, 2, 3,
and in 46 at R, 2, 3, 5, 7. The failing radicand is first non-square at p = 2 (15), 3 (15),
5 (6), 7 (9), 11 (8), 13 (13), 17 (13), and later primes ≤ 67.

### 5.3 p = 5, 7, 11 verification
Theorem 3 versus the exact decision procedure, 0 disagreements and 0 undetermined in each run:
- p = 5: all 2994 multisets of size 2–6 in [−3, 4] (1209 feasible / 1785 infeasible).
- p = 7: the same window, same counts.
- p = 11: 455 multisets of size 2–5 in [−2, 3].
- p = 5, size ≤ 7 in [−4, 5]: see §11.

The "k odd ⇒ no p-adic unit" corollary was checked directly: 0 violations. It applies in 815
(p = 2), 980 (p = 3), 986 (p = 5) and 810 (p = 7) of the 2015 sextuples.

## 6. Regular sub-tuples (Theorem 5)

**Lemma E.** Let j ∈ {3, 4, 5} and let x_1, …, x_{j−1} be the parents of a regular j-th element y:
y = x_1+x_2 ± 2r, or the AHS fourth, or Dujella's fifth. If all parents lie in 4Z_2, then
v_2(y) = 1. If all lie in pZ_p (p odd), then y ≡ ±2 (mod p).
*Proof.* Every pairwise radicand is ≡ 1 (mod 16), resp. (mod p), so the square roots are units
≡ ±1. The non-radical part has valuation ≥ 2, resp. ≥ 1, and the radical term is 2·unit. For the
fifth, abcd − 1 is a unit, so the exceptional formula (abcd = 1) never applies. ∎

Regularity is symmetric: R3 = Σa² − 2Σab − 4, R4 and R5 are symmetric. So any j−1 members of a
regular j-sub-tuple can serve as parents.

**Theorem 5.** Let X be a rational Diophantine tuple and S ⊂ X a regular triple, quadruple or
quintuple.
- (R2a) If min v_2(X) ≥ 2: impossible, so X has no regular sub-tuples.
- (R2b) If min v_2 = 1: S contains the unique entry with v_2 = 1.
- (R2c) If min v_2 = 0: with one 2-adic unit, impossible; with two, S contains both.
- (R2d) If min v_2 < 0: if j−1 members of S lie in 4Z_2, S contains an entry with v_2 = 1. That
  is only possible when min v_2 is odd (Theorem 2).
- (Rp) If j−1 members lie in pZ_p, the last is ≡ ±2 (mod p). If p divides every numerator and
  no denominator, X has no regular sub-tuples. If min v_3 = 0 (≤ 2 units), S contains a 3-adic
  unit.

*Proof.* In (R2b) and (R2c) every other entry lies in 4Z_2 (resp. 8Z_2). If S omits the named
entries, at least j−1 members lie in 4Z_2, and Lemma E forces an entry with v_2 = 1 that X does
not have. ∎

Check (`check_regular.py`): all regular sub-tuples of all 2015 sextuples were found exactly via
R3/R4/R5 = 0, with **0 violations**. Sectors: min v_2 < 0 in 1880 (4 of them have no regular
sub-tuple at all), min v_2 = 1 in 93, and min v_2 = 0 with 2 units in 42. Exactly as Theorem 5
predicts, **no known sextuple lies in a sector where regular sub-tuples are forbidden**
(min v_2 ≥ 2, a single 2-adic unit, min v_3 ≥ 1). This matches the fact that all known
sextuples except 4 contain regular sub-tuples. Consequence for searches: septuples in those
sectors (all entries 2-adically or p-adically "small") must be **totally irregular**, so no
regular-extension construction can reach them.

## 7. Degenerate case {a, −1/a, c_1, …, c_5}

Theorems 2–5 apply, because the pair a, −1/a sits at levels ±k with the s = 0 condition met by
1 + a(−1/a) = 0. Specialisations, swapping anchors so that k = v_p(a) ≥ 0:
- **p = 2:** this reproduces rStation paper 1, Thm 1. k = 0 gives c_i ∈ 8Z_2. k = 1 gives at most
  one c at level −1 and all others in 16Z_2. Theorem 2 also shows that m = −1 is forced when
  k = 1.
- **D1 (p ≡ 3 mod 4):** an entry below level −k would need both ax and −x/a to be squares, so
  −1 would be a square. Hence min v_p = −k. If v_p(a) = 0, every v_p(c_i) ≥ 0.
- **D1' (p = 3, v_3(a) = 0):** a and −1/a are the two 3-adic units, so every c_i ∈ 3Z_3
  (Corollary 4b). By Theorem 5 (Rp), every regular sub-tuple of size 3–5 contains a or −1/a.
  This is weaker than paper 1's 2-adic "both anchors", because a 3-adic regular extension of
  small parents is a unit and could be an anchor.
- **D2 (odd p, k ≥ 1):** every c with v_p(c) < k has v_p(c) ≡ k (mod 2) and c ∈ −a·Q_p^{*2}.
  For p = 3, no two such c have opposite valuations.
- No local obstruction on T (a = −1/T) exists: c(t) → 0 as t → ±1/T, and 1/T ∈ G. Locally, every
  T admits 5 tiny c's (Theorem 9).

Test (`degenerate.py`): 233 degenerate quintuples {a, −1/a, c(t), c(s), c(1/(Tts))} were
generated for T = n/d with n ≤ 12 and d ≤ 7 (`degenerate_quintuples.txt`), plus paper 1's
irregular example. 0 violations of D1, D1', D2, paper 1 Thm 3, Theorem 5, and the zone rules.
Sectors (v_2(a)=0, v_3(a)=0): (T,T) 28, (F,T) 64, (T,F) 62, (F,F) 79.

## 8. Global structure

### 8.1 Correction of CONTEXT fact 4 (sent to parent; CONTEXT.md now agrees)
On E: Y² = (xX+1)(yX+1)(zX+1) with O at ∞, the monic model x' = xyz·X has 2-descent image
(yz(xX+1), xz(yX+1), xy(zX+1)). Hence: **d is compatible with {x,y,z} ⟺ P_d − P_0 ∈ 2E(Q)**,
with P_0 = (0, 1). This is DKMS's T − P' ∈ 2E′. In particular
−1/x is compatible ⟺ T_x − P_0 ∈ 2E(Q), which is **not** 4-torsion.
Exact checks (`fact4_check.py`, `fact4_check2.py`):
- {1,3,8} with d = 120: P_d ∉ 2E, P_0 ∉ 2E, P_d − P_0 ∈ 2E.
- Paper 1's degenerate quintuple {1/7, −7, c1, c2, c3}: elltors = Z/2×Z/2 on all three curves
  E_{1/7, ci, cj}. So "every E_{a,ci,cj} has torsion ⊇ Z/2×Z/4" is false, and the deduction
  "the DKMS Z/2×Z/6 mechanism cannot act on triples containing a or −1/a" is unproven.
- Dujella–Soydan's Z/2×Z/4 statement concerns a different curve,
  y² = x(x+(b−a)(d−c))(x+(c−a)(d−b)), attached to a quadruple.

### 8.2 Theorem 8 (positive rank)
Let {a,b,c} be a rational Diophantine triple and C = P_0 + 2E(Q) the coset whose points give the
extensions. C is closed under negation, since −P−P_0 = −(P−P_0) − 2P_0. It contains the two
distinct points ±P_0 (y = 1 ≠ 0).
If rank E(Q) = 0, then C ⊂ E_tors = Z/2 × Z/2n (n ≤ 4) and |C| = n:
- n = 1 contradicts ±P_0 ∈ C;
- n = 2 gives C = {±P_0}, so no extension;
- n = 3 gives the third point 2-torsion, so only a degenerate extension;
- n = 4 gives either one pair ±R (one extension) or two 2-torsion points. Those are two
  degenerate extensions −1/a and −1/b, which cannot coexist (fact 1).

Hence a rank-0 triple has at most one extension. **Every triple inside a Diophantine quintuple,
honest or degenerate, has rank ≥ 1, and so do all 35 triple curves of a septuple.** Sanity
check: PARI ellrank lower bound ≥ 1 for 200 random triples from known sextuples
(`rank_check.py`; torsion Z/2×Z/2 in 199, Z/2×Z/6 in 1). This is mild. Parity / root-number
considerations would only add "rank ≥ 2 when w = +1", conditionally on the parity conjecture.

### 8.3 Hilbert symbols / product formula
The pair data are the square classes of the x_i and the squares r_ij². The candidate symbols
(x_i, x_j)_v, (x_i, r_ij ± 1)_v and (x_i x_j, −1)_v satisfy reciprocity automatically for any
rationals. (−x_i x_j, 1+x_i x_j) = 1 is trivial because 1+x_i x_j is a square. Example: 3·5+1 = 16
while (3,5)_3 = (3,5)_5 = −1, so compatible pairs do not force symbols. Every global square class
contains arbitrarily small elements at every place, so local patterns impose no condition on the
global classes. **No parity constraint was found.** Nothing beyond Theorems 1–3 comes from
reciprocity.

### 8.4 Theorem 9 (no local or Brauer–Manin obstruction to extension)
Let X be a rational Diophantine m-tuple and C_X: {x e + 1 = y_x², x ∈ X} the curve of
(m+1)-th elements. Then:
(i) for each place v there is ε_v > 0 with every e ∈ Q_v, 0 < |e|_v < ε_v, admissible:
1+xe lies in 1+8Z_2 (v = 2), in 1+pZ_p (v = p odd), or is > 0 (v = ∞), for all x ∈ X;
(ii) (e, y) = (0, ±1, …) is a rational point of C_X.
Hence every local necessary condition for (m+1)-sets, restricted to m of the entries, holds for
every m-tuple; C_X(A_Q) ⊇ C_X(Q) ≠ ∅; and the Brauer–Manin set is non-empty.
**Consequence for item 4: no known sextuple can violate a local 7-element constraint; none
does.** Ruling out a 7th element needs global input: Chabauty, a Mordell–Weil sieve that
separates e from the rational point e = 0, or a height bound. That is the route rStation
papers 15, 109 and 152 took.
The same argument (all entries tiny) shows that there is no local obstruction to septuples at
any finite set of places at once.

### 8.5 What local data does give for a 7th element
`seventh.py` → `seventh_element_local.txt`. For each sextuple and p ∈ {2, 3, 5, 7}, it lists the
exact set of admissible v_p(e): always {v ≥ hi} ∪ (finite low set), with hi = 3 − min v_2 or
1 − min v_p. The low set is empty, so e is forced into the high zone, for p = 2 in 233 sextuples
(hi = 2: 93, 3: 42, 4: 98), p = 3 in 506 (hi = 1), p = 5 in 400, p = 7 in 179. 45 (sextuple, p, v)
cells are undetermined at the computed precision; they involve deep s = 0 conditions.
Reading the numbers:
- hi = 2: exactly the 93 sextuples with min v_2 = 1.
- hi = 3: exactly the 42 with two 2-adic units, where Corollary 4a forces e ∈ 8Z_2.
- hi = 4: all 98 with min v_2 = −1.
- p = 3: exactly the 506 sextuples with two 3-adic units, where Corollary 4b forces e ∈ 3Z_3. Use this
as a sieve for searches over e = n/d (for example, 16 | n forced), not as an extendability test.

## 9. Dead ends (recorded so nobody repeats them)

- Local or congruence filters for "can this sextuple extend": impossible in principle
  (Theorem 9).
- Bounding the number of p-adic units for p ≥ 5: unbounded (explicit constructions in §4).
- Hilbert reciprocity / product formula on the 21 pair values: no constraint (§8.3).
- Local constraints on T in the degenerate parametrisation: none (tiny c's near t = ±1/T).
- "At least k entries have v_2 < 0": false locally. Tuples entirely in 4Z_2 are local cliques of
  any size. Globally such a septuple would have to be totally irregular (Theorem 5); that is the
  only consequence.

## 10. Files

- `lsq.py`: exact Q_p square tests and data loaders.
- `patterns.py`: necessary/sufficient residue conditions, exact pattern decision, rule2/rule_odd.
- `verify_rules.py`: rule versus exact enumeration (logs/rule{2,3,5,7,11}.log).
- `check_data.py`: all constraints on 2015 sextuples and 93 almost septuples
  (logs/check_data.log).
- `check_regular.py`: Lemma E / Theorem 5 on all regular sub-tuples of the sextuples.
- `degenerate.py`: degenerate quintuple generator and D-tests.
- `seventh.py`: admissible local valuations of a 7th element (seventh_element_local.txt).
- `fact4_check.py`, `fact4_check2.py`: correction of fact 4. `rank_check.py`: Theorem 8 sanity.

Run with `ROOT/venv/bin/python -u <script>` from `ROOT/local/`.

## 11. Verification log for p = 5, size ≤ 7
p = 5, all 19,437 multisets of size 2–7 in [−4, 5] (`logs/rule5_n7.log`): 5396 feasible and
14,036 infeasible agree with Theorem 3. 5 patterns hit the 20 s search timeout:
(−4,−4,−4,−4,0,0,0), (−4,−4,−2,−2,0,0,0), (−4,−4,−4,−2,0,0,0), (−4,−2,−2,−2,0,0,0) and
(−2,−2,−2,−2,0,0,0). Each has three C-zone units. All 5 are settled as feasible by the explicit
proof construction: units ι(1+25(2+5j)) mod 5^12, with ι² ≡ −1, verified with exact Q_5 tests.
Final result: **0 disagreements, 0 undetermined.**
