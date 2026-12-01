# piezsurf — the C=0 surface S (Piezas sextuple + common fifth) and curves through the boundary point

**No septuple found.** Every curve through the boundary point P0 that I computed has geometric genus
≥ 13 and is absolutely irreducible. On the cleanest of these curves, every rational point would be a
septuple; searching it up to height 1500 found only ±P0. A search over 1057 Piezas fibres found only
degenerate points. S has Kodaira dimension ≥ 0 (proved). It contains only countably many rational
curves and is expected to be of general type, so rational points are not expected to be dense near P0.

P0 = (a,b,c,d,e,f,x) = (363/680, 136/165, 600/187, 1054/165, −319/2040, 8325/1496, 0), Piezas
parameter r = 21/10 (ad = r²−1, bc = q = (2r−1)/(r−1)², M = abcd = (r+1)(2r−1)/(r−1)).

## 1. Model (re-derived for the pairing ad|bc)

Coordinates on the Piezas board B: r, U = ac, V = ab, a with a² = UV/q, so b = V/a, c = U/a,
d = (r²−1)/a. The cross squares are 1+U (ac), 1+M/U (bd), 1+V (ab) and 1+M/V (cd). The fibre
over r is the abelian surface A_r, an étale double cover of C_M × C_M, where
C_M : W² = 1+Z, T² = 1+M/Z. Then e,f are the Dujella fifths of abcd, using the root
R = r·s·W1·T1·W2·T2 with s = r/(r−1). Next x = (sum of the fifths of abce) − d, so d and x are
the two fifths of abce. S is the divisor `R5(b,d,e,f,x) = 0`. Code: [model.py](model.py) (exact),
[ffmodel.py](ffmodel.py) (F_p, vectorised), [pari_closure.py](pari_closure.py) (PARI, with R as a
`Mod(R, R²−R2)`), [slices.py](slices.py) (slice norms).

* **Elliptic-chain reading.** On E_abc with S = (1/abc, ·) one has d = x(D), e = x(D+S),
  f = x(D−S) and x = x(D+2S). The Piezas condition says exactly X(D) = abc·d = M(s), with
  s = √(bc+1), and gives d = (2s−1)/((s−1)²a). The three non-free pairs are fe (Piezas, 2S-translate),
  dx (2S-translate) and fx (3S-translate). The closure pays dx and fx with one equation.
* **Incidences at P0** (checked exactly, [inc.py](inc.py)). Regular quadruples abce, adef, bcef and
  bdef. Regular quintuples abcde, abcdf, abcex and bdefx, plus adefx and bcefx (the last two only
  because x = 0). G4 is a square for abcd, abce, adef, bcef and bdef. At P0 abce is not Piezas-paired,
  so chain reversal (d↔e, f↔x) does not preserve S through P0. The configuration has no non-trivial
  label automorphism; the only symmetry is the global negation.

## 2. Structure of S (new facts)

1. **Automatic squares; S is "almost" a hypersurface in a rational 3-fold.** On the component Σ ∋ P0,
   ab+1 and bd+1 are squares in the function field, and cd+1 ≡ ac+1 mod squares.
   * Checked on F_p points: 95/95 and 92/95 at p=101 on the fibre r0, and 1468/1468 points of the
     ac-slice at p=1000003 with r varying ([test_ff2.py](test_ff2.py), [autosq.py](autosq.py)).
   * The only square condition left is therefore **ac+1**.
   * In the rational triple parametrisation (a, k=√(ab+1), μ) of [boundary.py](boundary.py), where
     b=(k²−1)/a, α=2(aμ−b)/(b−aμ²), √(ac+1)=1+α, √(bc+1)=1+μα and c=α(α+2)/a, the fourth entry d is
     rational (Piezas). Σ is then birational to a hypersurface in A³: every rational point of it, outside
     the guard locus, is a 7-tuple candidate. P0 is (a,k,μ) = (363/680, 6/5, 170/121).
2. **Decomposition.** S splits into conjugate components under the sign group (T1, W2). The (U,a)-image
   of the fibre at r0 is two absolutely irreducible curves of bidegree (16,16) over Q. Each is even in
   a, they are not swapped by any symmetry, and P0 is on the first. Probably they are S and its e↔f
   relabelling, both of which give septuples. #S_r(F_p) ≈ 8p.
3. **The base is a singular elliptic K3.** E_M: Y² = Z(Z+1)(Z+M(r)) has singular fibres I4 (r=0),
   I2 (r=−1, 1/2) and I2* (r=1, ∞). Euler number 24, so it is a K3, and C_M is 2-isogenous to it.
   * MW(Q(r)) = Z·P1 ⊕ (Z/2)², with **P1 = (−(2r−1), 2(2r−1))**. The rank is exactly 1, so ρ = 20.
   * ellrank over 123 specialisations gave rank ≥ 1 everywhere except r = 2 (M = 9).
   * The liftable section P1+T2 is U = r²−1 = ad, i.e. c = d: the obvious sections are collisions
     ([mw_generic.py](mw_generic.py), [sections.py](sections.py)).
4. **No section of S → P¹_r of small height.** I tried all pairs (U,V) = (mP1+T, m′P1+T′) with
   |m|,|m′| ≤ 4 and T,T′ ∈ E[2], liftable and with UV/q a square in Q(r). None satisfies the closure
   identically, so there is no rational curve of septuples of this kind.
5. **P0 in Mordell–Weil terms.** At r0, E_M(Q) has rank 3, with generators G1 (Z=−124/25),
   G2 (Z=−1116/275) and G3 = P1(r0). The cross products are U0 = ac ≡ G1−G2+G3 and
   V0 = ab ≡ −G1−G2 (mod torsion). The rank jump at r0 is P0 itself, and P0 is on no section pair
   ([p0_mw.py](p0_mw.py)).

## 3. Curves through P0 and their genera

**Method** ([genus_bound.py](genus_bound.py)). Take the plane model F(t,y) of the slice component
through P0, mod 1000003. At t0 with lc(t0) ≠ 0, ord disc_y F ≡ Σ(e_P−1) (mod 2), so
2g−2 ≥ −2·deg_y F + #(odd-order roots). This holds over Q because geometric genus only drops under
reduction. Absolute irreducibility was checked by the average number of F_p points per fibre over 2000
fibres, which is ≈ 1 ([absirr.py](absirr.py)). If a component split into k conjugates, each would still
have genus ≥ 2. The curve on S maps dominantly onto the plane image, so it is at least as large.

| curve through P0 | component (plane, bidegree) | projection: deg / odd branch pts | genus of image | curve on S |
|---|---|---|---|---|
| r fixed (= ad, bc or M fixed; regconf's curve) | (U,a) (16,16) | t=a: 16 / 62 | ≥ 16 | double cover by √(1+U), irreducible: **≥ 31** |
| a fixed | (r,U) (40,16) of norm (76,32) | t=r: 16 / 104 | **≥ 37** | double cover by √(1+U), irreducible (avg 0.94 pts/fibre): **≥ 73** |
| ac fixed (U=495/289) | (r,a) (40,16) | t=a: 40 / 120 | **≥ 21** | isomorphic (all roots automatic) |
| ab fixed (V=11/25) | (r,U) (26,10) | t=r: 10 / 43 | **≥ 13** | cover by a = √(V0U/q) |
| b fixed (=136/165) | (r,a) (38,18) of norm (74,36) | t=r: 18 / 124 | **≥ 45** | cover by √(1+U), U=aq/b |
| a/c, d fixed | see §7 | | | |

Fixing ad, bc or M only reproduces the fibre r0, or a fibre not containing P0 (r = 21/32 for bc). The
ac- and ab-slices map onto the genus-1 curves T² = 1+M(r)/U0 and T² = 1+M(r)/V0, and are ramified
over them. Each norm also has a second component, which does not pass through P0. For the slices in table order
(r, a, ac, ab) it has bidegree (16,16), (36,16), (36,16) and (26,10).

## 4. Searches (every hit verified exactly; none is a septuple)

* **ac-slice through P0.** All roots are automatic here, so every rational point is a candidate.
  Every r = n/m with |n|, m ≤ 1500 was tried (2,736,723 values), and for each the rational roots a
  of F_U(r,a) were found. **Only ±P0** turned up ([search_U.py](search_U.py),
  [log_search_U_1500.txt](log_search_U_1500.txt)).
* **All fibres of height ≤ 30** ([fiber_search.py](fiber_search.py)). There are 1057 values of r,
  with rank E_M(Q) = 1, 2, 3 for 541, 476, 40 of them. U runs over the Mordell–Weil combinations
  Σc_iG_i+T that lift to C_M, with |c_i| ≤ 3 in pass 1 and ≤ 6 (≤ 4 for rank 3) on the 516 rank-≥2
  fibres in pass 2. In total 115,460 pairs (r,U) were tested by finding the rational roots a of the
  full fibre norm H_r(U,a), covering both labellings. **Only guard points** were found:
  * r=21/10: P0, x=0.
  * r=1/6: e=x=0.
  * r=11/3: e=0, x=b.
  * r=−7 and r=7/8: e=f=0.
  * r=13/12: a=d=e, c=f=x.
  * r=25/28: f=a, x=0, giving (−27/364, 416/63, 539/52, 689/252, 119/117, −27/364, 0).
  * r=−29/20: a=d, c=f.

  Logs: [log_fiber_search.txt](log_fiber_search.txt), [log_fiber_search2.txt](log_fiber_search2.txt).
* **Q(r)-sections** (§2.4): none.

## 5. Kodaira dimension and density

* **κ(Σ) ≥ 0, proved.** The map Σ → 𝓔, (r, U-point), is generically finite onto the K3 𝓔, so
  K_Σ = (ramification divisor) ≥ 0. A rational curve in B maps to rational curves in both K3 images
  (U- and V-points), and fibres of B → 𝓔 are genus-1 curves. So B contains only countably many
  rational curves, and Σ is not uniruled.
* K_Σ·Σ_r = 2g(Σ_r)−2 ≥ 60 on every fibre. So κ = 0 is impossible unless the horizontal
  ramification curve of Σ → 𝓔 consists of exceptional rational curves. κ = 1 would need an elliptic
  fibration on Σ whose fibres map isogenously onto an elliptic pencil of both K3s.
* **Expected κ = 2 (general type).** Σ is a branched cover of a K3, ramified in ≥ 60 points on every
  fibre, and fibred in curves of genus ≥ 31 inside abelian surfaces. Under Bombieri–Lang, Σ(Q) lies on
  finitely many curves of genus ≤ 1 plus a finite set. So **rational points are not expected to be
  dense near P0.** A septuple on S would be a sporadic point or lie on a special low-genus
  multisection, and none of the natural ones exists (§3–4).

## 6. Dead ends (precise)

* Q(r)-sections of S from the rank-1 Mordell–Weil group of the K3 (|m| ≤ 4): none.
* Curves through P0 obtained by fixing r (ad, bc, M), a, ac, ab or b: absolutely irreducible, with
  genus ≥ 31, ≥ 73, ≥ 21, ≥ 13 and ≥ 45 on S respectively.
* Rational points on the ac-slice up to height 1500, and on 1057 fibres via small Mordell–Weil
  combinations: guards only.
* Boundary curve Z0 = S ∩ {x=0}: on it abce and bdef are regular, d = x(P0′−2S) on E_abc, and
  Piezas reads abc·d = M. The naive 3-variable elimination in (a,k,μ) overflowed a 2 GB PARI stack, so
  it was not computed. It never yields septuples. Tangent-plane sections at P0 were not computed;
  each costs as much as the a-slice (a (76,32) bivariate factorisation, about 45 CPU-min mod p).

## 7. Pending at report time

The a/c-slice (norm bidegree (76,40) in (r,a)) and the d-slice (norm (80,32) in (r,U)) did not
finish their bivariate factorisation mod p within the 90-minute limit, so they have no genus bound.
Every completed slice behaves the same way: two components, the P0 one absolutely irreducible with
genus ≥ 13.

## Reproduction

* `../venv/bin/python slice_full.py <r|U|V|a|a/c|d|b|c|bd|cd> [p]` builds the slice mod p, factors
  it, saves the P0 component and prints the genus bounds. `slice_full2.py` takes the squarefree part
  first, and `slice_Q.py` works over Q.
* `search_U.py H` searches the ac-slice. `fiber_search.py H B all MINRANK` is the global fibre search.
* `sections.py` checks Q(r)-sections, `mw_generic.py` and `p0_mw.py` cover Mordell–Weil, and `inc.py`
  checks the P0 incidences.
