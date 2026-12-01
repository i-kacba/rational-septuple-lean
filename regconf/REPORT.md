# Structural configurations for a rational Diophantine septuple

No septuple was found. The bounded searches below used exact rational reconstruction. The two new search reductions covered a marked product-minus-one incidence and one six-quadruple incidence. A third reduction isolates the overlap between the DKMS and Piezas constructions. The full mixed incidence problem remains open.

## Scope and counting

Adjoining the square roots of nonzero radicands is a finite cover. It preserves geometric dimension, so `parameters − square conditions` is an arithmetic search heuristic. The table distinguishes proven dimensions from nominal dimensions and linear bounds from exact counts.

**Formalization status.** Every PARI-dependent rank, torsion, factorization, genus, ramification, specialization, or point-search result in this report is **computational, unformalized**. Exact certificates and identities intended for Lean are specified under [Lean statements](#lean-statements). The linked Lean theorems identify the parts already covered in the formal sources.

For nonzero radicands, write `[ij]=[1+x_i x_j]` in the square-class group. Each regular four-set contributes the three equations `[ab]=[cd]` for its three pairings, plus `[ab]+[ac]+[bc]=0`. Each regular five-set contributes an equation `[uv]+[uw]+[vw]+[yz]=0` for each of its ten triple/pair splits, plus the sum over the six pairs in each four-subset. The extra equations follow from the quadratic discriminants in the regularity polynomials. Their rank gives an upper bound on the number of individually independent square tests. A nonzero-radicand product in a forcing proof is essential. The scripts reproduce the discriminant identities directly. [rStation 18, §2](https://rstation.ai/problems/diophantine_septuple/papers/18)

Existing work already enumerates 90 septuple surface classes from regular build orders and 47 minimal relation patterns with all six-element restrictions of cost zero, in the stated size range. The non-degenerate pure orders of minimum cost have three free coordinates and three independent square classes, with generic coordinate-line genus at least 145 in the reported sample. Three excess-dimensional components include a Piezas sextuple with a common regular fourth, a matching-type sextuple with a common regular fifth, and two Piezas sextuples sharing a regular quintuple. These three components have positive-dimensional descriptions with one square class left. They were not recounted here. [rStation 18](https://rstation.ai/problems/diophantine_septuple/papers/18) · [84](https://rstation.ai/problems/diophantine_septuple/papers/84) · [86](https://rstation.ai/problems/diophantine_septuple/papers/86)

## 1. Incidence enumerations

### Regular quadruples

For each omitted vertex, put an edge on the omitted pair inside the remaining six vertices for every regular quadruple. This graph is a forest, has maximum degree three, and has at most four edges. A trivalent vertex forces product −3/4 on the pair of vertices outside its star. All such pairs across the deletions must agree. The fourth-root sum `2(p+q)+2(1+2pq)x` gives the pair-cycle recurrence. A fixed pair carrying a three-cycle also makes the three remaining entries a regular triple, with at most one nonzero regular fourth. This last property rules out two additional blocks through the triangle. I used the six-quadruple upper bound and the arithmetic exclusions of the cited papers. The census independently reproduces the 219 combinatorial rows at size six. [rStation 164](https://rstation.ai/problems/diophantine_septuple/papers/164) · [168](https://rstation.ai/problems/diophantine_septuple/papers/168) · [170](https://rstation.ai/problems/diophantine_septuple/papers/170) · [172](https://rstation.ai/problems/diophantine_septuple/papers/172) · [174](https://rstation.ai/problems/diophantine_septuple/papers/174)

| Four-sets | Deletion bounds | After pair-link filters | Nominal dimension | Histogram of square bounds, `C: count` |
|---:|---:|---:|---:|---|
| 0 | 1 | 1 | 7 | 21:1 |
| 1 | 1 | 1 | 6 | 17:1 |
| 2 | 3 | 3 | 5 | 13:2, 14:1 |
| 3 | 9 | 9 | 4 | 9:2, 10:5, 11:1, 12:1 |
| 4 | 30 | 30 | 3 | 5:1, 6:7, 7:10, 8:10, 9:2 |
| 5 | 88 | 86 | 2 | 2:1, 3:13, 4:24, 5:37, 6:11 |
| 6 | 219 | 214 | 1 | 0:5, 1:28, 2:80, 3:81, 4:19, 5:1 |

The filter here checks only the deletion criteria, pair-link cycles of length four and five, and the five-block triangle obstruction. Other row-specific arithmetic exclusions in the literature still apply. The square tests are before choosing any rooted parametrization.

| Six-block ledger ID | Representative blocks | `C` | Outcome |
|---:|---|---:|---|
| 34214913 | `abcd abeg abfg acdg acef adef` | 0 | Excluded by rStation 75 Appendix B |
| 34220033 | `abcd abfg acfg adef adeg bcde` | 0 | One-dimensional on the ordinary rooted chart, smooth ordinary point modulo 79, genus-7 quotient, bounded negative search below |
| 34220040 | `abef abfg aceg adeg bcde bcdf` | 0 | Smooth ordinary point modulo 83 |
| 34228228 | `abfg acef aceg adeg bcde bcdf` | 0 | Smooth ordinary point modulo 79 |
| 34478080 | `abeg abfg acdg adef bcdg bcef` | 0 | Smooth ordinary point modulo 79 |

For the last three rows the respective samples in label order are `(9,40,11,63,32,22,1)`, `(2,22,24,77,4,47,70)`, and `(21,66,23,55,9,60,28)`. The Jacobian of the six relations has rank six at each sample, and the 21 radicands are nonzero squares. Hensel lifting gives an ordinary one-dimensional local branch in each case. Their rational consistency remains open here. The unique five-block row with bound `C=2` has blocks `abfg aceg adef bcde bcdf`. [rStation 75](https://rstation.ai/problems/diophantine_septuple/papers/75)

### Regular quintuples, DKMS and Piezas

In the seven-vertex graph `G`, join two entries when the complementary quintuple is regular. A quadruple has at most two different regular fifths even when its fifth polynomial is linear or its discriminant vanishes. This gives triangle-freeness. There are 107 unlabeled triangle-free graphs on seven vertices. A realized DKMS orbit gives a three-edge star with omitted vertex at the center and the three orbit entries at its leaves. Conversely, every choice of a center and three neighbors determines such an orbit: the three neighbors give an S-link triangle over the complementary triple, forcing `ord(S)=3`. A realized Piezas incidence occupies a wedge of `G` with its omitted seventh entry at the center. It has one of the three pairings on the four entries outside the wedge, and forces two regular quadruples obtained by adding the two leaves of the wedge to each pair of that pairing. Two pairings at the same wedge would force equality of distinct entries because `ab+cd=ac+bd` gives `(a-d)(b-c)=0`. These rules enumerate the locations of realized mechanisms over each uncolored graph. A triple that satisfies the DKMS torsion polynomial without a complete orbit in the tuple, or a Piezas equality without the two fifths in the tuple, need not appear in this graph marking. [DKMS](https://arxiv.org/abs/1507.00569) · [Dujella–Kazalicki, Prop. 1](https://arxiv.org/abs/1609.06986) · [rStation 40](https://rstation.ai/problems/diophantine_septuple/papers/40)

| Scaffold with arbitrary seventh entry | Geometric or nominal parameters | Formal remaining classes among 21 | Tests after a fully rooted sextuple |
|---|---:|---:|---:|
| DKMS base triple and one generic orbit | 4 | ≤9 | 6 |
| Piezas quadruple and both fifths | 4 | ≤9 | 6 |
| Same DKMS orbit also obtained from Piezas | 3 on an ordinary component if populated | ≤7 | 6 |

The two 4-dimensional counts come from a 2-dimensional torsion-triple locus plus one orbit parameter and the loose seventh entry, or a 3-dimensional Piezas board plus the loose seventh entry. The joint locus reduces the orbit coordinate to two candidates for a fixed paired product and base triple. Formal ranks are 12, 12 and 14, respectively. For any fixed genuine sextuple, the full extension curve has genus 49. The 6 linear radicands have six distinct finite branch points and one at infinity, with inertia two at each. Their product gives the genus-2 quotient usually used for preliminary point searches.

### Quintuple graphs with a marked product-minus-one pair

Here is a replacement for the mistaken torsion obstruction formerly in shared context. In the monic coordinates `U=abc X`, `V=abc Y`, the compatible extender is in `P+2E(Q)` with `P=(0,abc)`. If the opposite anchor extends a triple `{a,b,c}` containing `a`, its point `U=-bc` is two-torsion and lies in this coset. Halving that point itself would require `c(a-b)` and `b(a-c)` to be squares. The quadruple `{3/4, -4/3, 608/867, -1485/1156}` has roots `0, 21/17, 13/68, 13/51, 28/17, 91/289` in lexicographic index order. In the curve of the triple formed by omitting `-4/3`, only the largest of the three real roots could be divisible by two. Its difference from the middle root is `83655/1336336`, which is nonsquare. This is an elementary counterexample to forced 4-torsion.

If an S-link orbit contains a point of order two, reflection identifies its two neighbors, since `T+S=−(T−S)` for `2T=0`. That orbit cannot produce a cycle on distinct abscissas. Thus every four-cycle of `G` in the marked sector contains both anchors. A triple complementary to a 4-cycle cannot contain both anchors because then `S` has order two. If it contains just one, the opposite anchor would be a two-torsion vertex in the orbit. Likewise, a non-anchor vertex of degree at least three can have degree only three, and both anchors must be among its three neighbors. Apply the same argument to each three-neighbor choice. For an anchor-centered DKMS star whose base contains the other anchor, the opposite extender is the omitted vertex. [rStation 40, cycle lemma](https://rstation.ai/problems/diophantine_septuple/papers/40)

The graph induced by the five non-anchors is a matching by uniqueness of a regular fifth through both anchors. Deleting two vertices from a seven-cycle leaves at least three edges on five vertices, which already rules out that cycle. The five- and six-cycle arithmetic exclusions and the seven-vertex path exclusion are inputs from rStation 52 and 132. After these filters the marked graph census leaves the following numbers by edge count. These are necessary incidence shapes, without further rational consistency claims. [rStation 52](https://rstation.ai/problems/diophantine_septuple/papers/52) · [132](https://rstation.ai/problems/diophantine_septuple/papers/132)

| Anchor valuation | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | Total |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Any | 1 | 3 | 8 | 17 | 31 | 42 | 36 | 13 | 5 | 2 | 1 | 159 |
| Absolute valuation 1 | 1 | 3 | 8 | 16 | 29 | 37 | 29 | 9 | 4 | 1 | 1 | 138 |
| Valuation 0 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |

The middle row uses the internal DKMS obstruction below. The last row uses the established fact that a dyadic-unit anchor forces all regular subsets of size 3 through 5 to contain both anchors. [rStation 1](https://rstation.ai/problems/diophantine_septuple/papers/1)

## 2. All regular marks through both anchors

Fix a positive anchor `a` and its opposite `−1/a`. A common neighbor in a rooted tuple has a unique positive rational label `u` with

```text
X(u)=(a²u²−1)/(a(1+u²)),      F(v)=(1+a²)(1+v²).
```

The two anchor conditions are equivalent to `F(u)` square, and the edge between labels `u,v` is equivalent to `F(a u v)` square once both labels attach. To see exhaustiveness, the ratio `(1+aX)/(1−X/a)=a²u²` is a positive square. `X(u)` is strictly increasing in positive `u`, and `X(u)=0` exactly when `u=1/a`. Regular triples, quadruples and quintuples through both anchors are given respectively by

```text
u=a,         uv=1,         a u v w=1.
```

The first comes from the zero-root regular-third formula. The second follows from `X(u)+X(v)=a−1/a` and inversion, and the third from the symmetric quintuple equation `X(u)+X(v)+X(w)+X(u)X(v)X(w)=a−1/a`. An `R4` pair forces its edge, and an `R5` triple forces all three edges by replacement with reciprocal labels. A regular five-set containing one of the regular four-sets through the anchors forces its fifth entry to be zero. [rStation 2, §4](https://rstation.ai/problems/diophantine_septuple/papers/2) · [75, §6](https://rstation.ai/problems/diophantine_septuple/papers/75)

Enumerate the optional marked leaf, a matching of size at most two of `R4` supports, and up to two `R5` triples meeting in one leaf if both are present. The last constraint is the complementary-graph matching, or follows by cancellation in the label products. Up to permuting five labels there are 69 incidence patterns including inconsistent ones. Smith normal form gives a positive rational torus for the proposed equations. In 47 of the 69, the monomials force a zero physical entry. The remaining 22 are geometrically consistent as shown by the ordinary real torus, with one arithmetic exclusion below. Their rational consistency as a septuple is unsettled unless explicitly indicated.

`D` is the exact torus dimension. `A` counts independent anchor square classes, and `C` counts other independent classes after adjoining anchor roots. These counts are exact in the rational function field on each torus chart. Every nonconstant argument monomial is taken up to inversion, with the class for `a` already square. On a primitive monomial ray, a binomial `1+z^(2d)` of maximal exponent has a primitive `4d`-th root of unity that distinguishes it from every lower exponent. Different primitive rays have separate divisors. This gives independence even over the algebraic closure of the constant field. An argument equal to 1 represents the common class of `1+a²` over that field. `D−A−C` gives the heuristic score.

| `R3` leaf | `R4` supports | `R5` supports | D | A | C | Score |
|---|---|---|---:|---:|---:|---:|
| — | — | — | 6 | 5 | 10 | −9 |
| — | — | 123 | 5 | 5 | 7 | −7 |
| — | — | 123 145 | 4 | 5 | 4 | −5 |
| — | 12 | — | 5 | 4 | 9 | −8 |
| — | 12 | 134 | 4 | 4 | 6 | −6 |
| — | 12 | 345 | 4 | 4 | 6 | −6 |
| — | 12 | 134 235 | 3 | 4 | 3 | −4 |
| — | 12 34 | — | 4 | 3 | 8 | −7 |
| — | 12 34 | 135 | 3 | 3 | 5 | −5 |
| 1 | — | — | 5 | 4 | 10 | −9 |
| 1 | — | 123 | 4 | 4 | 7 | −7 |
| 1 | — | 234 | 4 | 4 | 7 | −7 |
| 1 | — | 123 145 | 3 | 4 | 4 | −5 |
| 1 | — | 123 245 | 3 | 4 | 4 | −5 |
| 1 | 23 | — | 4 | 3 | 9 | −8 |
| 1 | 23 | 124 | 3 | 3 | 6 | −6 |
| 1 | 23 | 145 | 3 | 3 | 4 | −4 |
| 1 | 23 | 245 | 3 | 3 | 6 | −6 |
| 1 | 23 | 124 135 | 2 | 3 | 3 | −4, excluded over Q |
| 1 | 23 | 124 345 | 2 | 3 | 3 | −4 |
| 1 | 23 45 | — | 3 | 2 | 8 | −7 |
| 1 | 23 45 | 124 | 2 | 2 | 5 | −5 |

If anchor roots are treated as already supplied, sorting by `D−C` puts the rows with two `R5` marks and no `R3` first (`D−C=0`). Counting the entire cover instead leaves the best anchored scores at −4. The graph- and torus-based censuses do not form a joint exhaustive census of anchored and unanchored relations.

### Two regular quintuples and one crossing regular quadruple

Use labels `x, 1/x, t, 1/(axt), x/(at)`. The two triples with label product `1/a` share the label `t`. After the anchor conditions, the three remaining classes have arguments `t x²`, `t/x²`, and `a t²`. In particular the shared physical entry must be strong, since `X(t)²+1` has the same class as `F(a t²)`. This explains the rank reduction and why the known 19-of-21 configuration of rStation 75 already supplies one of the three remaining conditions.

If the shared label is also the regular triple (`t=a`), strength requires `a⁴−a²+1` square. The corresponding point `(a²,a sqrt(a⁴−a²+1))` lies on `Y²=X(X²−X+1)`. PARI gives rank zero and torsion of order four with nonzero abscissa 1. Then `a=1` and `X(t)=0`. This excludes row `1 | 23 | 124 135` conditional on the **computational, unformalized** rank and torsion calculation. A separate specialization `t=1` forces `2(1+x⁴)` square. The map `(X,Y)=(2x²,2x sqrt(2(1+x⁴)))` to `Y²=X³+4X` again gives rank zero and torsion of order four, with nonzero abscissa 2, in the **computational, unformalized** PARI calculation. It forces `x=1`, hence a collision.

For fixed `x`, set `d=1+x²`. The three necessary conditions `d(1+t²)`, `d(1+x⁴t²)` and `d(x⁴+t²)` square give a genus-5 cover of the `t`-line. The branch count is six, with degree eight; the product quotient has genus two. For fixed `x,t` passing all three individual checks, a valid `a` is equivalent to the four conditions with arguments `a`, `a t²`, `a t x`, `a t/x` and coefficient `d`. Their cover has genus 17 from eight simple branch points and degree 16. Here `t=1,x,1/x` is excluded by the preceding rank argument or a collision. On the product quotient, PARI tested all `0<x<1` of height ≤100 and all finite `t` of height ≤100000. The 3043 fibers returned 30 rational quotient abscissae up to sign, including 18 zeros. None of the 12 nonzero abscissae lifted to the three individual square roots.

The published 19-edge example has shared label `t=875/3944` in this chart. For that fixed label the product of the two unpaid cross-edge classes gives the genus-3 quotient `Y²=(1+t² x⁴)(x⁴+t²)`. At `x`-height ≤1000000 its only finite abscissae were `0,±1`, which cannot be used. This constrains a fixed-label subproblem of the known example. [rStation 75, §6](https://rstation.ai/problems/diophantine_septuple/papers/75)

### Piezas and DKMS marks using the zero pair

If a Piezas board contains the zero pair, the fifth polynomial is a square of a linear polynomial, so it cannot yield two distinct fifths. If the zero pair consists of its two fifths, the two induced regular quadruples force both pairing sums to equal the anchor sum. Write the board labels as `u,1/u,v,1/v`. Then the Piezas relation on its two known pair roots is equivalent to one signed relation

```text
(u+1/u) ± (v+1/v) = ±(a+1/a).
```

Indeed, the reciprocal of the root for `X(u),X(1/u)` equals `(u+1/u)/(a+1/a)`, and the Piezas condition is `1/r ± 1/s=±1`. For any dyadic valuation zero or absolute valuation one of `a`, every attached label has the same absolute valuation as `a`, as follows from the square class of `1+u²`. The three terms have identical valuation, so the signed relation cannot hold. The conclusion concerns the zero pair among the two fifths. The cross placement between the board and a fifth is a distinct case.

For an internal antipodal DKMS orbit, the DKMS triple lies among the five leaves and makes a regular quintuple with both anchors. Write its labels `u,v,w`, so `a u v w=1`. Put `R(z)=z/(1+z²)`. If `p` is the product of the three physical values, `A` their pair sum and `B` their sum times `p`, the DKMS flex polynomial `(3+2A+B)²−4(A+3)(1+A+B+p²)` factors in these labels as

```text
((1+a²)^4/a^4) × ∏[R(u) ± R(v) ± R(w)],
```

with all four choices of the two signs. Thus one of the three positive terms equals the sum of the other two. For `v2(a)=0`, attached labels are 2-adic units and each term `R(u)` has valuation −1. For `|v2(a)|=1`, all terms have valuation 1, since the class of `1+a²` forces `|v2(u)|=1`. Both cases are impossible by the odd number of terms at minimal valuation. This rules out a trivalent non-anchor vertex in `G` in both dyadic sectors. The four independent Pythagorean gates of the internal-antipodal construction with larger valuations are open. [DKMS, Lemma 1](https://arxiv.org/abs/1507.00569) · [rStation 105](https://rstation.ai/problems/diophantine_septuple/papers/105)

## 3. Genus-7 plane quotient of ledger row 34220033

The six blocks are `abcd abfg acfg adef adeg bcde`. Markoff coordinates relative to the physical entry `a` use signed roots `B,C,d,E0,F,G` with `B²=1+ab` and so on. Put `M=1+a²`, `e2=E0²`, and `q=e2−M`. A block containing `a` and three leaf roots `r,s,t` has equation `r²+s²+t² ± 2rst=M`. The signs can be chosen with `F+G=2dE0`, `B+C=2FG`, and `B²+C²+d²−2BCd=M`. For the last sign flip `d` and `E0` together while preserving the earlier equations. Distinctness of the two fourths gives the signed Vieta roots and rules out vanishing root products for the repeated parent triples.

An exact model avoids expanding the quartic coefficients:

```text
Delta(d)=8d³+8d²−2d−1
a²=(-d+2q+1)(-4d³+3d+2q+1)/Delta(d)
M=1+a²,  e2=M+q,  t=d²+q
b_c=4d²e2−2t−M,  b2c2=4t²−2b_c
P(d,q)=Delta(d)²/q × [
    (M−1)(b2c2−d²−e2)²
    −4(M−1+b_c²−b2c2+1)(M−1+(d²−1)(e2−1)) ] .
```

The `M` identity is the last Markoff equation. The expression in brackets is `a⁴ R4(b,c,d_physical,e_physical)` in the original entries. `Delta` has no rational zero and `q=0` means `e_physical=a`. Thus every ordinary rational-rooted configuration maps to this affine quartic. The inverse retains four square tests for `a²`, `e2`, `d²e2−t` and `t²−b_c`, then decodes `F,G=d E0 ± sqrt(d²e2−t)` and `B,C=t ± sqrt(t²−b_c)`. None of these is an independent required pair square class of the original six-block scheme. They arise in decoding the quotient back to signed-root coordinates.

The plane polynomial is irreducible over Q and smooth at the rational point `(0,0)`, which establishes geometric irreducibility. The discriminant in `q`, up to a nonzero constant, is `d²(d−1)^6(d+1)²(2d+1)^4 Delta(d)^4 R18(d)` with `R18` squarefree of degree 18. The `R18` roots are simple ramification. At `d=−1/2` the three finite branches above `q=0` have slope `2/3`, giving ramification index three, while the pole branch is unramified. At `d=0,−1` the only double root has order-two discriminant and is unramified after normalization. At `d=1`, rescaling `q` by `d−1` splits the triple root into three simple branches. The `Delta` fibers have two double roots, both with vanishing first derivative in `d`, so each has discriminant order two and is unramified after normalization. At infinity put `q=d z−d²`; the two double roots `z=±1/2` each separate into simple roots after rescaling around `z` by `1/d`. The total contribution is `18+2`, giving `2g−2=−8+20` and `g=7`.

An exact rooted ordinary sample modulo 79 is `(13,28,38,78,48,15,58)`, at `(d,q)=(15,60)`. The `q` derivative is 73 modulo 79, the four decoding squares are nonzero, and all 21 radicands are nonzero squares. This gives a smooth local point and validates that the ordinary chart is populated geometrically. PARI tested 76,092 signed rational values of `d` of height at most 250 after the ordinary guards. The four rational roots found in those fibers produced no decoded anchor and `E0`; the exhaustive search applies only at this bound.

## 4. Same-orbit DKMS–Piezas incidence

Let `{a,b,c}` be an order-three base and let `d` be one entry of the exterior orbit. Mark the Piezas board `a,b | c,d`. Set `r²=1+ab`, `h=r²−1=ab`, and `m=abc`. Choose the sign of `r` so `1+cd=r²/(r−1)²`, and choose the signed `w` with `w²=4(1+m²)` to encode the two branches of the DKMS polynomial. Directly solving the DKMS equation for `v=a+b` gives

```text
c=m/h,     v=(m²+3h+2−r³w)/(hm),     d=(2r−1)/(c(r−1)²).
```

Converse reconstruction takes the two roots of `Z²−vZ+h` and checks the individual square roots before applying the two regular-fifth formulas. The exclusions `r=0,±1,1/2` remove a zero board pair in the paired positions or a zero entry. A zero rooted board pair elsewhere still needs its own checks and cannot produce two distinct regular fifths.

For fixed `r`, necessary square classes are the following three quadratic polynomials in `w`:

```text
A=w²−4,
B=(w−2r)(w−8r³+6r),
C=w²+(−8r²+4r)w+16r⁴+16r³−28r².
```

`A` recovers `m`, `B` is the class of the splitting discriminant `v²−4h`, and `C` is the class of `(1+ad)(1+bd)`. Factorization also gives `(1+ac)(1+bc)=r²(w−2r)²/(4h²)`. Thus after the three classes and outside the vanishing radicands, the board still requires the individual roots for `1+ac` and `1+ad`. It would lose information to replace these with their product. The three quadratics have six simple, disjoint roots for allowed rational `r` except `r=−1/2`, by their discriminants and pairwise resultants. The rooted three-class cover has genus five, and `Y²=ABC` is a genus-2 quotient. At `r=−1/2` there is a shared root `w=2`. The quotient becomes `Y²=(w+1)(w+2)(w²−4w−8)`, birational to `Y²=X³+12X²+36X+16`, of rank one and rational torsion of order two according to PARI. This quotient alone cannot exclude the exceptional fiber.

A first search took `r>0` and `k>1` of height at most 35, with both signs of `r` used for the Piezas pairing and both signs of `w=k+1/k` used in the DKMS formula. It examined 293,378 `(r,k)` pairs and recovered 473 distinct-entry rooted DKMS triples counted with parameter multiplicity. Only three rooted boards passed, each with one regular fifth equal to zero. For instance the board `{-165/28,−196/33,12/77,−143/84}` has regular fifths `155/924` and `0`. This is a calibration point for the surface, with no extension to an ordinary sextuple by this orbit. The search can be reproduced with `mixed_search.py`; the genus-2 screen is `mixed_quotients.py`.

The genus-2 quotient screen tested all 5,971 allowed signed values of `r` of height at most 70. PARI returned 3,911 finite quotient abscissae with `|w|>2` and height at most 50,000, counted separately by fiber. The three resulting rooted boards again each had a zero fifth. The screen covers the signed chart at those heights and leaves other fibers and higher points open.

An exact pass through Rathbun's 2,001 sextuples found 263 rows with `ord(S)=3`, 421 with an operative Piezas incidence, and no row with both. No row contained a zero pair. The corpus is a bounded and selected sample. Its absence of overlap gives no general exclusion. [Rathbun dataset](https://doi.org/10.5281/zenodo.13362704)

## Reproduction and limits

Use `ROOT/venv/bin/python` with `ROOT` denoting the shared `work` directory. Run the scripts from this directory.

- `anchored.py`, `quintuple_graphs.py`, and `quadruple_graphs.py` reproduce the incidence counts and bounds. `anchored.log` includes the forced-zero rows.
- `identities.py` verifies both regularity discriminants, the label identities, the two rank-zero exclusions, the halving counterexample and the mod-79 control. `six_block_modular.py` checks the smooth modular samples for the four surviving six-block rows with bound `C=0`.
- `cross_search.py 100 100000 50000`, `row_34220033.py --height 250`, `mixed_search.py 35`, and `mixed_quotients.py 70 50000` run the bounded searches. Running `row_34220033.py` without arguments verifies its genus calculation.

The strongest arithmetic conclusions here are the two excluded fibers of the crossing anchored incidence and the dyadic obstruction for internal-antipodal DKMS. Three six-block shapes have smooth local samples and still need rational analyses. Rational points on the surviving anchored components and a global enumeration with all simultaneous unanchored relations also remain open in this report.

## 5. Reflection with regular relations

Let `0` denote the physical value `tau`, and let `12`, `34`, `56` be the three orbits of `i(x)=(tau−x)/(1+tau x)`. The symmetry group on this marked set has 48 permutations. This section uses the requested heuristic `D−C/2`. In the generic reflection chart there are twelve conditions including the three spokes `1+tau x_i`. Parameterize `tau=2t/(1−t²)` and the spokes by `x_i=(r_i²−1)/tau`. This gives a rational four-parameter chart with nine remaining classes and score −1/2. A change of rooted chart can change the count used by this heuristic.

### Single and double regular blocks

For nonzero radicands, the nine remaining classes can be indexed by the three within-orbit edges and the two types of edge between each pair of orbits. Apply the `R4` and `R5` square-class rows from §1 after identifying the reflected edges and imposing the three spokes. Leaving `tau` unrooted during polynomial factorization, each single-block type has one irreducible factor after removing the guard divisors for poles, zero entries, repeated entries and zero radicands. Each has an ordinary smooth local sample. The first table gives all single-block types.

| Mark | D | C upper bound | Score |
|---|---:|---:|---:|
| `R4 0123` | 3 | 6 | 0 |
| `R4 0135` | 3 | 6 | 0 |
| `R4 1234` | 3 | 7 | −1/2 |
| `R4 1235` | 3 | 5 | 1/2 |
| `R5 01234` | 3 | 7 | −1/2 |
| `R5 01235` and automatically `01246` | 3 | 5 | 1/2 |
| `R5 12345` | 3 | 4 | 1 |

For the dependent pair in the table, the induced curve of `{tau,x,i(x)}` has a two-torsion point `T` at physical coordinate `−1/tau`. The translation by `T` acts on the abscissa as `i`: it permutes the four branch places by exchanging infinity with `−1/tau` and exchanging the other two roots. An `S`-link between the other two singles translates to an `S`-link between their mates, because `T` commutes with `S`. Also `T` is divisible by two over Q: the monic root differences at `T` are `i(x)(tau−x)=i(x)²(1+tau x)` and `x(tau−i(x))=x²(1+tau i(x))`. This forces rational four-torsion.

| Two-block types | Unordered orbits | Independent types with `D−C/2 ≥ 0` | Ordinary smooth local branches found |
|---|---:|---:|---:|
| `R4/R4` | 30 | 24 | 24 |
| `R4/R5` | 34 | 29 | 29 |
| `R5/R5` | 14 | 12 | 12 |

The independent rows have `D=2` and `C≤4`. The dependent `01235/01246` orbit is counted in the 14 but has its own row in the first table. There are no other common irreducible factors between distinct regularity numerators on the guarded chart. [Two-block ledger](reflection_pairs_modular.log) lists the 65 qualifying independent combinations, their exact rank bounds and finite-field samples with rank-two Jacobians. Hensel lifting gives the local branches. Their rational points remain open.

Some exact reductions for the low-cost marks use the within-orbit product `p=x i(x)` and sum `tau(1−p)`. For two full orbits with products `p,q`, their regular quadruple condition is `tau²(p−q)²=4(1+p)(1+q)`. With `tau=2t/(1−t²)` and `p+1,q+1` both squares, their root ratio is in `{±t,±1/t}`. For the same two full orbits plus a singleton `z`, the regular quintuple equation is

```text
((1−p q) z − tau(2+p+q))² = 4(1+tau²)(1+p)(1+q).
```

In particular the two fifth values for these two full orbits are already rational functions of their within-orbit roots and the strong root. Direct expansion in elementary symmetric sums proves both identities.

### DKMS and Piezas marks

In the table, a DKMS mark lists the omitted vertex and the three exterior orbit entries. A Piezas mark lists the omitted vertex, two fifths and the matching on their complementary quadruple. These are all orbits of a single mark of each kind under the 48 relabelings. The three regular quintuple equations for a DKMS mark, or the two regular quintuple equations and one Piezas condition, give nominal dimension one. A smooth sample with Jacobian rank three certifies that dimension on its local branch. The Piezas mark's two induced regular quadruples are used for square-class forcing.

| Mark family | D | C bound | Score | Ordinary smooth local branches |
|---|---:|---:|---:|---|
| DKMS `0;123`, `0;135`, `1;023`, `1;034`, `1;035`, `1;345` | 1 | 1 | 1/2 | All six |
| DKMS `1;235` | 1 | 2 | 0 | Yes |
| DKMS `1;234` | 1 nominal | 2 | 0 nominal | Excluded over Q |
| Piezas `0;13;24/56`, `0;13;25/46` | 1 | 0 | 1 | Both |
| Piezas `1;03;24/56`, `1;03;25/46`, `1;34;05/26`, `1;35;04/26` | 1 | 1 | 1/2 | All four |
| Piezas `0;12;34/56`, `0;12;35/46`, `1;02;34/56`, `1;02;35/46`, `1;23;04/56`, `1;23;05/46`, `1;34;02/56`, `1;35;02/46` | 1 | 2 | 0 | All eight |

The excluded DKMS mark `1;234` has base `056`, comprising `tau` and a full orbit. The four-torsion point proved above combines with full rational two-torsion to rule out three-torsion by Mazur's theorem. The surviving marks have the actual finite-field tuples and support relabelings in [the single-mark ledger](reflection_modular.log).

The two `C=0` Piezas rows have ordinary smooth samples `(25,12,41,24,33,23,57)` modulo 67 and `(19,58,13,51,56,70,24)` modulo 79. Their two regular quintuple equations are on `12456` and `23456`, and the Piezas board is `2456`. Section 6 certifies all 21 square roots and excludes both rows over Q₂. It also excludes the reflected DKMS marks and four-cycles by the same valuation analysis.

### Reflection with a zero pair

Uniqueness of the zero pair forces it to be one full reflection orbit. The distinguished `tau` cannot be in the pair since its opposite is the pole of `i`. Choose the positive anchor `a` from that orbit. Solving `i(a)=−1/a` gives `tau=(a−1/a)/2`. Strongness of `tau` then holds by the identity `1+tau²=(a+1/a)²/4`. Its attachment to the zero pair gives `2(1+a²)` square, hence `v2(a)=0`.

In the normalized labels of §2, `tau` has label `1`, and `i` sends `u` to `1/(a u)`. The five labels are `1,u,1/(a u),v,1/(a v)`. The two triples containing `1` and a reflected pair give two regular quintuples through the zero pair. They are exactly the two because any other regular triple of labels either repeats a label or forces the two reflected orbits to coincide. A regular triple of physical entries through both anchors would require a leaf label `a`; its reflected mate would have label `1/a²`. That demands `2(1+a^4)` square and forces `a=1` on the rank-zero curve in §2. Then `tau=0`. A regular quadruple through both anchors and two leaves needs reciprocal labels. A pair involving `1` repeats a label, and a reflected pair itself has product `1/a`. For a crossing reciprocal pair one can take `v=1/u`; the condition on the cross argument `u/v=u²` requires `2(1+u⁴)` square, so `u=1` and there is a collision. No further regular triples, quadruples or quintuples can occur because the dyadic-unit sector forces all such subsets through both anchors. In particular this sector has no realized DKMS or Piezas mark. [rStation 1](https://rstation.ai/problems/diophantine_septuple/papers/1)

| Reflected zero chart | D | C | Score | Exact regular supports |
|---|---:|---:|---:|---|
| With the three reflection spokes rooted | 3 | 6 | 0 | Two `R5`, both through the zero pair and `tau` |
| With the three simple conics in zero-pair labels parametrized | 3 | 4 | 1 | Same incidence |

For the second count the seven complete gates are `2(1+s²)` square for `s` in `a,u,a u,v,a v,a u v,u/v`. Parameterize the three independent conics for `a,u,v`. The label variable already enforces the square ratio of the two radicands at the opposite anchors. In the spoke chart those ratios are among the conditions still to check, giving the first count. The two additional within-orbit conditions of the spoke chart follow from the anchor radicands because `1+2tau x−x²=(1+a x)(1−x/a)`. For fixed `a,u`, the four conditions on `v` form a genus-17 cover with scales `1,a,a u,1/u`, and their product quotient has genus three. The first reflected pair is screened on the genus-one product quotient of the scales `1,a`. PARI found 22 admissible first-pair abscissae, counted across 25 eligible anchors `1<a` of height at most 200 and `u` of height at most 50,000. No ordinary second pair occurred even on the genus-three product quotient at `v`-height at most 100,000. See `reflection_zero.py` for the individual checks.

### An order-four four-cycle aligned with the reflection

Take base `012` and the four regular quintuples `01235,01236,01245,01246`. The two exterior reflection pairs are the opposite pairs of an order-four orbit. The nominal surface has `D=2` and formal bound `C=3` in the generic spoke chart, hence score 1/2. In the elliptic construction a rooted base and rooted initial extender are supplied, leaving two diagonal square tests. This branch is **excluded over Q** by the following sign identity.

Write the base as `{tau,b,c}` with `c=i(b)`, `p=bc`, `h=tau p`. Its halfable rational two-torsion `T` translates by `i` on abscissae. If `ord(S)=4`, then `2S=T` by the uniqueness of the rational halfable two-torsion point. Thus `x(S)=1/h` in the physical coordinate is fixed by `i`. Write `tau=2t/(1−t²)` and choose between `t` and `−1/t` so that `1/h=−1/t`. Then `p=(t²−1)/2` and `h=−t`. A rational rooted base requires squares `V²=(1+t²)/2` and `W²=2−t²`; these also suffice by taking `b,c` as the half-angle images of `±1/W`. The base gate curve has genus one by the four disjoint branch points of its two quadratic classes. For example `t=7/17` gives `{119/120,225/136,−64/255}`. Its induced elliptic curve has rank one and torsion `Z/2 × Z/8` in PARI.

Use monic coordinate `U=h x`, and put `f(U)=U³+A U²+B U+h²` with `A=tau²(1−p)+p`, `B=h tau(2−p)`. Let `D(P)=1+2tau x(P)−x(P)²`, the numerator of the reflected within-orbit radicand. Its four simple zeros on the induced curve satisfy `[2]P=±S`: the doubling polynomial `f'(U)²−4f(U)(A+2U+1)` is divisible by `h²+2tau hU−U²`. For such a zero, `P+S` has the abscissa of `P` or `P+T`. Consequently translation by `S` preserves the zero divisor `Z` of `D`. Its four points sum to `O` because they come in sign pairs.

The divisor of `D(P)D(P+S)/(U+bc)` is twice `Z−(O)−2(−S)−(T)`. This degree-zero divisor is principal because the point sum is `2S−T=O`. Thus the product differs from `U+bc` by a constant and a rational function square. On the extender coset, `[U+bc]=[bc]` because `1+tau x(P)` is a nonzero square. Determine the constant by evaluating at `P0=(0,h)`. Choose the signed `V` so `S_y=V(1+t²)/(1−t²)` and write `K=(1+t²)/(1−t²)`. The chord gives `x(P0+S)=tau(2+p)−2K V`. Hence

```text
D(P0)=1,       D(P0+S)=K²[1−(t−2V)²]=−2 K²(V−t)².
```

The factor `V−t` is nonzero since `t²≠1`. It follows that the product of the two diagonals has square class `−2` at every ordinary extender with nonzero diagonals. A zero diagonal gives simultaneous vanishing of both by invariance of `Z`, also impossible in an ordinary tuple by uniqueness of the zero pair. The coefficient identity and zero-pair decoder are checked by `reflection_identities.py`. This exclusion concerns the aligned order-four orbit with `tau` and a full reflection pair as its base. Other placements of four-cycles are outside this argument.

The new tables cover all one-block and two-block configurations, and one realized DKMS or Piezas mark over the reflection chart. They cover the entire zero-pair sector of that chart and the aligned four-cycle above. Configurations superimposing several independent mechanism marks are left for a separate intersection analysis.

## 6. The two zero-cost reflected Piezas curves

**Neither curve has an ordinary rational point. In fact, no reflected Diophantine septuple over Q₂ can contain a Piezas sextuple.** The obstruction applies to every irreducible component and every ordinary point on the rational spoke charts. It gives a complete rational-point exclusion on the requested open loci independently of genus.

### Exact square roots on the guarded spoke charts

`piezas_reflection_curves.py --model I` or `--model II` constructs the three polynomials in `t,r1,r2,r3`. The distinguished element is `tau=2t/(1−t²)`, the representatives are `(r_i²−1)/tau`, and their mates are `(tau−x_i)/r_i²`. The script returns the guard product of coordinate numerators and denominators, collision numerators, all 21 radicands and `prod(board)−1`. The saturation is represented by adding `u*guard−1` before eliminating `u`. The construction has no appeal to a chosen modular point.

Here is a function-field certificate for `C=0`. For an edge `e`, put `q_e=1+x_i x_j`. For every stored subset `M` of edges, keep an explicit rational function `W_M` with `W_M²=prod(q_e : e in M)`. To combine two certificates use

```text
W_(M xor N) = W_M W_N / prod(q_e : e in M intersect N).
```

The six spoke roots are literally `r_i` and `K/r_i`, where `K=(1+t²)/(1−t²)`. For representatives `x_i,x_j`, the reflection product witnesses are `K(1+x_i x_j)/(r_i r_j)` for the two parallel radicands and `[1+tau(x_i+x_j)−x_i x_j]/(r_i r_j)` for the cross radicands. On an `R4`, each split into pairs gives the witness `(a+b−c−d)/2` and the triple discriminant gives `(d−a−b−c−2abc)/2`. On an `R5`, each split into a triple and a pair gives `(abcde+2abc+a+b+c−d−e)/2`, and each four-element discriminant gives `((abcd−1)² e−N)/2`, with `N=(a+b+c+d)(abcd+1)+2 e3(a,b,c,d)`. These formulas satisfy literal polynomial identities, verified by the script. The Piezas condition and Vieta give both induced `R4` identities before adjoining individual square roots of the board. For the ordered pairs `(a,b),(c,d)`, put `p=ab`, `q=cd`, `v=a+b`, `s=c+d`, and `L=(pq−1)²`. Then `1+ef=(v−s)²/L` and `v−e−f=2(1+2p+pq)(v−s)/L`. Squaring and substituting `(1+2p+pq)²=(1+p)L` gives `R4(a,b,e,f)=0`. Interchanging the pairs gives `R4(c,d,e,f)=0`.

`make_certificate` implements the product formula, obtaining 21 singleton witnesses for either matching. Thus the six spokes are squares by the coordinate definitions and the other fifteen are squares identically in the function field of **every** guarded spoke component. The latter identities use the three defining equations through the displayed certificates. No edge merely has a necessary square-class constraint without a rational square root on the chart.

An independent finite-field check generated points from the three defining equations, guard and spoke roots. It solved the Piezas quadratic for one board product and tested the two regular-quintuple polynomials, without screening nonspoke radicands for squareness. Across primes 43, 59, 67, 79, 101, 127, 151, 181, 211 and 251 it returned 68 ordinary points of row I and 63 of row II. Direct evaluation in each residue field found all 21 squares, and the explicit witnesses were checked for each individual edge. See `piezas_reflection_finite.log`. These finite samples verify local consistency at the primes that occur, with no inference at the prime 2.

### Complete 2-adic exclusion

Write `v=v₂`. Strongness of `tau` gives `|v(tau)|≥2`: valuations zero and ±1 fail on `1+tau²` or on `1+tau^(-2)` by unit residues modulo 8. For every reflected pair both `1+tau x` and `D(x)=1+2tau x−x²` are squares, because `D(x)=(1+tau x)(1+x i(x))`.

**Integral `tau`.** If `v(x)=−j<0`, then `D(x)/x²` is 3 modulo 8 for `j=1` and 7 modulo 8 for `j≥2`. Thus all entries are 2-integral. At most two of them can be units: any product of two units has to be −1 modulo 4, because adding 1 gives an even square. If a tuple contains a unit, every even entry has valuation at least three, since valuations one and two fail against that unit modulo 4 and 8. In a Piezas board at least one matched pair must be odd: with both pair products even, `(prod(board)−1)²` is odd and `4(1+p)(1+q)` is even. One odd pair uses both available units. The other pair and the two regular fifths therefore lie in `8Z₂`. These four entries cannot be a regular quadruple: in its defining equality the left side is divisible by 64 and the right side has valuation 2. Piezas would force precisely that quadruple.

**Nonintegral `tau`.** Let `v(tau)=−k`, `k≥2`. Every reflected pair has a negative member. Otherwise with `lambda=1/tau`, writing `i(x)=(1−lambda x)/(x+lambda)` shows that both members are units and their product is 1 modulo 4. Then adding 1 gives valuation 1. For a negative member `v(x)=−j`, the spoke `1+tau x` gives `j≡k (mod 2)`. In `D(x)/x²=−1+2tau/x+1/x²`, the dominant term for `j<k` has odd negative valuation `1+j−k`, and for `j>k` the expression is 7 modulo 8. Both are impossible. Thus `j=k`. The unit `x/tau` is 1 modulo 8, since `1+(tau x)^(-1)` is 1 modulo 8 and `1+tau x` is a square. The mate has valuation at least `k+3`, as the numerator `1−lambda x` has valuation at least 3 and the denominator has valuation `−k`. Therefore the tuple has exactly four entries of valuation `−k`, including `tau`, and three of valuation at least `k+3`. The four negative entries agree after scaling by `tau` modulo 8.

A regular quintuple with three entries of valuation `−k` and two high entries is impossible. In its triple/pair expression for `R5`, put one negative entry and the two high entries in the triple and the other two negative entries in the pair. The squared linear expression has valuation `−2k` because its dominant part is a signed sum of three odd bottom terms. The product of all five entries has valuation at least `−k+6`, and the cubic term in the triple has still higher valuation. On the other side, the three radicands of the triple are units and the paired radicand has valuation `−2k`, giving valuation `2−2k`, a contradiction.

If the Piezas sextuple omits a negative entry, it has three negative and three high entries. Each fifth must be negative, since omitting a high fifth would leave the forbidden regular quintuple. The board then has one negative entry and three high entries. Both matched pair products have positive valuation. The Piezas left side is odd and the right side even. If the sextuple instead omits a high entry, it has four negative and two high entries. Each fifth must be high by the same quintuple obstruction. The whole board then has valuation `−k` at each entry. The Piezas sides have valuations `−8k` and `2−4k`, again different. This covers both target marks and all other realized Piezas marks in the reflected sector.

Consequently the requested high-height rational search on the ordinary open loci is replaced by an exact exclusion. Guard points and complex components are unaffected by the 2-adic argument.

### Invariant models and geometric checks

Take the two regular fifths to be `A=x1,C=x3`, their mates to be `B=x2,D=x4`, and the third reflected pair to be `E=x5,F=x6`. In this subsection set `p=BD`, `q=EF`, `T=tau²`, and `s=(B+D)/tau`. Write `m=pq`, `L=(1−m)²`, `G=1+T(s+p)= (1+tau B)(1+tau D)`, and `J=2[s(1+2q+m)+(1−q)(1+2p+m)]`. The sum and product of the two regular fifths, compared with `i(B),i(D)`, give

```text
(2(1−p)+(T−1)s) L − J G = 0,
(1+T)(1+p)L − G [T(s+q−1)²+L−4(1+p)(1+q)] = 0.
```

The first equation is linear in `T`. On its nonvanishing leading coefficient chart it recovers `T` as a rational function. Converse decoding takes `tau=sqrt(T)`, the roots `B,D` with sum `tau s` and product `p`, and the roots `E,F` with sum `tau(1−q)` and product `q`. The two reflected fifths are then `i(B),i(D)`. The entire pre-rooted and spoke models can be reconstructed from these expressions.

- **Row I (`24/56`).** Set `q=w²−1` and `p=(2w−1)/(w−1)²` using the Piezas equation. The inverse is `w=[p(q+2)+1]/[2(p+1)]`, so no quadratic choice has been discarded. Eliminating `T` gives the single retained quartic `F(s,w)` in `piezas_reflection_elim.py`. The other factors come from `w=0` or give `T=−1` and `G=0`. Where both coefficients of the first equation vanish, the only unguarded `w` is 2, with `s=−2`; the second equation then gives `T=−1`. Thus the invariant model has one irreducible plane component over Q. The quartic is smooth at the rational boundary point `(w,s)=(2,−2)`, proving geometric irreducibility.
- **Row II (`25/46`).** Let `k=BE+DF=(m²−6m−3)/4`, fixed by the Piezas identity. Multiplying the two cross sums gives the additional invariant equation `k[T s(1−q)−k] = T[p(1−q)²+q s²]−4m`. Conversely, if the two discriminants of `B,D` and `E,F` are nonzero, ordering `E,F` to have this cross sum recovers the marked board. In particular the signed difference `E−F` is `(2k−T s(1−q))/(B−D)`. Elimination gives the degree-32 factor `H(p,q)` of bidegree `(16,16)` and a linear subresultant for `s`. The other factors give a guard or a zero leading coefficient chart. The latter chart lies on `m+2p+1=0` or `m−2q−3=0`, and an exact resultant gives finite fibers in each. A whole `T`-line would require `k²=4m`, giving `m=9` or the excluded `m=1`. At `m=9` the product equation is nonzero on both exceptional branches. There is thus a single dominating invariant curve, and no additional guarded curve with constant projected `(p,q)`. The retained plane polynomial is irreducible over Q and smooth at `(p,q)=(3,3)`, hence geometrically irreducible. The certificates in `piezas_reflection_elim.py` regenerate both factors and the exceptional eliminants.

Row I's invariant normalization has **geometric genus 3**. Its projection to `w` has degree four. The discriminant is, up to a nonzero constant, `w^34 (w−1)^19 (w+1)^2 R9(w)` with `R9` squarefree of degree 9 and disjoint from the leading coefficient. Its nine simple roots contribute nine. At `w=1` substitute `w=1+h²`, `s=v/h³`; the initial polynomial is `(v²−2)²` and the discriminant in `v` has order two in `h`. Each double root contributes index two over `h`, and `h -> -h` exchanges the two groups, giving one point of index four over `w`. At `w=0` the first scale is `s=2+w²v`; the simple branch at `v=−2` and three further branches separate after the substitutions recorded in the script. The two repeated branches at `w=−1` split at first order, and the Newton polygon at infinity gives four unramified branches. Thus `2g−2=−8+9+3=4`. Normalization counts at primes `43,59,67,79,101,127,151,181,211,251` are respectively `39,62,75,90,89,122,153,189,192,257`, all in the genus-three Hasse interval. See `piezas_reflection_genus.py`.

The row II projection has a degree-17 simple discriminant factor and several higher-multiplicity factors. Its geometric genus has not been determined. The full spoke models are covers of these invariant curves, with the remaining adjoining operations explicit: the roots for `tau,B−D,E−F`, the strong root `sqrt(1+T)`, and the three spoke roots. In row II the order formula above removes the separate adjoining of `E−F`.

There is a rational sign splitting in both spoke models. In row I the product identity under Piezas gives
`r1*r2 = ±K tau(s+q−1)/[(w/(w−1))(1−m)]`. This gives two nonempty disjoint open-and-closed loci on the guard chart, exchanged by the sign of `r2`. In row II the product certificate can be run without any spoke root, using the reflected square-product witnesses multiplied by the spoke factors. It explicitly roots both `q_01 q_03` and `q_01 q_05` over the physical coordinates and the strong root. The signs of `r1*r2` and `r1*r3` relative to these two roots give four nonempty disjoint open-and-closed loci. Thus the residual covers in each sign locus have degree at most 64 in row I and 16 in row II over their respective invariant curves. Further splitting into irreducible components over Q or constant extensions, and the exact genera of those covers, remain uncomputed. The genus-three calculation concerns the invariant curve of row I.

### Exact algebraic specializations

**Computational, unformalized.**

`piezas_reflection_nf.py` specializes row I at `w=3/2`, producing an irreducible quartic for `s`. It specializes row II at `q=2`, producing a degree-16 number field and a linear subresultant for `s`. It then adjoins the remaining square roots in iterated exact PARI quadratic algebras. If a quadratic splits, the checks hold in all number-field factors simultaneously. Every pole, collision, zero entry and zero radicand is checked by inversion before the square certificate. Both examples satisfy the original three equations, have a legitimate `t,r1,r2,r3` decode, and pass 21 individual exact squared-root checks. See `piezas_reflection_nf.log`.

### Consequence for the other marked reflection graphs

The same valuation argument rules out every realized DKMS star and every four-cycle in the reflected sector. For integral `tau`, all entries are integral. For nonintegral `tau`, the regular quintuple omission graph has edges only between entries of the same valuation group, because a mixed omission leaves the forbidden three-negative, two-high quintuple. The high group has three vertices. A degree-three star or a four-cycle must use all four negative vertices, leaving the three high vertices as its base.

No 2-integral Diophantine triple can have `S` of order three or four. It has at least one even entry. In monic coordinates its coefficient `B=abc(a+b+c)` is even, so the doubling slope numerator `3+2A+B` at `S=(1,Y)` is odd. If `Y=0`, the point has order two. Otherwise the flex identity for order three equates that odd square to `4(A+3)Y²`, which is divisible by four. For order four, the square of the doubling slope has negative valuation and gives the negative valuation of the doubled abscissa. Every nonzero two-torsion abscissa of an integral triple is integral. This eliminates both torsion orders in either reflection valuation sector.

## 7. Superposed marks beyond full reflection

No septuple was found. All ten strict dimension-one double-Piezas configurations have ordinary points over every completion. Their 15 curve models after the stated identifications have geometric genera from 11 to 26. Two other marked surfaces also have ordinary smooth points in every completion, certified from rational weak points with seventh coordinate zero. The unique nominal dimension-two configuration with strict `C_inc=0` has ordinary smooth points over R and every Qₚ with `p≤41`, as well as the eight odd completions listed in its ledger row. Its fixed-product slice has geometric genus 57 after decoding the entries.

The census, Jacobian certificates, genus computations and rational-point searches here are **computational, unformalized**.

### Incidence census and local status

`superpositions.py` enumerates two and three marked relations under simultaneous permutation of all seven labels. The atoms are ordinary `R4` and `R5`, one Piezas six-set with chosen pairing and both fifths, one realized DKMS orbit, a designated product-minus-one pair, one strong element, and the full three-pair reflection of §5. Repeated strong marks are allowed at different labels. A partial reflection is outside this census. For a full reflection I use its rational spoke chart in the seeded count. Three small marks alone can supply at most fifteen independent square-class relations, so those patterns cannot reach the requested threshold with these rules. The separate normalized zero/reflection chart of §5 has more than one remaining class.

The two cost columns have different meanings. `C_inc` is the formal count from the incidence alone, using every nonvanishing `R4`/`R5` product and discriminant identity. Piezas adds explicit roots of its two matched pair radicands and the mutual radicand of its regular fifths. `C_seed` also supplies the roots of each designated Piezas/DKMS sextuple, or the spokes of a reflection chart. A strong entry adds a finite square-root cover without consuming a geometric dimension. `D_nom` is seven minus the number of distinct scalar equations in physical coordinates, counting each explicit regular equation only once and omitting the `R4`s induced by Piezas. It is a nominal estimate until a dimension calculation or a full-rank Jacobian on a component certifies it. Consequently the census of positive `D_nom` need not capture excess-dimensional components of patterns with more nominal equations. A root forced by the rules is sufficient on the guard chart. A remaining class can still become square through a further identity on a specific component.

The filters remove redundant explicit blocks already supplied by a marked operation, a Piezas board shared by different marks, a regular Piezas board with a zero fifth, a DKMS orbit containing a regular fourth of its base, and incompatible zero-pair placements. A triple has at most two regular fourths. Three different regular fifths of a quadruple give a forbidden omission triangle. Full reflection with Piezas or DKMS is excluded at 2 by §6. Adjoining 0 to a configuration with two full reflections would make their composition a finite-order rotation on the eight finite entries. Since the two axes are strong, the rotation has rational sine and cosine and corresponds to a root of unity in Q(i). Its only nontrivial projective possibility sends 0 to infinity.

| Nominal D | `C_seed=0` | `C_seed=1` | `C_inc=0` | `C_inc=1` |
|---:|---:|---:|---:|---:|
| 1 | 52 | 216 | 24 | 119 |
| 2 | 24 | 89 | 1 | 15 |
| Total | 76 | 305 | 25 | 134 |

The [per-configuration ledger](superpositions_table.tsv) has all 381 retained rows, their supports, the two costs, and their local evidence. An exact search of ordinary rooted finite-field cliques at primes from 43 to 127 found rank-certified smooth lifts for 344 rows, including all 25 with `C_inc=0`. Each lift establishes local solubility at its listed prime. The remaining 37 have no lift in the tested range. A scan of 2,310 weak points from Rathbun's sextuples with an appended zero or repeated strong entry found two ordinary smooth deformations at every completion. A scan of 15,171 weak points from quintuples with two zeros or repeated strong entries matched 25 orbits and certified no additional deformation. Two more all-place branches are in the published literature. Ten strict dimension-one rows have new all-place certificates from their explicit curves. The strict dimension-two row has certificates at the real place and every prime up to 41. The ledger leaves Q₂, Q₃ and R unresolved for the other retained rows.

| Configuration | D | `C_inc` / `C_seed` | Local status | Genus of explicit curve | Rational points |
|---|---:|---:|---|---|---|
| Piezas pairing `(ab)(cd)`, then `R4(abcx)` and `R5(adefx)` | 2, fixed-product slice 1 | 0 / 0 | Surface smooth over R, all Qₚ for `p≤41`, and the odd completions listed in the ledger | Quotient 9, full rooted cover 57 | No ordinary decode in the fixed-product search |
| Chart I, Piezas pairing `(ad)(bc)`, then `R5(abcex)` and `R5(bdefx)` | 2, fixed-product slice 1 | 1 / 0 | Ordinary smooth at every place, exact weak seed | Quotient 8, full rooted cover 39 | No ordinary point at `height(u)≤10⁸` or in the rank-three box `[-250,250]³` |
| Chart II, same marked core, then `R4(abex)` and `R5(bdefx)` | 2, fixed-product slice 1 | 2 / 1 | Ordinary smooth at every place, exact weak seed | Quotient 7, rooted core cover 43, full rooted cover 117 | Only boundary decodes in the fixed-product search |
| Two Piezas sextuples glued along the regular quintuple H27 | 2 | 2 / 1 | Published ordinary local points at every completion | A published full-root fibre has genus 43 | Open in the published model |
| H27 and `R4(aex₀x₁)`, orbit `(0,49,562)` | 1 | 0 / 0 | Ordinary smooth over every completion | 22 | No ordinary decode for `height(t)≤1000` |
| H27 and `R4(cdx₀x₁)`, orbit `(0,49,563)` | 1 | 0 / 0 | Ordinary smooth over every completion | 19 on the ordinary model | No ordinary decode for `height(t)≤1000` |
| H27 and `R4(acx₀x₁)`, orbit `(0,49,568)` | 1 | 0 / 0 | Two explicit curves, both ordinary smooth over every completion | 14 and 19 | No ordinary decode for `height(t)≤1000` |
| H27 and `R5(adex₀x₁)`, orbit `(0,49,595)` | 1 | 0 / 0 | Two explicit curves, each ordinary smooth over every completion | 19 and 20 | Only boundary points for `height(t)≤1000` |
| H27 and `R5(abdx₀x₁)`, orbit `(0,49,598)` | 1 | 0 / 0 | Three explicit curves, all ordinary smooth over every completion | 14, 17 and 24 | No ordinary decode for `height(t)≤1000` |
| H27 and `R5(bcdx₀x₁)`, orbit `(0,49,600)` | 1 | 0 / 0 | Ordinary smooth over every completion | 26 | Only a boundary point for `height(t)≤1000` |
| Two Piezas marks sharing a matched pair, orbit `(0,48,562)` | 1 | 0 / 0 | Ordinary smooth over every completion | 19 | No ordinary decode for `height(r)≤1000` |
| Two Piezas marks sharing a matched pair, orbit `(0,48,567)` | 1 | 0 / 0 | Ordinary smooth over every completion | 14 up to exchange of fifths | No ordinary decode for `height(r)≤1000` |
| Two Piezas marks sharing a matched pair, orbit `(0,48,596)` | 1 | 0 / 0 | Two explicit curves, both ordinary smooth over every completion | 11 and 14 | No ordinary decode for `height(r)≤1000` |
| Two Piezas marks sharing a matched pair, orbit `(0,48,598)` | 1 | 0 / 0 | Two explicit curves, both ordinary smooth over every completion | 14 and 23 | No ordinary decode for `height(r)≤1000` |
| Piezas plus a common regular fourth of two triples H25 | 2, fixed-product slice 1 | 1 / 0 | Published ordinary local points at every completion, independently certified on the slice | Quotient 7, full rooted cover 57. The published genus-one curve lies on the boundary | Two boundary decodes in the fixed-product search |

Here `e,f` are the two regular fifths of the board `a,b,c,d`. For H27 and H25 see the independent source models and local certificates. [rStation 84](https://rstation.ai/problems/diophantine_septuple/papers/84) · [rStation 86](https://rstation.ai/problems/diophantine_septuple/papers/86) · [Rathbun dataset](https://doi.org/10.5281/zenodo.13362704)

### Two exact everywhere-local branches through a rational zero

The weak sextuple in Chart I, ordered `a,b,c,d,e,f`, is

```text
(363/680, 136/165, 600/187, 1054/165, −319/2040, 8325/1496).
```

The Chart II control in the same order is

```text
(78/35, 4288/1365, −3675/17576, 377/840, −56/195, 2475/728).
```

In Chart I, the two four-element supports of the regular fifth `x` cover all six entries of the rooted core. The implication from regular fifths to a septuple is formalized as [`septuple_of_common_regular_fifth`](../lean/Septuple/RegularFifth.lean:179).

Take `x=0` at either weak point. All 21 radicands are positive rational squares there. The five incidence equations are two regular fifth equations of the Piezas operation, its matching equation, and the two stated completion equations. In each case their Jacobian has rank five modulo 101, and adjoining `dx` gives rank six. Fixing the product `ad` adds one independent equation and still leaves `dx` transverse, as verified by the ranks six and seven modulo 101. Thus the rational weak point is smooth on the surface and on the stated slice. The implicit-function theorem over every completion gives nearby points with `x != 0`, with all entries distinct and all 21 nonzero square conditions preserved. This also proves local solubility at primes where the displayed affine plane polynomials have bad reduction. In Chart II the unpaid edge `1+cx` is square in sufficiently small local neighborhoods because it equals 1 at `x=0`.

### Fixed-product equations and exact genus

Write `P=ad`, `Q=bc`, `M=PQ`, `u=ab`, `z=a²`, and scale the entries by `a`. The board in these scaled coordinates is `(1,u/z,Q/u,P/z)`. Let `e0=e/a`, `f0=f/a`, `w=x/a`. For a four-element vector `v` of scaled entries, the polynomial of its next regular fifth in the scaled variable `w` is

```text
z [sum(v) + (1−z² prod(v)) w]²
    − 4 [1+z e2(v)+z² prod(v)+(z sum(v)+z² e3(v)) w].
```

Use this quadratic for the board, write `f0` as the Vieta companion of `e0`, and work in its two-dimensional algebra over Q(`u,z`). The two closure quadratics in `w`, including the regular-fourth quadratic in Chart II, have a quadratic resultant. Reduce it modulo the board polynomial in `e0`; it is `R0+R1 e0`. Its norm gives a plane polynomial in `u,z`. Each rational weak point above lies on exactly one retained irreducible factor. The bidegrees `(degree_u,degree_z)` are `(16,10)` and `(20,10)`. The derivative in `z` is nonzero at both rational weak points, proving geometric irreducibility of the two retained invariant curves. The opposite fifth orientation at each weak point does not satisfy the resultant, so `R1` is nonzero there. The leading linear subresultant of the two closure quadratics is also nonzero at each weak point. The rational reconstruction is `e0=−R0/R1` followed by their linear subresultant for `w`. Thus the projection factors really carry the stated ordinary components after decoding. The implementation preserves other factors as factorizations and the searches below fix just the factor through each stated weak point.

The normalized quotient genera are 8 and 7. For their degree-ten projections to `u`, exact discriminant factorization, Newton polygons and terminal quadratic calculations over the necessary residue number fields give total ramification 34 and 32, respectively. Simple discriminant factors supply 17 and 13. All other algebraic factors off the listed exceptional values have multiplicity two and a single double root, hence unramified after normalization. The remaining ramification is at the rational exceptional values and infinity. Independent normalized counts checked the quotient Hasse intervals. At primes `307,409,433,487,523,587` the counts are `327,450,438,457,555,615` for Chart I and `313,436,387,515,545,593` for Chart II. See `superpositions_genus.py` and `superpositions_quotient_counts.py`.

For the full-root genus, each regularity product identity has a signed witness odd under global negation. Over Q(`u,z`) its square-class row therefore carries an extra `[z]`. The Piezas matching radicands themselves have constant rational roots on the slice. The mutual fifth radicand has class `[z]` because its root is the difference of the two paired sums divided by `M−1`. Exact row reduction with this extra class gives the following root fields:

- **Chart I.** The independent characters are `1+u` and `1+M/u`, with `[z]=[1+u]`. They also root the physical entry scale and every edge of the septuple. The first character ramifies at eight normalized places over infinity and none over `u=−1`. The second ramifies at two places over `u=0` and none over `u=−M`. Their disjoint nonempty supports prove geometric independence. The degree-four rooted extension has ten branch places of inertia two, hence genus `1+4(8−1)+10=39`.
- **Chart II.** The core characters are `1+u` and `1+Qz/u`, with `[z]` their product. The first is odd at eight places, the second at twelve, with two in common. The ten poles of the second arise at the four poles over `u=Q` and the six simple roots of the leading coefficient's remaining cubic factors. Its two odd zeros occur over `u=−1`. The other four zeros have even contact, certified by substitution `z=−u/Q` and the nonvanishing derivative in `z`. The core root cover has degree four and union of eighteen branch places, hence genus 43. Write the last edge `1+cx` as `A/B` in the quotient field. The resultant `Res_z(F,A−TB)` is a base-field multiple of the norm polynomial for `A/B`. Its Newton polygons give even normalized valuations at `u=0`, zero valuations at `u=−1,P`, and even valuations on the two index-two branches at infinity. The index-one branches at infinity are already in the core support. At zeros of the leading coefficient, the numerator and denominator vanish only at the poles of `z`, which are also in the core support. In every other finite fibre with matched factors in the numerator and denominator norms, exact gcds locate the same support, and the norm multiplicities give equal valuations on each normalized branch. The remaining factor is a simple irreducible factor of degree 16 disjoint from the core support. The last edge is geometrically independent and contributes exactly sixteen new branch places. The complete degree-eight root cover has genus `1+8(7−1)+2(18+16)=117`. See `superpositions_last_edge.py`.

`superpositions_counts.py` also checks modular point-count brackets for the rooted Chart I and the core-root cover of Chart II. It enumerates the unramified fibres exactly and allows at most the cover degree above each excluded base value.

### The strict zero-class surface

Orbit `(0,576,597)` has Piezas matching `(ab)(cd)`, fifths `e,f`, and closures `R4(abcx)` and `R5(adefx)`. At `x=0`, write `ab=r²−1`, `cd=(2r−1)/(r−1)²`, `b=(r²−1)/a`, `c=a+b+2r` and `d=cd/c`. Simultaneous negation covers the other sign in `c=a+b±2r`. `R5(adef0)` becomes `R4(adef)`. Substituting the sum and product of `e,f` into it gives three collision factors linear in `a` and a quintic. For `r=−2` the primitive quintic is

```text
−324 a⁵ + 2691 a⁴ − 8280 a³ + 11504 a² − 6912 a + 1296.
```

The real root lies in the rational interval `[3305515934438176311708,3305515934438176311709]/10²²`. For the dyadic lift use `a=B/4` and `B=174469950579 mod 2³⁸`. For the triadic lift use `a=9B` and `B=84672201606778579 mod 3³⁶`. The two scaled primitive polynomials have unit derivative in these balls. Exact rational interval arithmetic at the real root and exact p-adic precision arithmetic in the two balls certify all 21 nonzero square radicands and the separation of the six nonzero entries at `x=0`. The incidence Jacobian, the Jacobian with `d(ab)` added, and the one with `dx` also added have ranks five, six and seven. This gives ordinary seven-sets on the fixed slice at each place. The same method certifies ordinary smooth points on the surface at every prime from 5 to 41, with `r` allowed to vary. The exact certificates are in `superpositions_strict_local.py`.

On the slice `ab=3`, `cd=−5/9`, use `u=ac` and `z=a²`. Equivalently, use the previous board chart after putting `(a,c,d,b)` in its four positions. The two closures are symmetric in `e,f`, so the reduced quadratic resultant is independent of `e0` and its board norm is a square. The retained irreducible factor in `closure_strict.txt` has bidegree `(20,12)`. Its derivative in `z` is nonzero at the degree-five weak seed, and the degree-twelve projection to `u` gives another degree for the function field. The constant-field degree divides both five and twelve, so the factor is geometrically irreducible. The linear subresultant gives `x/a`. Decoding also needs `a` and the two roots of the board polynomial for `e/a`. The projection to `u` has total ramification 40, of which 21 are simple discriminant roots. The quotient has genus 9.

With `P=3`, `Q=−5/9`, and `M=PQ`, the full decoder adjoins roots of `z` and `K=(1+u)(1+M/u)(1+Qz/u)(1+Pu/z)`. The second class is the board discriminant up to `[z]` and the constant squares `1+P` and `1+Q`. The strict square-class rank then forces all 21 edges on the nonvanishing chart. The twelve simple zeros of `z` away from `u=0` are the odd support of `z`. At each zero `K` has an odd pole and `K` has twelve more odd places above `u=5/3`. Substitution `z=−u/Q,−Pu` verifies even contact at all other finite zeros off `u=0`. The Newton expansions at `u=0` and infinity and at the four poles above `u=Q` give even valuations. The two characters are independent, with union of 24 branch places. The full cover has genus `1+4(9−1)+24=57`. Finite-field open counts at `257,263,271,281,293,311` are consistent with the two Hasse bounds. See `superpositions_counts_strict.log`.

### A fixed-product slice of the published H25 surface

Use the same Piezas board `(ad)(bc)` and the two regular-fourth equations `R4(abex)` and `R4(cdfx)`. The rational weak control from paper 86 in this order is `(13/84,−28224/8125,13/84,−1475/273,−42944/6825,−2331/1300,−2331/1300)`. Fix `P=−1475/1764` and `Q=−336/625`. The five incidence equations and `ad=P` have rank six modulo 101. Each collision, `a=c` and `f=x`, adds an independent row, so the fixed slice has ordinary smooth points over every completion. All 21 radicands at the weak point are nonzero rational squares.

The same quadratic resultant and board norm give the irreducible plane model of bidegree `(24,8)` in `closure_H25.txt`. The weak control is a smooth rational point on the quotient and both decoder denominators are nonzero there. In its degree-eight projection to `u`, the total ramification is 28, so the quotient has genus 7. The Newton expansions at `u=−1,−PQ` each have four places of index two. The fibres at zero and infinity contribute ten more to the ramification, and ten simple discriminant roots account for the rest.

The remaining two root characters on this quotient are `1+Qz/u` and `1+Pu/z`. Their product has class `[z]`. In the degree-sixteen projection to `s=z/u`, all eight places at each of `s=−1/Q,−P` have index two. All sixteen places at each of zero and infinity have index one. The two disjoint odd supports therefore have size sixteen apiece. The full rooted cover has degree four and genus `1+4(7−1)+32=57`. The exact normalized quotient and full-cover counts at primes `263,269,277,281,283,307` are respectively `264,336,278,290,330,268` and `296,312,316,372,448,308`. The point-count calculation resolves singular fibres before evaluating the two root characters. [rStation 86](https://rstation.ai/problems/diophantine_septuple/papers/86)

### Point searches and limits

For each retained plane factor, all 4,866,350 nonzero rational `u` of height at most 2,000 were processed by a necessary modular square sieve and then exact PARI rational-root tests in `z`. A sieve rejection requires unit leading coefficient at that prime and absence of any square residue for `z`, including zero. Chart I left four `u` values after the sieve and two rational plane points. These are the weak point `(11/25,131769/462400)` with `x=0` and the guard point `(341/100,0)`. Chart II had no support at that `u` height. Its rational weak point lies at `u=8576/1225`.

Both covers also project to `Y²=u(u+1)(u+M)` by the two cross-product roots. PARI gives rank bounds `[3,3]` and `[4,4]` on these elliptic curves. Using the reported independent points and the torsion translations, the coefficient boxes `[-5,5]^3` and `[-3,3]^4` gave 2,663 and 4,803 distinct `u` values. Require the two cross-product roots individually, then return through the closure factor. Chart I gave only the two points already listed, and Chart II gave `(8576/1225,6084/1225)` with `x=0` and `(4901/4900,0)`. No claim of saturation or exhaustiveness outside those boxes is needed. Every returned ordinary candidate would be checked by all 21 exact Fraction tests.

For the strict surface, the height-2,000 search on the `r=−2` slice left five `u` values after the sieve. Its three rational plane points all failed the decoder. The auxiliary curve `Y²=u(u+1)(u−5/3)` has PARI rank bounds `[1,1]`. Testing the reported generator through multiples `−45` to `45` and all torsion translations produced 183 distinct `u` values. The only point left after the required cross roots and closure polynomial was `(−15/16,81/16)`, which repeats an entry. Separately, searching the strict boundary quintic over 684,067 signed `r` values of height at most 750 gave one rational abscissa with a failed guard and no rational weak sextuple.

On the H25 slice, the same height-2,000 search left three `u` values after the sieve and found sixteen rational plane points. Only `(−336/625,169/7056)` and `(−1475/1764,2175625/74529)` passed the decoder up to the collision guard. They give the published weak tuple and a relabeling with simultaneous negation. H27 remains at the published fixed-fibre result and section search in paper 86. The genus-one sections examined there decode only to weak tuples. [rStation 86](https://rstation.ai/problems/diophantine_septuple/papers/86)

To reproduce the strict slice, run `superpositions_strict_local.py --genus --small-primes --height 2000` and `superpositions_mw.py strict 45`. The H25 counts use `superpositions_quotient_counts.py --h25`. Regenerate the configuration table with `superpositions_table.py`.

Fourteen configurations have all-place certificates. The strict surface has certificates at the listed places, with the other places open. Most retained orbits still lack a complete local classification or an explicit point search. The surface searches above concern individual fixed-product slices.

### Chart I boundary and extended searches

The shared corpus has 618 records with two regular four-element supports covering a sextuple and common regular fifth `x=0`. For each record, there are sixteen bijections to the Chart I completion supports, obtained by swapping the supports and independently ordering their intersection and each of their two differences. Testing the Piezas matching and the two regular fifth equations on the prospective board leaves one labelled seed up to simultaneous negation. It is the original seed and its ordered products are `(341/100,320/121)`. The corpus supplies no second weak tuple on this marked surface. See `superpositions_chart_i_boundary.py`.

The fixed-product fibre itself has a complete `x=0` calculation on the finite `u,z≠0` chart. In the board algebra use the linear resultant `R0+R1e0` and the two coefficients `L,N` of the linear subresultant `Lw+N`. The numerator of `N0 R1−N1 R0` must vanish at `x=0`. Its resultant with the retained plane factor has degree 442 in `u`. Exact univariate rational roots and specialized gcds give seven finite nonzero quotient pairs. Only `(11/25,131769/462400)` has both required cross roots and the physical scale root. Its two choices of scale give the original tuple and its negative. Intersecting with each collision equation, with `e=0` and `f=0`, and with the two reconstruction denominators gives no further finite nonzero quotient pairs with the required squares.

The normalization nevertheless supplies rational points at coordinate zeroes and poles. Above `(u,z)=(P,0)`, three rational normalized quotient places each split four ways in the full cover since both character values are rational squares. Above `u=Q,z=∞` there are two such places, giving eight more points. Over `u=0`, two of the three rational quotient places with `z=0` have a square residue for the second character after removing its even pole. They give eight full-cover points. Over `u=∞`, the three rational index-one quotient poles give six points by adjoining the ramified first root and the split second root. The remaining rational quotient place there has a nonsquare residue for the first character. These are 34 rational points on the coordinate boundary. The weak rational pair with `x=0` supplies four further points on the full cover. The normalized points at `z=0,u=P` have `a,c` tending to zero and `b,d` to poles, so they cannot be used as a second weak sextuple on the fibre.

The exact height bound improves by using the necessary square `1+u` at enumeration time. For reduced `u=A/B` of height at most `H`, one has `B=d²` and `A=s²−d²` for coprime positive integers `s,d`, with `d≤√H` and `s≤√(H+d²)`. The endpoints `u=0,−1,−M` violate the nonzero board guard or make the two regular fifths coincide. At `H=10⁸`, this produces 69,779,057 values for the first cross root. Only 34 pass the second cross root `1+M/u`. Three pass the modular `z` sieve. Their exact rational-root tests recover only the original `x=0` point and `(u,z)=(P,0)`.

Independently, on the rank-three elliptic curve used above, reductions at 40 good primes test the full coefficient box `[-250,250]³` and all four torsion translations. The sieve keeps the possible poles at each tested prime and requires a square residue for `z` only when the leading coefficient is a unit. After identifying opposite points, 38 coefficient combinations pass the first sieve. Additional primes and exact cross-square tests leave three fibres, with the same two boundary quotient points. The box refers to the three reported generators and makes no saturation claim. The two extended runs are `superpositions_chart_i_mw.py --height 100000000` and `superpositions_chart_i_mw.py 250`.

### Two strict zero-class curves from double Piezas

Use the full H27 chart from paper 84 with shared regular quintuple `(a,b,c,d,e)` and the two other regular fifths `x₀` of `abcd` and `x₁` of `abce`. Its Piezas pairings are `(ac)(bd)` and `(ae)(bc)`. Set `A=a²`, `p=t²−1`, `z=w²−1`, `q=(2t−1)/(t−1)²`, and `k=(2w−1)/(w−1)²`. The scaled quintuple is `(1,z/p,p/A,qp/(Az),k/A)`. Vieta recovers `x₀/a,x₁/a`. The shared quintuple equation is quadratic in `A`. [rStation 84, §4](https://rstation.ai/problems/diophantine_septuple/papers/84)

Add `R5(adex₀x₁)` or `R5(bcdx₀x₁)`. In both cases, deleting `x₀` leaves an induced regular quadruple, so its regular fifth polynomial has zero constant term. Its second root supplies a linear equation in `x₀/a` on the ordinary open. At `h=2` in the published weak family, the zero root is simple and `x₀=0`. This accounts for the apparent extra closure through that weak point. Dividing out this zero branch gives a different equation for ordinary points.

Reduce the numerator of the new equation modulo the shared quintuple quadratic in `A`. The resulting linear polynomial gives `A` as a rational function. Its norm gives irreducible factors of bidegrees `(13,15)` and `(14,16)` for orbit `595`, and `(16,20)` for orbit `600`. The linear factors from elimination either violate `t,w≠0,±1`, force `a=b` through `t=±w`, or force `c=e` through `t=w/(w−1)`. The model files `closure_H27_595_13.txt`, `closure_H27_595_14.txt` and `closure_H27_600_16.txt` contain the retained factors over Q.

All square classes, including the scale `[A]`, vanish already over the quotient field. For `595`, take `T=(a,e,x₀)` and the opposite pair `V=(d,x₁)`. Write the products on the triangle and the opposite pair as `A c_T²` and `A c_V²` using the induced regular quadruple and the Piezas mutual-fifth identity. The new regular quintuple split gives their product as `A c_S²`. All three coefficients are rational functions of the scaled entries, so `a=c_S/(c_T c_V)` is a rational choice of scale. For `600`, use `T=(b,d,x₁)` and `V=(c,x₀)`. The regular quadruple `acex₀` gives `P_ae P_cx₀=A c_B²`, while `P_ae=(w/(w−1))²`. This time `c_V=c_B(w−1)/w`. The same quotient gives the rational scale. Signed product rows give rank 22 on the 21 edge classes and the scale. The script checks the scale formula over exact number-field specializations at `t=−2`.

The plane factors have smooth rational boundary points `(2,2)`, `(−2,2)` and `(7/8,1/2)`, in bidegree order. These certify geometric irreducibility and ordinary local solubility on every completion. Every field has an analytic neighbourhood of the smooth place, and the finite guard set can be avoided there. The real controls independently certify that the ordinary open is nonempty, and exact Hensel balls also verify ordinary points at every prime up to 41. The full scaled model has the same geometric genus as the corresponding quotient component because the scale is rational.

For the three projections to `t`, total ramification is 66, 70 and 90. The respective degrees are 15, 16 and 20, giving genera **19, 20 and 26**. Simple discriminant roots contribute 44, 46 and 57. The remaining ramification comes from the rational exceptional fibres, infinity and two quadratic discriminant factors of odd exponent with one double root each. The first curve also has a quadratic discriminant factor of exponent four with two singular double roots. Its projection is unramified there since each double root consumes discriminant order two. The genus run checks finite-field open counts with projective brackets at four primes per factor.

The modular sieve covers 1,216,763 admissible rational `t` fibres of height at most 1000 for each factor. It discards a fibre only when the leading coefficient is a unit at a tested prime and there is no residue root in `w`. There are 2, 5 and 1 rational quotient points in the three searches, respectively. All fail an ordinary guard. The models and searches are in `superpositions_h27_closures.py --local --height 1000` and `superpositions_h27_closures.py --genus`.

### The other four strict closures on H27

The same linear recovery of `A` works after imposing `R4(aex₀x₁)`, `R4(cdx₀x₁)`, `R4(acx₀x₁)` or `R5(abdx₀x₁)`. Test the reconstruction guards over each irreducible resultant factor by reducing each numerator for an entry or difference of entries. This discards several collision factors. A factor of bidegree `(4,2)` for orbit `563` has genus two, with squarefree sextic `t⁶−2t⁵+11t⁴−16t³+15t²−6t+1`. The exact reconstruction on this factor makes `x₁=0` and `x₀=b` identically. PARI's height-`10⁶` test on the sextic returned affine points only over `t=0,1,1/2`.

The six distinct remaining factors are listed below. The `(5,5)` factor and its recovered scale agree for orbits `568` and `598`. Smooth rational quotient points certify geometric irreducibility. Orbit `563` has rational scale on its ordinary factor. The three regular quadruple pairings give pair products `P_cx₀ P_dx₁=A b₁²`, `P_ae P_cx₀=A b₂²` and `P_ae P_dx₁=A b₃²` with rational functions `b_i` in the quotient. Thus `a=P_ae b₁/(b₂ b₃)` is rational in the quotient. Each other ordinary factor needs only the scale character `A`. The signed incidence matrix has rank 21 before adjoining this root and rank 22 after it.

| Orbit | Bidegree | Quotient genus | Odd scale places | Full genus | Rational full-root boundary certificate `(t,w,ord(A),leading coefficient)` |
|---|---|---:|---:|---:|---|
| `568` and `598` | `(5,5)` | 4 | 14 | 14 | `(1,1,−2,1)` |
| `568` | `(6,5)` | 6 | 16 | 19 | `(1,1,−4,1/36)` |
| `562` | `(5,8)` | 7 | 18 | 22 | `(1,−1,−4,1)` |
| `563` | `(13,11)` | 19 | — | 19 | `(1,−1)` on the rational-scale component |
| `598` | `(8,8)` | 5 | 16 | 17 | `(1,−1,−2,1)` |
| `598` | `(9,9)` | 8 | 18 | 24 | `(1,−1,−2,1)` |

The norm polynomial for `A` is computed by interpolating `Res_w(F,N−YD)` for `A=N/D`, keeping the resultant degree in `w` fixed. Its Newton polygons give the valuations of `A` in units of the base valuation. Combine their multiplicities with the projection indices of the normalized quotient. In the mixed fibres at `t=−1`, the square factors `(w−1/4)¹⁰` and `(w+1/2)¹⁰` separate the index-two place from the index-one places. At infinity on `(598,9,9)`, `w¹⁰` separates all index-two places from the three finite nonzero index-one places. These operations keep normalized valuation parity. The branch counts give the full genera by Riemann–Hurwitz. Finite-field open counts give independent projective brackets at four primes per factor.

The rational boundary certificates in the last column come from formal Newton series at smooth quotient points. After the even power of the local parameter is removed, the residue is a rational square. Hence the two lifts are rational smooth places on the scale cover. All six ordinary models therefore have points over every completion after removing the finite guard set. The real controls and the small-prime checks through 41 exercise the explicit ordinary decoder independently.

The height-1000 sieve examined 1,216,763 rational `t` values per distinct factor. It returned, in table order, 3, 6, 6, 3, 0 and 3 rational quotient points, with no ordinary decoded rational tuple. The genus-14 factor shared by `568` and `598` was also searched at height 10,000. Among 121,589,939 values, six exact fibres returned the same three rational quotient points. Reproduction uses `superpositions_h27_more.py --genus --counts --local --height 1000` and `superpositions_h27_root_ramification.py`.

### Two Piezas boards with a common matched pair

The four other strict double-Piezas rows use the pair `(5,6)` in both Piezas matchings. Set `x₅x₆=r²−1`. The two distinct opposite products have to be the two Piezas roots `p=(2r−1)/(r−1)²` and `q=(−2r−1)/(r+1)²`. Write `A=x₄²` and `U=x₄x₅`. In units of `x₄`, the shared quintuple on labels `2,3,4,5,6` is `(q/A,p/A,1,U/A,(r²−1)/U)`. The regular shared quintuple gives a quadratic in `A`. Vieta recovers the remaining labels from their two boards. Norm elimination of the extra regular block then gives the following factors in `r,U`.

| Orbit `(0,48,k)` | Bidegree | Quotient genus | Odd scale places | Full genus | Rational full-root boundary certificate `(r,U,ord(A),leading coefficient)` |
|---|---|---:|---:|---:|---|
| `562` | `(18,5)` | 6 | 16 | 19 | `(−1,0,−2,1)` |
| `567` | `(10,5)` | 4 | 14 | 14 | `(−1,−3/4,−4,9/64)` |
| `596` | `(16,8)` | 11 | — | 11 | `(1,3)` on the rational-scale component |
| `596` | `(20,10)` | 14 | — | 14 | `(1/2,−8/9)` on the rational-scale component |
| `598` | `(14,5)` | 4 | 14 | 14 | `(1,0,−2,1)` |
| `598` | `(18,7)` | 8 | 16 | 23 | `(−1,0,−2,1)` |

For `567` the norm has two factors interchanged by `r↦−r` and swapping labels `0,1` and `2,3`. Only one representative is listed. The elementary factor `U=r²−1` forces `x₄=x₆`. Two cubic-in-`U` factors force `x₀=x₆` or `x₁=x₆`. The surviving quotient factors have smooth rational points, and the signed incidence rows force the scale over the `596` factors. The other factors have a single independent scale root, whose branch count uses the same norm method. At the remaining mixed fibre `r=0` of the `(18,7)` factor, the square factor `(U+1−r²+2r³−3r⁴)¹⁰` separates the index-two place. The two rooted lifts at the listed even pole or zero have rational residues. Thus all six models retain ordinary local points after removing the guard set. Exact controls were also found over R and all primes through 41.

The height-1000 sieve on `r` tested 1,216,763 admissible values per model. It gave 3, 4, 4, 2, 4 and 3 rational quotient points in the order shown, with no ordinary decode. Norm factors, residue checks, searches and point-count brackets are produced by `superpositions_shared_pair.py --genus --rooted --counts --local --height 1000`.

## 8. Deep sieve and quotients of the double-Piezas curves

**Computational, unformalized.** H27 `598 (8,8)` and shared `596 (16,8)` have no ordinary rational point at any height. The H27 exclusion uses a rank-zero Prym and good reduction at 3. The shared-pair exclusion uses a rank-one paired-divisor descent on the intermediate quartic. The bounded sieves reached projection height `10^6` on all 15 models and found no ordinary rational point. [Shared-pair exclusion](../disproof/REPORT.md#the-second-all-height-exclusion-shared-pair-596-168)

### Projection sieve

Put `H=max(|m|,n)` for a reduced projection value `m/n` with `n>0`. The finite search scans both signs and every denominator up to `H`. For each of the 68 primes through 337 it precomputes the subset of `P¹(F_p)` over which the plane equation has a residue point. Bihomogenization treats poles in either coordinate. A fibre with degree loss is retained because the other coordinate can reduce to infinity. On the scale covers the residue of `A=N/D` must be square when `N,D` are both units at a candidate residue point. A zero, pole or indeterminate value of that scale function is retained. All of these tests are necessary for the specified ordinary open.

The C++ sieve filters blocks of 64 consecutive numerators. Two tables combine selected primes by the Chinese remainder theorem. Subsequent masks clear the remaining bits before the coprimality test. The reproduction code also checks whether reciprocal projection valuation one is possible modulo `p²`. A pole candidate with residue `y₀` and `F_y(0,y₀)=0 mod p` must satisfy `F(0,y₀)/p + k F_x(0,y₀)=0 mod p` for some nonzero `k`, using either projective ordinate chart. If every residue branch fails, denominators with `v_p(n)=1` are rejected. Independent scalar enumeration agrees with the bit sieve on small boxes across word boundaries, also for the two symmetry-reduced domains. Brute projective enumeration modulo `p²` verified 103 rejected pole profiles. The surviving fibres are solved by exact rational polynomial roots in PARI, and the original chart decodes the scale and the seven entries. The fallback at a vanishing scale-recovery denominator intersects the two polynomials in `A`. All decoded ordinary candidates undergo exact `Fraction` tests for distinct nonzero entries and the 21 squares. [Sieve and decoding](double_piezas_sieve.py) · [Numerator enumeration](projection_sieve.cpp)

In H27, let `λ=t(w+1)/(w(t+1))`. The inverse is `t=λ w/[1+(1-λ)w]`. The removed factors `w` and `w+1` are outside the ordinary chart. The pencil has base corners `(0,0)` and `(-1,-1)` on `P¹ × P¹`, so its fibre degree is the bidegree sum minus the multiplicities at those corners. For example the multiplicities are `4,2` on `(5,5)`, and `8,4` on `(8,8)`. The table uses the best among both coordinate projections, small monomial pencils and pencils through pairs of rational guard corners tested here. It makes no gonality assertion. On the three models with height-preserving involutions, `r≥0` or `|λ|≤1` represents every fibre in the box. [Initial sieve log](double_piezas_height_100000.log) · [Million-height first run](double_piezas_height_1000000.log) · [Continued run](double_piezas_height_1000000_continued.log)

| Model | Full genus | Main projection (degree) | Main height | Exact main quotient points | Alternate at height `300000` | Smallest quotient genus found | Status |
|---|---:|---|---:|---:|---|---:|---|
| Shared `596 (16,8)` | 11 | `r` (8) | `10^6` | 7 | — | 2 | **Excluded at all heights.** Disproof agent, rank-one paired-divisor descent and a Mordell–Weil sieve. [Arithmetic certificate](../disproof/REPORT.md#the-second-all-height-exclusion-shared-pair-596-168) |
| H27 `568/598 (5,5)` | 14 | `λ` (4), `k` (3) | `10^6` each | 7, 9 | `t` | 4 | Open, common family |
| Shared `567 (10,5)` | 14 | `r` (5) | `10^6` | 8 | `U` | 4 | Open, same common family |
| Shared `598 (14,5)` | 14 | `r` (5) | `10^6` | 6 | `U` | 4 | Open, same common family |
| Shared `596 (20,10)` | 14 | `r` (10) | `10^6` | 7 | `U` | 7 | Open |
| H27 `598 (8,8)` | 17 | `λ` (4) | `10^6` | 2 | — | 3 | **Excluded at all heights.** Regconf, rank-zero Prym and injective reduction at 3. [Arithmetic certificate](#complete-exclusion-of-h27-598-88-via-its-prym) |
| H27 `568 (6,5)` | 19 | `t` (5) | `10^6` | 11 | `w` | 6 | Open |
| Shared `562 (18,5)` | 19 | `r` (5) | `10^6` | 7 | `U` | 6 | Open |
| H27 `563 (13,11)` | 19 | `t` (11) | `10^6` | 14 | `w` | 19 | Open |
| H27 `595 (13,15)` | 19 | `λ` (10) | `10^6` | 10 | `t` | 19 | Open |
| H27 `595 (14,16)` | 20 | `λ` (11) | `10^6` | 13 | `t` | 20 | Open |
| H27 `562 (5,8)` | 22 | `w` (5) | `10^6` | 10 | `t` | 7 | Open |
| Shared `598 (18,7)` | 23 | `r` (7) | `10^6` | 7 | `U` | 8 | Open |
| H27 `598 (9,9)` | 24 | `λ` (6) | `10^6` | 9 | `t` | 8 | Open |
| H27 `600 (16,20)` | 26 | `λ` (15) | `10^6` | 7 | `t` | 26 | Open |

The main counts are rational plane points in the surviving exact fibres, including rejected decodes. They use the displayed projection and the symmetry domains given above. The `k` count includes the separate pole and exceptional fibres. The alternate coordinate boxes can capture points above the main projection-height bound. The alternate sweep completed all 13 open rows, returning 138 rational plane points counted by model, all rejected by the exact decoder. New runs select only the open rows. The catalogue retains both excluded models for reproducing their certificates. [Alternate sweep log](double_piezas_alternate_300000.log)

### Extra symmetries and repeated models

The simultaneous sign change gives the degree-two quotients in §7 whenever a scale root is genuinely needed. The computations also test permutations of the Piezas incidence. Ordinary smooth modular samples constrain the potentially preserved marks and component actions. The nontrivial component actions used for quotienting are checked by substitution in the exact function fields. A full reflection within the tuple is excluded by the dyadic obstruction of §6. The quotient table records the smallest genus among the actions checked here. Other algebraic automorphisms remain unchecked.

The three genus-14 rows H27 `(5,5)`, shared `567 (10,5)` and shared `598 (14,5)` are charts of the same seven-entry family. From the H27 labelling to the two shared-pair labellings, the permutations on labels `0,…,6` are `(4,6,3,5,1,2,0)` and `(4,5,2,6,0,3,1)`. The exact check evaluates the target irreducible factor and recovered scale at the relabelled entries, then reconstructs all seven coordinates up to their common scale. The inverse permutes the entries back. Four normalized point counts agree on both the genus-four plane quotient and the rooted genus-14 curve. This reduces the list to at most 13 distinct families. [Relabeling check and point counts](double_piezas_symmetry.py) · [Count log](double_piezas_symmetry.log)

The genus-four quotient also admits a degree-three pencil. The canonical adjoints give a smooth split quadric, with one ruling coordinate

```text
k = (16λ²w²−4λ²w+8λw²−20λw+4λ−8w²+8) /
    (4λw²−2λw+λ−2w²−w+1).
```

Eliminating `w` gives a cubic in `λ` over `Q(k)` after removing factors supported on finitely many `λ` fibres. The common polynomial in `w` over its function field is linear. The search handles those fibres and the poles of `k` separately. At `k`-height `10^6` it tested ten surviving fibres and found nine plane points including the separate boundary fibres. Eight fail coordinate guards. The ninth has `k=0`, `λ=−2`, `w=−3/5`, giving `t=−3/2` and `c=d` in the decoded chart. Its scale is also nonsquare. This search applies to all three equivalent models. [Trigonal projection](double_piezas_trigonal.py) · [Trigonal sieve log](double_piezas_trigonal.log)

Shared `596 (20,10)` has `r↦-r`, `U↦U`, giving genus 7 after substituting `R=r²`. For H27 `598 (8,8)`, the swap `(a,b)(d,e)(x₀,x₁)` exchanges `t,w` and sends `A` to `A[(w²-1)/(t²-1)]²`. Its invariants `t+w,tw` give genus 3 from the genus-five plane curve. This involution is unramified on the genus-five normalization. The lift to the genus-17 rooted curve and its composition with simultaneous negation are also free, each giving a genus-nine quotient. The combined quotient by both involutions has genus 3. The corresponding Jacobian dimensions are `3+2+6+6`.

Shared `596 (16,8)` has a Klein four group generated by `r↦-r` and `U↦A(r²-1)/U`, the latter exchanging labels 5 and 6. Both fix the scale `A`. In the exact function field, substitute `A(r²-1)/U` for `U` in the plane factor and in the scale recovery formula to certify this second involution. The separate quotient genera are 5 for the first generator and 4 for the second. Together the generators give a quotient of genus 2 in `R=r²`, `V=U+A(r²-1)/U`. The remaining involution has quotient genus 6. The corresponding Jacobian dimensions are `2+3+2+4`. In `R,V`, the quartic obtained from the minimal polynomial of `V` has bidegree `(8,4)` after removing vertical factors. The ramification sum over `R` is 10, giving genus 2 independently of the hyperelliptic reconstruction.

### The genus-two quotient and its rational lifts

The adjoint calculation at the singular branches of the `(8,4)` model gives two canonical differentials. Their ratio `s` generates the double cover of the line. The squarefree model and inverse relation for `R`, on `(s+2)(s+4)≠0`, are

```text
Y² = s⁶+32s⁵+456s⁴+3648s³+16976s²+42496s+44032
R = (−B+4(s+4)Y) / [2(s+2)⁴]
B = −4s⁴−80s³−664s²−2464s−3360.
```

The elimination relation also works at the exceptional finite values. It is `(s+2)⁴ R²+B R+16s²+128s+272=0`. The inverse coordinate `V` can be obtained from the `(8,4)` model and the adjoint ratio. For the lift search it suffices to test every rational `U` root on the original model over each rational square `R` produced by elimination. The height-`10^6` search gives these 12 affine points and the two points at infinity. [Adjoints, sextic and exact lift tests](double_piezas_genus2.py) · [Genus-two search log](double_piezas_genus2.log)

| `s` | `abs(Y)` | `R` for negative `Y` | `R` for positive `Y` |
|---:|---:|---:|---:|
| `−38/3` | `13504/27` | `45/32` | `137/2048` |
| `−8` | `64` | `1` | `17/81` |
| `−6` | `32` | `5/4` | `1/4` |
| `−4` | `16` | `1` | `1` |
| `−14/5` | `4064/125` | `1/4` | `1525/4` |
| `−2` | `64` | `5/32` | `∞` |

The points at infinity give `R=0,4`. The only finite square values are `0,1/4,1,4`. For the two points with `R=1/4`, the original plane specializes at `r=±1/2` to fibres with rational roots `U=0,−8/9` only. At `r=1/2` the matched product `x₃x₄=(2r−1)/(r−1)²` vanishes, and at `r=−1/2` the matched product `x₂x₄=(−2r−1)/(r+1)²` vanishes. The chart requires `x₄≠0`, so one entry is zero in either orientation, regardless of `V` or the proposed square witnesses. The other square values fail the chart guards. At `r=±2` the only rational ordinate is `U=3=r²−1`, a collision. [Exact rank and fibre checks](double_piezas_genus2_rank.py)

**The Jacobian of this sextic has Mordell–Weil rank exactly 2.** This is a separate **computational, unformalized** 2-descent calculation. With `x=s+4` let `f(x)=x⁶+8x⁵+56x⁴+192x³+336x²−128x+256`. Its degree-six étale algebra is a field `L` of certified class number 1, with quadratic subfield `Q(√−3)`. The two embeddings of that subfield partition the six roots into two triples. In the even-degree `(x−θ)` descent, write `M=μ₂⁶` with its root-permutation action and `B=M/μ₂`. The sequence `0→J[2]→B→μ₂→0` uses size parity as the last map. The Galois-invariant class of either triple has odd parity, so `H¹(J[2])→H¹(B)` is injective over `Q` and every completion. The usual `(x−θ)` evaluation on degree-zero divisors represents this image in `L*/Q*L*²`, with `θ` the root of `f` and the monic positive point at infinity supplying the base point.

The squareclasses have even valuations away from the discriminant primes `2,3,103` and square norm. Class number 1 gives ten `S`-unit squareclass generators. Their norms are `1,1,1,4,4,27,103,103,103,10609`. At `2,3,103` the local factor-degree lists are `[2,4]`, `[6]`, `[1,1,2,2]`. For even subsets of six roots, an even subset can be invariant up to complement only by being invariant itself, since a swap with the complement would split the roots `3+3`. This gives local `J[2]` dimensions `1,0,2` and local `J/2J` dimensions `3,0,2`. Valuation parity and unit logarithms modulo each prime ideal power give exact local squareclasses. The exponents for the unit logarithms are `1` at odd primes and `2e+1` above 2, where `e` is the ramification index. Real classes impose no further condition since `L` is totally imaginary. The sample abscissae `−1499,−1496,−1486` at 2 and `−1498,−1492` at 103 have square `f`-values locally and span the full images. The norm and these local constraints leave 32 classes before quotienting by the eight rational scalar classes. The four rational `S`-unit squareclass generators have one relation over `L`, from `−3`. A second independent relation would give a degree-four biquadratic subfield of the degree-six field. Thus the rank is at most 2. The classes of `(x,Y)=(2,64),(0,16)` relative to `∞₊` have distinct nonzero local images at 2, so they are independent modulo 2. The Jacobian orders at `5,7,11` are `60,108,163`, which also show that rational torsion is trivial. Consequently this quotient is outside the classical rank-less-than-genus Chabauty range. [Reproduce the 2-descent](double_piezas_genus2_rank.py)

**All-height status of the shared-pair model.** The disproof agent treats the intermediate quartic retaining `r`, using paired divisors on the different sextic `y²=x⁶+2x⁵+3x⁴−6x³−7x²+4x+4`. Its Jacobian has rank 1. The computation on that Jacobian exhausts the ordinary `r`-fibres, independently of classifying rational points on the rank-two quotient above. The polynomial projection, the paired-divisor identity, and the final implication conditional on the arithmetic classification are in Lean. The Mordell–Weil input, finite sieve and 7-adic calculation remain **computational, unformalized**. [Exclusion and arithmetic certificate](../disproof/REPORT.md#the-second-all-height-exclusion-shared-pair-596-168) · [Lean projection and guards](../lean/Disproof/Plane596.lean) · [Lean paired-divisor identities](../lean/Disproof/Paired596.lean)

At the good prime 11 the genus-two quotient gives the irreducible Frobenius polynomial `X⁴+2X³+17X²+22X+121`. This excludes a rational elliptic isogeny factor of its Jacobian. On the four factors of dimensions `2,3,2,4` for the original genus-11 curve, the trace tuples at `43,47,59,67` are `(1,5,3,−11)`, `(−4,−2,−2,−4)`, `(−2,−16,−8,6)` and `(2,−1,−2,−1)`. They come from normalized counts on the genus-11, genus-five and genus-four models and the sextic Frobenius polynomial. [Klein-four trace sums](double_piezas_genus2.log)

### Complete exclusion of H27 `598 (8,8)` via its Prym

Let `C` be the genus-five normalization before adjoining the scale root, and let `σ` be the swap of `t,w`. The quotient `D=C/σ` has genus three. Its normalized counts over fields of sizes `13,13²,13³` are `18,192,2226`, giving the irreducible Frobenius polynomial `X⁶+4X⁵+19X⁴+64X³+247X²+676X+2197`. The degree-four Prym polynomials obtained by subtracting the quotient power traces split at all 14 tested primes. The factors are explained by the explicit elliptic maps below. [Extension-field counts](double_piezas_frobenius.log)

The canonical adjoints of `C` split into dimensions 3 and 2 under `σ`. Products of the canonical sections span dimension 12, the nonhyperelliptic value in genus five. With invariant coordinates `v` of length three and anti-invariant coordinates `a,b`, the canonical quadrics are `a²=Q₁(v)`, `ab=Q₂(v)`, `b²=Q₃(v)`. The six invariant-coordinate pair products are independent, so `D` has a plane quartic canonical model. The genus-three étale-cover determinant construction of the Prym gives a genus-two model from `−det(Q₁+2xQ₂+x²Q₃)`. A fractional linear change taking the two fixed abscissae `−4/3,−8/11` of its branch-set involution to `0,∞` gives

```text
Y² = 11664 k⁶ + 156816 k⁴ + 1054152 k² + 1771561.
```

The maps `(k,Y)↦(k²,Y)` and `(k,Y)↦(1/k²,Y/k³)` give elliptic curves of conductors 44 and 11. Their two pullbacks span the genus-two differentials, giving an isogeny from their product to the Prym. Both exact PARI rank intervals are `[0,0]`, with torsion orders 3 and 5. The two elliptic factors reproduce the extension-field Prym polynomials at every tested prime. [Canonical quadrics and elliptic maps](double_piezas_prym.py) · [Rank and finite-field checks](double_piezas_prym.log)

Modulo 3, the three quadratic forms on `v=(x,y,z)` are `2x²+y²+2z²+2xy+xz`, `xy`, and `x²+xy+2yz`. On each projective chart with the first nonzero `v` coordinate normalized to 1, the quadrics and the `3×3` Jacobian minors generate the unit ideal. The three quadrics cut out the degree-eight canonical model of `C`, and the smooth complete intersection mod 3 gives good reduction. Evaluating the forms on the 13 points of `P²(F₃)` and testing the square and product equations for `a,b` gives eight points. Direct enumeration in `P⁴(F₃)` gives the same eight representatives.

Choose a rational boundary point `P₀`. The map `P ↦ (1−σ_*)[P−P₀]` takes `C(Q)` to the rational Prym torsion. It is injective because equality of two images gives `P+σQ ~ Q+σP`. On a nonhyperelliptic curve two equivalent effective degree-two divisors coincide. Since `σ` is free, this gives `P=Q`. The Jacobian of `C` has good reduction at 3, and its rational torsion injects under reduction. The formal group kernel over the unramified field `Q₃` is torsion-free by the formal logarithm on `3Z₃`. The map to the Jacobian extends over the smooth model, so two equal reductions on `C(F₃)` give equal rational images. Thus `C(Q)` has at most eight points. The eight rational normalization branches over `λ=∞,0,1,2,1/2`, in counts `2,2,2,1,1`, are all boundary points. They exhaust `C(Q)` and exclude any ordinary point of the genus-17 scale cover. This deduction and its rank computations are **computational, unformalized**. [Boundary branches and smooth special fibre](double_piezas_prym.log)

### Reproduction

```sh
g++ -O3 -march=native -std=c++20 projection_sieve.cpp -o projection_sieve
../venv/bin/python double_piezas_sieve.py --height 1000000 --jobs 3
../venv/bin/python double_piezas_sieve.py --height 300000 --jobs 2 --alternate-projection
../venv/bin/python double_piezas_symmetry.py --genus --marks --counts 4 --relabelings
../venv/bin/python double_piezas_symmetry.py --lpoly
../venv/bin/python double_piezas_genus2.py --genus --height 1000000 --traces
../venv/bin/python double_piezas_genus2_rank.py
../venv/bin/python double_piezas_trigonal.py --height 1000000
../venv/bin/python double_piezas_prym.py
```

## 9. Mirror configurations with three regular blocks

**Computational, unformalized.** The roster covers all 36 everywhere-locally-soluble rows among the 43 strict `C_inc=0` mirror rows. Thirty-five have a rational infinity-tree branch. Row `560,610,613` has an integral unit-boundary branch. The other seven rows have a 2-adic obstruction. The 21-edge implications on the ordinary chart are checked in Lean. Searches below all gave zero ordinary septuples. [Local-solubility ledger](../refl/exceptional_loci.tsv) · [Infinity-tree branches](../refl/exceptional_jet_rows.json) · [Lean witnesses A](../refl/ExceptionalMirrorA.lean) · [Lean witnesses B](../refl/ExceptionalMirrorB.lean)

### Equations and exact recovery

Write the board as `t,a,A,b,B,c,C`, with mates `A=(t-a)/(1+ta)` and likewise for the other two pairs. For `h²=1+t²`, let `L=1/h²`, `D=L(1-L)`, and `U=L(1+ta)`, `V=L(1+tb)`, `W=L(1+tc)`. The normalized spoke squares of the mates are `L/U,L/V,L/W`. Set

```text
z = (1-L, U-L, L/U-L, V-L, L/V-L, W-L, L/W-L).
board_i = z_i/(L t).
```

For the elementary symmetric sums `e_j` on a block of the `z_i`, the respective cleared regularity polynomials are

```text
R4  D e1² - 4(D² + D e2 + e4)
R5  (D² e1 - e5)² - 4D³(D² + D e2 + e4).
```

In the 25 rows with mark `560`, its signed-step identity permits `U=X, V=Y², L=X(1+2Y-Y²-X)`. The other two equations are polynomials in `W,X,Y` after multiplying by denominator powers. The stored plane equation is their resultant in `W`. Guard factors in just `X,Y` can be removed before the sieve. These equations are necessary projections with exact lift tests. A plane factor can contain points supported by zero entries, collisions, or extra resultant components. Exact recovery takes rational roots in the second coordinate, checks both `L` and `1-L` for square roots, and takes the gcd in `W` of the two remaining specialized equations. [Checked normalization](MirrorNormalization.lean) · [Checker log](mirror_normalization_check.log) · [Signed step](../refl/ExceptionalCharts.lean) · [Plane generator and decoder](mirror_models.py)

For the eleven other rows, store `(L,X)` with `X` one normalized representative square. The two middle polynomials in the model record are necessary conditions obtained by eliminating the last orbit coordinate. The stored plane equation is their resultant in the middle orbit coordinate, with nonzero specialization checked over ℚ. The file retains the original three normalized polynomials for recovery. The elimination order minimizes the sum of pairwise multidegree bounds among the six tested orders. The listed eliminants can be reducible, and a naive bidegree does not establish a component's gonality or genus. Every exact accepted lift would have to pass the marked equations, nonzero distinct entries and all 21 nonzero square tests with `Fraction` arithmetic. [Compact plane generation](mirror_unanchored_models.log)

### Cyclic quotient

For `560,569,576`, use the signed model `F(x,y)=F(y,z)=F(z,x)=L` with `F(x,y)=x²(1+2y-y²-x²)`. The signed plane curve has genus 18, the physical cover obtained by adjoining the axis has genus 65, and the cover retaining the strong square root as well has genus 129. The cyclic relabelling `(x,y,z)↦(y,z,x)` acts on the signed curve. Its quotient has genus **6**, and the sum `S=x+y+z` has degree **5** there.

On the signed plane, the diagonal restriction is `-24*x^8*(x-1)^4*(7*x^2+5*x+1)`. The two roots of the quadratic are smooth, and the third coordinate specializes to the same value since `F(2-x,x)-F(x,x)=12(x-1)^3`. The degree-15 projection is unramified at 0, 1 and infinity. At a fixed place over one of these values, the local order-three automorphism would give a primitive cube root of unity as the ratio of the two leading coordinates, after subtracting their common finite value or using their reciprocal at infinity. The tangent forms at 0 and 1 are proportional to `(a-b)(a+b)^2(a²-2b²)(a²+2b²)` and `(a-b)(a+b)^2`. At infinity the leading form is `(a-b)(a+b)^2(a^6+4a^4 b²+3a² b^4-b^6)^2`. None has such a ratio. The two fixed places give `34=3(2g-2)+4`. They lie over `L≠0,1,∞`, so quotienting the degree-two and degree-four covers by the same rotation gives genera 21 and 41.

At each of the 15 places where `x` has a pole, all three signed coordinates have simple poles. Their leading terms cannot cancel in `S`. With first term scaled to 1, the potential second and third terms `b,c` have `c=-1-b` and `1+b²=b²(b²+c²)=c²(c²+1)`. The resultant of the two equations in `b` is `-3^7`. This also rules out a finite reduction of `S) concealing a pole of a signed coordinate at primes different from 3. The degree-15 lifting equation is the resultant after putting `z=S-x-y` in the two cycle equations and dividing out the diagonal factor. The degree-five quotient equation in `L` has coefficient bounds `deg_S [L^(5-k)] ≤ 4k` from the pole orders. It is recovered by interpolating the specialized squarefree characteristic polynomials of `L`, whose cubes are the degree-15 characteristic polynomials in the lifting algebra. Both the degree-five sum projection and the degree-15 signed coordinate projection were searched through height `10^6`. The four sum fibres and two signed-coordinate fibres passing the respective modular sieves gave no ordinary lifts. [Ramification](../refl/exceptional_cycle_genus.log) · [Explicit quotient and lifting polynomials](mirror_cycle_quotient.txt) · [Sum sieve](mirror_cycle_sum_1000000.log) · [Signed-coordinate sieve](mirror_cycle_height_1000000.log)

### Sieve coverage

The axis sieve enumerated all **357,200** positive, reduced `t` with `H(t)≤10^6` and `1+t²` a rational square using both orders of the primitive Pythagorean legs. Global negation covers negative axes. At primes `p=3 mod 4`, an integral axis forces both representatives of each reflected pair to be integral: a pole of an entry would make `(1+ta)(1+aA)=1+2ta-a²` have the nonsquare leading term `-a²`. The reduction enumerates both coincident and zero entries and permits zero radicands. At primes `p=1 mod 4`, finite axes with `t(1+t²)≠0` are tested in the homogeneous normalized coordinates. The denominator of each normalized square coordinate can be chosen square in the residue field, including in its projective pole chart. The square tests on the homogeneous edge numerators and the cleared regular equations remain necessary there. The unused axis charts pass provisionally. The modular sweep used the 167 odd primes through 997. [Axis implementation](mirror_axis_sieve.cpp) · [Axis counts](mirror_axis_997.log) · [Exact axis recovery](mirror_exact_axis.log)

For the anchored `X` projection, exact lifting followed a modular sieve through prime 97. The projection is itself a square, so the complete height-`10^6` box for `X` only requires enumerating its positive rational root through height 1000. The real inequality `L>0` and the signed-step identity force `X<2`. At a prime `p=3 mod 4`, `L` and `1-L` being squares force `L` to be integral. A pole of `X` in `X(1+2Y-Y²-X)` then gives an impossible pole of `L`, since `X` is a square and cannot cancel `Y²`. The sieve allows ambiguous projective reductions. [Projection sieve and exact recovery](mirror_plane_search.py) · [Per-row projection log](mirror_plane_height_1000000.log)

For the compact `(L,X)` planes, the completed physical-axis check through height 1000 covers the entire `H(L)≤10^6` projection box. In a primitive triangle with legs `a,b` and hypotenuse `c`, one has `t=a/b`, `L=b²/c²` in lowest terms, `H(L)=c²`, and `H(t)<c`. Both projections and the physical axis therefore have separate columns below. The same integral-spoke argument applies to `V=Y²` via `(1-L)(1+bB)=2-V-L/V`. Its leading term at a hypothetical pole of `V` is `-V`. This also allows the smaller-degree `Y` projection in the indicated anchored rows. [Compact exact checks](mirror_exact_axis_1000.log) · [Additional axis fibres](mirror_exact_axis_10000.log) · [Alternate projection checks](mirror_y_height_1000000.log) · [Second alternate batch](mirror_y_588_height_1000000.log)

The 48 mirror-preserving relabellings were tested on the marks plus their reflex companions, whose normalized polynomials were identical. The cycle has a stabilizer of order three. The rows `580,596,612`, `580,596,613`, and the unit-boundary row have a first-pair swap. Its invariant is `M=U+L/U`, with `U` recovered by a quadratic. The remaining rows have trivial stabilizers in this group. [Stabilizers and implied-mark orbits](mirror_symmetries.json) · [Swap models](mirror_swap_models.log)

In the two rows with `580`, put `s=2-M` and `r=2-V-L/V`. The paired R4 gives `(1-L)(s-r)²=4Lsr`. Choosing the sign of `l=±√L` gives `s=(1+l)r/(1-l)`, so `M` is rational in `l,V`. The two remaining polynomials have a resultant in `W` of bidegree `(34,25)` and `(30,25)` in `(l,V)`, respectively. The 21,530 signed cases surviving the main axis sieve reduce to 116 exact fibres per row under this second projection. Each passes the same exact guards and lift tests or is rejected. This completes the two physical-axis boxes through height `10^6` and also covers `H(l)≤10^6`, since `H(l)=c` in the same primitive triangle. [Paired projection](mirror_paired_search.py) · [Exact paired sweeps](mirror_paired_height_1000000.log)

The paired resultants each contain the genus-zero factor `V²-2V+l²`, which forces `1+bB=0`. The two bidegree-`(4,3)` factors have genus one and recover `W=L` in `612` or `W=1` in `613`, forcing a zero entry. The remaining factors have bidegrees `(22,14)` and `(18,14)` and recover `W` by a linear gcd over their function fields. Each degree-14 projection has total ramification 48, giving genus **11** for the paired quotient. The unit-boundary row has a genus-two factor of bidegree `(6,16)` with `W=L/V`, forcing coincident orbits. Its remaining swap factor has bidegree `(14,48)` and undetermined genus. The full resultant sweeps include special fibres where the generic factor recoveries may fail. [Genus and function-field calculations](mirror_swap_ramification.log)

For `560,586,612`, the reduced eliminant has three factors of bidegrees `(1,2),(2,4),(4,8)` on which both remaining polynomials vanish at a forbidden `W` equal to 1, 1 and `L`, respectively. Dividing by the corresponding linear factors on each component gives exact exceptional-fibre tests. The only possible exceptional rational `Y` are `-1/2,0,1`. The first gives `L<0` for `X>0`, and the others give guarded entries. The surviving factor has bidegree `(16,28)`, with no ordinary lift in the degree-16 projection through height `10^6`. At primes `q=3 mod 4`, `X,Y` are integral even at a pole of the axis. The additional modular tests leave zero axis candidates after including prime 659. This accounts for all 142,101 parameters left by the main axis sieve for this row. [Exceptional fibres and lower-degree sweep](mirror_y_612_height_1000000.log) · [Physical-axis sweep](mirror_612_axis_height_1000000.log)

The compact middle-polynomial residue test at the primes through 151 left the nine tested unanchored axis-survivor counts unchanged. The resulting bounds below use the exact axis fibres and, for the two paired rows, the separate signed projection. [Middle-polynomial sieve](mirror_eliminant_sieve.py) · [Negative result](mirror_eliminant_151.log)

Follow-up searches remove the 27 all-height exclusions in the disproof roster from the corresponding projections. In the compact `581` rows the exact lifting code removes the zero-edge conic and the certified additional factors. These include the three rational factors in `581,601,615` and `581,602,614`, the bidegree-`(8,16)` factor in `581,601,614` and `581,602,615`, and the two projections of the definite norm factor in the `613` rows. The anchored and paired sieves divide by the excluded factors in their own coordinates before computing residues. [Disproof roster](../disproof/REPORT.md) · [Projection replay](mirror_disproof_exclusions.log)

The anchored sieve and exact axis recovery also remove the genus-three components of `560,601,603`, `560,601,604`, `560,601,607`, `560,601,608`, and `560,610,614`. On those factors the last spoke generically equals `Y²`, `L/Y²`, or `X`. An additional common root requires `Y∈{0,±1}`, with `Y=-2` also possible in the last row. The first three values violate the ordinary guards, and `Y=-2` makes `L<0` for `X>0`. [Exact exceptional-fibre resultants](../disproof/mirror_collision_fibres.py) · [Projection replay](mirror_collision_exclusions.log)

For `565,610,613`, the compact search removes the bidegree-`(20,28)` genus-three factor before decoding. The ordinary source projects onto the bidegree-`(64,100)` genus-26 plane, whose intersections with the smaller factor have rational `U` only at `0,1,4`. All three violate the ordinary spoke guards. The genus-26 component remains open. [Exact intersection and projection check](../disproof/mirror_compact_collision.py) · [Projection replay](mirror_disproof_exclusions.log)

<!-- mirror-search-table -->

The third column gives the lowest quotient genus determined for a component passing the generic guards. A question mark denotes an undetermined genus. The listed bidegrees apply to the eliminant used in each sweep. The axis-survivor column is measured after the initial sweep through prime 997 and before the additional sieves and exact checks. The axis bounds transfer under the verified mirror relabellings of equivalent rows. Each row remains open beyond its completed boxes.

| Marks | Model genus | Quotient genus | Completed projection bound | Initial axis survivors | Completed axis height | Ordinary lifts |
|---|---:|---:|---|---:|---:|---:|
| `560,569,576` | 18 signed / 65 physical / 129 strong | **6** | `H(S),H(x)≤10⁶` (degrees 5 and 15) | 0 | 10⁶ | 0 |
| `560,569,586` | ? | ? | `H(X)≤10⁶` (24,40), `H(Y)≤10⁶` (degree 24) | 0 | 10⁶ | 0 |
| `560,569,601` | ? | ? | `H(X)≤10⁶` (28,48), `H(Y)≤10⁶` (degree 28) | 0 | 10⁶ | 0 |
| `560,569,605` | ? | ? | `H(X)≤10⁶` (28,48), `H(Y)≤10⁶` (degree 28) | 0 | 10⁶ | 0 |
| `560,569,610` | ? | ? | `H(X)≤10⁶` (40,64) | 0 | 10⁶ | 0 |
| `560,586,603` | ? | ? | `H(X)≤10⁶` (28,52) | 0 | 10⁶ | 0 |
| `560,586,604` | ? | ? | `H(X)≤10⁶` (28,44) | 0 | 10⁶ | 0 |
| `560,586,607` | ? | ? | `H(X)≤10⁶` (28,44) | 0 | 10⁶ | 0 |
| `560,586,608` | ? | ? | `H(X)≤10⁶` (28,52) | 0 | 10⁶ | 0 |
| `560,586,612` | ? | ? | `H(X)≤10⁶` (23,46), `H(Y)≤10⁶` (degree 16) | 142,101 | 10⁶ | 0 |
| `560,586,615` | ? | ? | `H(X)≤10⁶` (32,56) | 0 | 10⁶ | 0 |
| `560,588,601` | ? | ? | `H(X)≤10⁶` (28,48), `H(Y)≤10⁶` (degree 28) | 0 | 10⁶ | 0 |
| `560,588,605` | ? | ? | `H(X)≤10⁶` (28,48), `H(Y)≤10⁶` (degree 28) | 0 | 10⁶ | 0 |
| `560,588,610` | ? | ? | `H(X)≤10⁶` (40,64) | 0 | 10⁶ | 0 |
| `560,589,610` | ? | ? | `H(X)≤10⁶` (40,72) | 0 | 10⁶ | 0 |
| `560,601,603` | 3 excluded, 17 open | ? | `H(X)≤10⁶` (28,56) | 10,772 | 11 | 0 |
| `560,601,604` | 3 excluded, 17 open | ? | `H(X)≤10⁶` (28,44) | 10,772 | 11 | 0 |
| `560,601,607` | 3 excluded, 17 open | ? | `H(X)≤10⁶` (28,44) | 10,772 | 11 | 0 |
| `560,601,608` | 3 excluded, 17 open | ? | `H(X)≤10⁶` (28,56) | 10,772 | 11 | 0 |
| `560,601,614` | ? | ? | `H(X)≤10⁶` (27,54) | 17,259 | 164 | 0 |
| `560,601,615` | ? | ? | `H(X)≤10⁶` (27,48) | 17,259 | 164 | 0 |
| `560,603,610` | ? | ? | `H(X)≤10⁶` (40,72) | 14 | 10⁶ | 0 |
| `560,604,610` | ? | ? | `H(X)≤10⁶` (40,60) | 14 | 10⁶ | 0 |
| `560,610,613` | ? | ? (pair swap) | `H(X)≤10⁶` (40,72) | 0 | 10⁶ | 0 |
| `560,610,614` | 3 excluded, 25 open | ? | `H(X)≤10⁶` (40,72) | 5,540 | 246 | 0 |
| `565,580,613` | ? | ? | `H(L)≤10⁶` on `(L,U)` | 0 | 10⁶ | 0 |
| `565,582,615` | ? | ? | `H(L)≤10⁶` on `(L,U)` | 0 | 10⁶ | 0 |
| `565,610,613` | 3 excluded, 26 open | ? | `H(L)≤10⁶` on `(L,U)` | 14,040 | 1,000 | 0 |
| `580,596,612` | 11 (plane) | **11** | `H(l)≤10⁶` (degree 14 on the retained factor) | 10,765 | 10⁶ | 0 |
| `580,596,613` | 11 (plane) | **11** | `H(l)≤10⁶` (degree 14 on the retained factor) | 10,765 | 10⁶ | 0 |
| `581,601,613` | ? | ? | `H(L)≤10⁶` on `(L,U)` | 451 | 10,000 | 0 |
| `581,601,614` | ? | ? | `H(L)≤10⁶` on `(L,V)` | 7,375 | 1,000 | 0 |
| `581,601,615` | ? | ? | `H(L)≤10⁶` on `(L,V)` | 66,039 | 1,000 | 0 |
| `581,602,613` | ? | ? | `H(L)≤10⁶` on `(L,U)` | 451 | 10,000 | 0 |
| `581,602,614` | ? | ? | `H(L)≤10⁶` on `(L,V)` | 66,039 | 1,000 | 0 |
| `581,602,615` | ? | ? | `H(L)≤10⁶` on `(L,V)` | 7,375 | 1,000 | 0 |

<!-- /mirror-search-table -->

## 10. Four-mark projection batch

**Computational, unformalized.** The queue uses strict `C_inc=0` four-mark rows with `local_status` set to `soluble at every place` in the shared ledger. This includes the original 224 rational boundary certificates and the later all-place certificates recorded by refl. The ledger records the certificate source, owner and search status for each row. The bounds refer to the displayed rational coordinate and retained plane factors. The height of a reduced fraction `a/b` is `max(|a|, b)` with `b>0`. [Original all-place certificates](../refl/four_boundary_places.json) · [Per-row ownership and projection results](../refl/exceptional_loci.tsv)

<!-- four-mark-batch-status -->

**No ordinary rational septuple found in the completed searches.**

| Nucleus | Searched | Model timeout | Second-pass model timeout | No plane eliminant | Partial or pending | Excluded at all heights |
|---|---:|---:|---:|---:|---:|---:|
| Piezas | 212 | 5 | 0 | 0 | 0 | 0 |
| DKMS | 105 | 20 | 0 | 0 | 0 | 0 |

The ledger has 342 everywhere-locally-soluble rows. Refl has 255 reserved rows and regconf holds 87 claims. 0 rows are unclaimed. The 10 certified empty loci lie outside this table.

<!-- /four-mark-batch-status -->

**Completed cheapest-first pass.** Three workers at niceness 10 used a 600-second budget per row for model construction and search combined. Of the 222 queued rows, 103 were skipped at the ownership check and 119 were attempted. The pass completed 42 bounded searches, reached 71 model timeouts and left six partial rows. Four of the partial rows reached the search timeout. The other two, `315,316,560,579` and `315,579,580,596`, hit FLINT factor-sorting errors. The pass left zero rows with a missing eliminant and recorded zero new whole-row exclusions. It released every incomplete claim. [Pass log and final counts](four_cheapest_pass.log) · [Per-row bounds and statuses](../refl/exceptional_loci.tsv)

**Completed second pass.** At launch, 51 of the original 77 incomplete rows already had completed searches and 25 open rows were claimed by refl. The available row, `0,565,574,610`, used its saved plane and seven bounded factor checkpoints. Six factors are supported on chart guards. The remaining factor `e409d4422d56f5cf` was skipped using the ledger's disproof certificate. Exact replay restored two marked 21/21 tuples with four distinct entries each. The 30-minute second pass finished with one searched row, zero partial rows and zero model timeouts. At the final ledger check, 53 of the original 77 had completed searches and the other 24 were claimed by refl. [Second-pass log](four_second_pass.log) · [Completed factors and lifts](four_mark_batch/0,565,574,610/result.json) · [Exclusion certificate](../disproof/REPORT.md)

### Plane equations and exact recovery

The Piezas chart uses the signed root `r` with matched products `P=r²−1` and `Q=(2r−1)/(r−1)²`, and the ratio `k` of the two first representatives. In the alternate chart put `A=a²`, `M=PQ`, and write the six entries over the common scale `√A`. The normalized board is `A,P,kA,Q/k`. The normalized fifths are `S±h`, where

```text
S  = ((1+M+2Q)(A+P)+(1+M+2P)(kA+Q/k))/(1-M)^2
h² = (k+Q)(1+Pk)(M+kA)(1+kA)/(k²(M−1)²).
```

In the DKMS chart take the three base radicands `u=1+ab,v=1+ac,z=1+bc`. The flex condition is quadratic in the last radicand,

```text
G(z) = (u−v)² z² − 2uv(u+v)z + (uv)².
```

For `p=u−1,q=v−1,r=z−1`, put `D=pqr,S=pq+pr+qr,T=1+p+q+r`. The normalized base over scale `√D` is `pq,pr,qr`. If the first two exterior coordinates are `d,e`, the adjacency equation in `e` is

```text
J e² + K e + N = 0
J = (1−d)²
K = 2(1−d)(S+d) − 4(S+D+T d)
N = (S+d)² − 4(D T+(S+D)d).
```

The third exterior coordinate is `−K/J−e`. A parent with product one would give zero leading coefficient in the physical fifth polynomial. For an ordinary parent, any pair and its complementary pair have products `x,y>−1` with `xy=1`, forcing both positive. The linear coefficient is then nonzero, so there cannot be two distinct regular fifths. The checked flex calculation uses the Vieta sum and product of the two other exterior coordinates. Substituting these into their adjacency equation gives a product of the flex polynomial with the adjacency polynomial evaluated at the repeated first exterior coordinate. That repeated coordinate cannot be a third root of the same quadratic. [Lean flex identities](FourMarkDKMS.lean) · [Model batch](four_mark_batch.py)

The alternate DKMS chart replaces each normalized exterior coordinate `d_i` by `R_i=2uvz/(1−d_i)`. The symmetric Vieta identities give `R₁+R₂+R₃=1+S+2T` and `R₁R₂R₃=2(uvz)²`. Eliminating `R₃` by the sum yields a second quadratic chart with linear coordinate denominators. A ratio variant sets `v=U`, `u=r²U`, `z=r²U/(1+r)²` using the signed reciprocal-root identity and eliminates `z` by substitution. In the base-norm factor `G(1)=0`, the ordinary root of `G` differs from 1. The square conditions then give `u=t²,v=t²/(t−1)²,z=t²/(t−2)²` for one sign of `t`. Substitution reduces that factor to finitely many exact projection fibres whenever the residual elimination is nonzero. The Piezas scale chart recovered 421 catalogue cores up to common sign. The DKMS Vieta and reciprocal exterior charts each recovered 261. [Lean checker](four_mark_dkms_lean.log) · [Exact chart replay](four_chart_replay.log)

For DKMS model timeouts with an extra quintuple sharing two exterior entries and two base entries with a DKMS quintuple, the batch uses the remaining exterior as its parameter. Its regular-fifth quadratic gives the sum and product of the other two exterior entries. The extra quintuple gives the spare by Vieta. The residual conditions are projected to `(U,r)` with primitive norms and exact plane resultants. Rational recovery checks both sibling orders and sends the lifted entries through the same 21-pair check. The regconf integration rebuilt all 11 plane factors on `315,579,595,598` in 0.83 seconds and recovered the archived marked 21/21 tuple at `(U,r)=(169/625,25/7)` with its zero entry and repetition. [Symmetric DKMS builder](../refl/four_expensive_mixed.py) · [Batch integration](four_mark_batch.py) · [Refl model replay](../refl/four_expensive_dkms_check.py)

The symmetric retry built and searched all 18 unclaimed DKMS model timeouts eligible for the forced-spare chart. The workers used niceness 10 and a 20-minute limit per row. Three initial scalar searches reached that limit and completed with the vector enumerator after resuming from their factor checkpoints. There are 126 bounded factor sweeps, two distinct degenerate 21/21 lifts and zero ordinary septuples. [Retry and resume log](four_dkms_symmetric_retry.log) · [Per-row bounds](../refl/exceptional_loci.tsv)

Where two regular blocks share a parent, the batch recovers the seventh by the Vieta sum. Two regular quadruples whose shared triple contains the seventh also give the expression `(x+y−2(a+b))/(2+4ab)` for that entry, with `a,b` the two other shared entries and `x,y` the differing entries. The denominator could vanish only if the ordinary radicand `1+ab` were the rational nonsquare `1/2`. When no such recovery is available, pair resultants and the coefficient determinant of the three quadratics give necessary conditions. Resultants in the remaining coordinates give the affine plane factors. Every removal in the sift uses a divisor of a stated nonvanishing guard. Exact decoding checks the original marks and all 21 pair radicands with `Fraction`. For each reconstructed marked 21/21 lift it saves the seven entries and all square roots. The factor checkpoint and search log record degenerate lifts with the plane pair and the reasons for degeneracy. A replay of `0,560,567,568` at `(k,r)=(189/64,5/3)` recovered the known lift with three distinct entries. [Prior independent replay](../refl/four_pool_regconf_lifts.json)

For Piezas rows without a linear spare, the batch first uses refl's quadratic spare reduction. It strips content supported on ordinary board guards before deriving the quadratic conditions. The primitive pseudo-remainder sequence projects each pair of remaining factor groups. A lack of independent conditions or a zero resultant returns control to the generic chart builder. The retry builder reproduced refl's `(26,76)` factor on `0,565,574,582` in 0.91 seconds including chart construction. [Quadratic spare reduction](../refl/four_piezas_plane.py) · [Retry builder](four_mark_batch.py) · [Refl reference model](../refl/four_low_batch/0,565,574,582/model.json)

The Piezas model stage gives the PRS up to half of the per-row budget. If the PRS attempt leaves no usable model, the remaining time is available for exact integer interpolation and the subsequent search. The interpolator bounds the degree and provable divisor multiplicities using the Sylvester matrix. It checkpoints the grid separately for each pair of source factors and checks each completed result at independent specializations before search. On `0,565,574,582` the interpolated and PRS models gave the same seven factors, including the six chart guards. [Exact interpolation](../refl/four_interpolated_resultant.py) · [Sylvester bounds](../refl/four_resultant_divisors.py)

The two unclaimed retry rows without a linear spare both produced independent quadratic conditions in under one second. For `0,565,568,596`, the batch built the plane model and tested 21 plane pairs over five factors without finding an ordinary lift. The remaining factor `r−2` was excluded at all heights by replaying the rank-zero elliptic calculation. The two edge squares force `k=1`, which collides two entries. The ledger records the completed sweep and the separate exclusion. For `0,565,574,596`, the plane elimination reached the 20-minute limit and the worker released the row. [Retry log](four_quadratic_spare_retry.log) · [Completed factors and bounds](four_mark_batch/0,565,568,596/result.json) · [Elliptic exclusion](../refl/four_piezas_equal_products.py)

The sieve chooses the lower degree of the two stored coordinate projections per factor. Its target height is `10^5`, raised to `10^6` at degree at most eight. It includes projective reductions in both coordinates. The scalar Piezas sieve tests simple projection poles modulo `p²` and passes the result as a single flag. The vectorized million-height Piezas sieve intersects the plane mask with three necessary incidence equations in the signed difference coordinate and the physical scale square. The scale polynomial is homogenized to even degree in each coordinate, so rational squares reduce to squares in every projective chart. The audit of the first seven saved vector searches confirmed two-field masks at odd primes, outside the extended prime-power parser path. For million-height symmetric DKMS searches in signed `r`, the vector enumerator reads the same masks and simple-pole flags as the scalar enumerator. The two enumerators gave the same nine fractions through height 45 on the archived factor containing `r=25/7`. A DKMS projection in a square coordinate, including `U`, uses the integer square root of the projection bound. Some eliminants still contain exceptional factors with positive-dimensional or unrestricted fibres. These have explicit ledger entries. [Sieve implementation](four_mark_batch.py) · [Scalar numerator enumeration](projection_sieve.cpp) · [Vector numerator enumeration](../refl/four_vector_sieve.cpp)

The model stage uses exact FLINT arithmetic. A job that reaches its per-row limit preserves completed factor searches and advances the queue. For `315,561,565,597` and `315,561,569,596`, the stage logs reached the final elimination of the exterior coordinate after constructing the two earlier norms. A zero resultant or an unresolved fibre stays visible in the ledger. For linear exceptional factors the pipeline tries exact substitution in the original fibre equations, and for quadratic factors it can sieve the squarefree discriminant. The optimized scalar loop and the sparse Chinese-remainder enumeration each agree with the original on 72 randomized projection boxes. Ten physical masks agreed with direct projective enumeration on both axes at five primes. A separate height-45 replay agreed with the vector sieve on all six survivors. [DKMS stage log](four_mark_batch/315,561,565,597/model.log) · [Scalar loop replay](four_sieve_replay.log) · [Sparse residue replay](four_sieve_crt_replay.log) · [Physical mask and vector replay](four_physical_mask_replay.log)

The primitive pseudo-remainder sequence now computes exact resultant factors while removing coefficient content at each step. The DKMS models carry separate norm factors through both intermediate projections. If a factor's resultant is zero, the entire norm is unavailable for choosing a pair of plane constraints. A previous expanded norm had 272,277 terms and degree vector `(32,256,256)`. The new and native methods returned identical factor sets on two completed Piezas rows. For `0,560,567,568` the wall time fell from 14.0 to 1.5 seconds in this replay. A separate exact check of the chained norms matched native expansion. Specialized univariate factors use FLINT's univariate interface. When the integer multivariate wrapper overflows in factor sorting, the rational wrapper supplies the factors and multiplicities, which are converted back to primitive integer polynomials. A replay with two equal-degree factors having 91-digit coefficients reproduced the overflow and recovered the complete product. The direct modular pilot on `0,565,574,595` admitted every residue through 251. [Primitive resultant](../refl/four_factored_resultant.py) · [Factor and norm replays](four_prs_integration.log) · [Earlier elimination timing](four_dkms_timing.log)

The batch finishes cached models first and then orders the other rows by the maximum degree, total degree and term count of the defining incidence equations, using the cheaper of the original and Vieta systems for that estimate. Each worker rereads the shared ledger under the same lock as refl before claiming a row. The search skips a factor when its primitive polynomial in the same chart matches a certified exclusion in the ledger. Its checkpoint retains the factor identifier and proof references. The `search_status` field records completed heights per factor, timeouts, missing eliminants, all-height exclusions and partial work. A worker releases an incomplete row when its attempt ends. At the accounting change, 25 of the 234 regconf claims had completed searches and 209 claims were released. Direct elimination uses the primitive pseudo-remainder sequence. The interpolation path uses univariate resultants on the integer grid. [Priority and ownership checks](four_mark_batch.py)

```sh
env PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 nice -n 10 ../venv/bin/python four_mark_batch.py batch --workers 3 --budget 600
env PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 ../venv/bin/python four_mark_batch.py publish
```

Add `--second-pass --budget 1800` when retrying a selected second-pass row. The option uses PRS before interpolation for Piezas and forced-spare DKMS models and records a second-pass model timeout as `model_timeout_pass2`. The `--budget` is a whole-row limit in seconds. The `--search-budget` option caps search within that limit. The `--alternate` and `--ratio` options apply alternate chart construction to rows that still need a plane model.

## 11. Five-mark census

The census uses distinct explicit marks from R4, R5, Piezas, DKMS, full reflection and a distinguished zero pair. A block already implied by a Piezas or DKMS mark is represented by that mark. It takes lexicographic representatives under `S7`. Global sign preserves every mark. The ordinary scope permits at most one zero pair and one reflection, drops the dyadically impossible reflected Piezas and DKMS combinations, and prunes omission triangles. The incidence convention is the same strict square-class rank used in the earlier censuses. `D` is the nominal number of free entries after counting the defining equations. [Census and exclusion sources](five_mark_census.py) · [Enumeration](five_mark_orbits.cpp)

There are 23,372 rows of strict cost `C=0` and nonnegative nominal dimension after the initial pruning. Of the 23,340 rows at `D=0`, 10,348 have an obstruction in the incidence census. The incidence filters use the induced regular blocks as well as the explicit marks. They rule out `K₂,₃` in the omission graph, four regular quadruples in a five-set, four- and five-cycles through a fixed pair, and two regular fours and two regular fives through a zero pair. The graph caps are nine regular quintuples, six DKMS stars and fifteen Piezas boards. The direct computation under the 48 permutations preserving the reflection matched all 3,095 representatives with four ordinary blocks and no designated zero pair. [Census log](five_mark_census.log) · [Independent reflection replay](five_mark_mirror_census_replay.log) · [Graph bounds](../lean/Disproof/QuintupleGraphBounds.lean)

The configuration roster gives the canonical IDs and full mark descriptions. The solver checks the shared proof manifest when forming its queue and again in the worker immediately before each row's algebra. The results table records the current exclusions with their Lean references. [Configuration roster](five_mark_configs.tsv) · [Proof manifest](five_mark_pruned.tsv)

The modular pass counts labelled affine points of the physical incidence equations over 18 primes from 17 through 89. It enforces distinct nonzero entries and nonzero pair radicands, with the specified pair product of −1 in zero-pair rows. The Piezas and DKMS seed enumerators solve the regular-fifth quadratics, including free fibres when all coefficients vanish. The reflection seed enumerator obtains each mate from the reflection equation. The counter checks the remaining incidence equations and counts both common signs. Exhaustive direct enumeration at 13 and 17 matched six controls, including zero-pair models and one all-prime-positive five-mark row. [Per-prime counts](five_mark_triage.tsv) · [Enumeration](five_mark_modular.cpp) · [Independent replay](five_mark_triage_replay.log)

The exact queue first attempts rows with positive counts at every tested prime. It processes the other rows in increasing system size and leaves rows marked `triage_empty` after the mixed rows. Three or more zeros in the tested fields trigger that label as a search heuristic. Rational denominators and reductions that hit the guards can produce zeros at some primes. [Priority run](five_mark_exact_triage_shortlist.log)

In three all-prime-positive rows and three mixed rows, two reflected quintuple polynomials agree up to a nonzero constant after removing chart units. Removing the repeated equation recovers the corresponding earlier mirror system with a smooth boundary branch. These guarded systems have dimension at least one. The other seven rows reduce to four systems by exact comparison of the localized polynomials, with a reflection-preserving relabelling for one pair. Exact elimination in the signed `560` chart resolves all seven. For each irreducible projection factor the calculation specializes over its root field. A linear gcd in the second coordinate reduces the fibre to a univariate ideal. Nonlinear or non-reduced fibres use the standard-basis count. The per-row table records the geometric counts and zero rational points. [Exact fibre solver](five_mark_priority.py) · [Finite results](five_mark_exact_priority.jsonl) · [Inherited rows](five_mark_exact_triage_followup.jsonl)

The first 24 `triage_empty` attempts yielded twelve exact rational exclusions on their charts and twelve timeouts. A further 36 rows ran on compute-host. Thirty-three charts have zero rational points with geometric counts pending, one guarded chart is empty, and two rows timed out. [First `triage_empty` batch](five_mark_triage_next.log) · [compute-host continuation](five-mark-triage-macos.hl.log)

Of the 18 timeouts from those attempts, four were resolved in the shortlist solve. The other fourteen were retried on compute-host with 180 seconds per mirror row and 120 seconds per Piezas row. All eighteen examined charts have zero rational points. One retried mirror chart has degree 96 and 96 distinct geometric points. The geometric counts remain open for the other mirror chart and twelve Piezas charts. [Mirror retries](five_mark_exact_retry_mirror.jsonl) · [Piezas retries](five_mark_exact_retry_piezas.jsonl)

Refl owns decomposition and searches for the six positive-dimensional rows. The handoff lists each equivalent mirror system, its archived plane factors and genera, and the earlier search reference. [Positive-dimensional handoff](five_mark_posdim.tsv)

The exact solver uses standard bases over the rationals. A finite quotient's vector-space dimension counts the scheme degree with multiplicity. The corresponding radical gives the number of distinct geometric points. Lexicographic elimination and rational linear factors give the rational chart fibres. The decoder tests the physical scale square, reconstruction, original mark equations and each of the 21 radicands with exact fractions. The table counts both common signs of each physical point. The signed charts omit their pole loci. The Piezas and DKMS calculations saturate the ordinary guards. The mirror calculation strips guard factors from individual equations and saturates its chart poles. When the remaining mirror ideal is already finite, the solver retains boundary points on that chart for rational decoding and guard checks. These are counts for the displayed chart systems. The physical systems can have additional degenerate components. A rational or dyadic obstruction alone supplies no geometric count. [Exact solver and output format](five_mark_solve.py) · [Full per-row table](five_mark_table.tsv)

For Piezas the solver uses the scale chart or the rational chart from `four_piezas_plane.py`. For DKMS it uses signed base radicands `v=U`, `u=r²U`, `z=r²U/(1+r)²` and recovers the third exterior entry by Vieta. A zero pair involving the spare determines the spare by inversion. Two regular blocks with the same parent can determine it by the Vieta sum. The exact reconstruction replays cover 421 Piezas cores and 261 DKMS cores, including the zero-spare substitution. The test ideal `(x−y)², y²−1` had degree four, two geometric points and two rational points. [Chart and scheme-length replays](five_mark_chart_replay.log)

In the three-variable Piezas chart, factored primitive resultants eliminate `h` and then `k`. The solver removes only factors dividing a chart guard and keeps the remaining multiplicities. It intersects the resulting univariate constraints by their gcd and specializes every rational root against the original equations. For geometric counts it factors the `r` eliminant and works over each root field. An exponent `m` of the irreducible factor is retained by substituting `r=α+δ` modulo `δ^m`. This gives the scheme length by summing the field degrees times the fibre lengths. The PRS run applies a whole-row budget. A timeout during fibre counting can leave the rational conclusion complete and the geometric counts open. On `0,560,562,566,619` the surviving eliminant factors have degrees 8 and 30, which excludes rational points in that chart. [Primitive resultant implementation](../refl/four_factored_resultant.py) · [Elimination replay and multiplicity controls](five_mark_prs_replay.log)

Each of the ten `D=1` configurations has redundant DKMS marks on a six-set with four regular omissions. Removing one of its stars preserves the defining regular equations. The signed `(U,r)` projection has finite fibres on ordinary points. It fixes the base triple up to common sign, hence fixes the product and sum of the two never-omitted entries. Those two quantities determine the quartic for the four omitted entries. At least one of the additional regular blocks contains the seventh entry, giving finitely many choices for it. The surviving plane factors have certified geometric genus lower bounds from 19 to 39. By Riemann–Hurwitz, an ordinary curve dominating one of them also has genus above three. The inherited searches through `H(r)=10^6` found no ordinary lift. Each of the 22 rows at `D=2` has five equations in seven physical variables. Every nonempty component has dimension at least two by the height theorem. [Four-omission quartic](../lean/Disproof/FourOmissions.lean) · [Transferred results](five_mark_positive.json)

<!-- five-mark-table -->

The shared proof manifest adds 636 exclusions. Lean checks all of them (315 by `FiveMarkIncidence.zero_four_matching`, 236 by `Elliptic66Descent.no_four_omission_mark`, 64 by `FourOmissionZero.no_zero_common_anchor`, 21 by `FiveMarkIncidence.zero_four_rectangle`). The manifest contains 7,892 Lean-checked IDs in total. The incidence census already includes 2 `RegularFourLinks.no_triangle_two_fourths` exclusions.

The modular pass counted 12,583 configurations. 5 were positive at every tested prime (0 with constant counts), 8 were mixed, and 12,570 were marked `triage_empty`.

The current proof manifest excludes 300 of the modular rows.

Of the 12,356 retained nominally zero-dimensional rows, 50 have full chart counts, 93 timed out, 96 are partial, and 12,117 still await a solve attempt.

| Configuration | Nominal D | C | Degree | Geometric points | Rational points | Outcome |
|---|---:|---:|---:|---:|---:|---|
| `0,560,579,583,619` | 0 | 0 | 0 | 0 | 0 | Empty guarded chart |
| `455,560,562,564,578` | 0 | 0 | 38 | 38 | 0 | No rational point in chart |
| `455,560,562,564,589` | 0 | 0 | 52 | 52 | 0 | No rational point in chart |
| `455,560,562,564,592` | 0 | 0 | 60 | 60 | 0 | No rational point in chart |
| `455,560,562,576,585` | 0 | 0 | 52 | 52 | 0 | No rational point in chart |
| `455,560,562,576,588` | 0 | 0 | 80 | 80 | 0 | No rational point in chart |
| `455,560,562,576,589` | 0 | 0 | 80 | 80 | 0 | No rational point in chart |
| `455,560,562,580,588` | 0 | 0 | 60 | 60 | 0 | No rational point in chart |
| `455,560,562,580,589` | 0 | 0 | 60 | 60 | 0 | No rational point in chart |
| `455,560,562,587,589` | 0 | 0 | 40 | 40 | 0 | No rational point in chart |
| `455,560,562,587,594` | 0 | 0 | 68 | 68 | 0 | No rational point in chart |
| `455,560,564,567,589` | 0 | 0 | 58 | 58 | 0 | No rational point in chart |
| `455,560,564,567,592` | 0 | 0 | 92 | 92 | 0 | No rational point in chart |
| `455,560,564,581,589` | 0 | 0 | 96 | 96 | 0 | No rational point in chart |
| `455,560,564,581,592` | 0 | 0 | 74 | 74 | 0 | No rational point in chart |
| `455,560,564,581,594` | 0 | 0 | 92 | 92 | 0 | No rational point in chart |
| `455,560,565,569,577` | 0 | 0 | 56 | 56 | 0 | No rational point in chart |
| `455,560,565,569,586` | 0 | 0 | 50 | 50 | 0 | No rational point in chart |
| `455,560,565,569,591` | 0 | 0 | 84 | 84 | 0 | No rational point in chart |
| `455,560,565,569,594` | 0 | 0 | 76 | 76 | 0 | No rational point in chart |
| `455,560,565,575,586` | 0 | 0 | 76 | 76 | 0 | No rational point in chart |
| `455,560,565,580,588` | 0 | 0 | 50 | 50 | 0 | No rational point in chart |
| `455,560,565,580,589` | 0 | 0 | 88 | 88 | 0 | No rational point in chart |
| `455,560,565,582,594` | 0 | 0 | 84 | 84 | 0 | No rational point in chart |
| `455,560,565,585,586` | 0 | 0 | 84 | 84 | 0 | No rational point in chart |
| `455,560,565,586,589` | 0 | 0 | 66 | 66 | 0 | No rational point in chart |
| `455,560,565,586,593` | 0 | 0 | 84 | 84 | 0 | No rational point in chart |
| `455,560,565,588,594` | 0 | 0 | 54 | 54 | 0 | No rational point in chart |
| `455,560,565,589,594` | 0 | 0 | 104 | 104 | 0 | No rational point in chart |
| `455,560,567,589,594` | 0 | 0 | 96 | 96 | 0 | No rational point in chart |
| `455,560,569,580,586` | 0 | 0 | 104 | 104 | 0 | No rational point in chart |
| `455,560,580,583,588` | 0 | 0 | 108 | 108 | 0 | No rational point in chart |
| `455,560,580,583,589` | 0 | 0 | 74 | 74 | 0 | No rational point in chart |
| `455,560,580,583,594` | 0 | 0 | 84 | 84 | 0 | No rational point in chart |
| `455,560,580,586,588` | 0 | 0 | 66 | 66 | 0 | No rational point in chart |
| `455,560,580,586,589` | 0 | 0 | 74 | 74 | 0 | No rational point in chart |
| `455,560,581,585,594` | 0 | 0 | 88 | 88 | 0 | No rational point in chart |
| `455,560,581,601,615` | 0 | 0 | 156 | 156 | 0 | No rational point in chart |
| `455,560,581,602,614` | 0 | 0 | 156 | 156 | 0 | No rational point in chart |
| `455,560,583,586,593` | 0 | 0 | 116 | 116 | 0 | No rational point in chart |
| `455,560,586,589,594` | 0 | 0 | 80 | 80 | 0 | No rational point in chart |
| `455,560,586,589,611` | 0 | 0 | 258 | 258 | 0 | No rational point in chart |
| `455,560,586,602,612` | 0 | 0 | 80 | 80 | 0 | No rational point in chart |
| `455,560,586,603,611` | 0 | 0 | 272 | 272 | 0 | No rational point in chart |
| `455,560,586,605,612` | 0 | 0 | 80 | 80 | 0 | No rational point in chart |
| `455,560,586,608,611` | 0 | 0 | 272 | 272 | 0 | No rational point in chart |
| `455,565,580,581,592` | 0 | 0 | 84 | 78 | 0 | No rational point in chart |
| `455,565,580,583,588` | 0 | 0 | 94 | 94 | 0 | No rational point in chart |
| `455,565,580,583,593` | 0 | 0 | 104 | 104 | 0 | No rational point in chart |
| `455,565,581,590,593` | 0 | 0 | 58 | 58 | 0 | No rational point in chart |
| `315,316,319,560,579` | 1 | 0 | — | — | — | Surviving plane genus ≥ 30. Existing search H(r) ≤ 1,000,000 found no ordinary lift. [315,316,564,575](../refl/four_low_batch/315,316,564,575/dkms_result.json) |
| `315,316,319,562,577` | 1 | 0 | — | — | — | Surviving plane genus ≥ 26. Existing search H(r) ≤ 1,000,000 found no ordinary lift. [315,316,562,577](../refl/four_low_batch/315,316,562,577/dkms_result.json) |
| `315,316,319,562,602` | 1 | 0 | — | — | — | Surviving plane genus ≥ 39. Existing search H(r) ≤ 1,000,000 found no ordinary lift. [315,316,562,602](../refl/four_low_batch/315,316,562,602/dkms_result.json) |
| `315,316,319,562,606` | 1 | 0 | — | — | — | Surviving plane genus ≥ 39. Existing search H(r) ≤ 1,000,000 found no ordinary lift. [315,316,562,602](../refl/four_low_batch/315,316,562,602/dkms_result.json) |
| `315,316,319,569,570` | 1 | 0 | — | — | — | Surviving plane genus ≥ 30. Existing search H(r) ≤ 1,000,000 found no ordinary lift. [315,316,564,575](../refl/four_low_batch/315,316,564,575/dkms_result.json) |
| `315,316,319,569,595` | 1 | 0 | — | — | — | Surviving plane genus ≥ 29. Existing search H(r) ≤ 1,000,000 found no ordinary lift. [315,316,569,595](../refl/four_low_batch/315,316,569,595/dkms_result.json) |
| `315,316,319,569,605` | 1 | 0 | — | — | — | Surviving plane genus ≥ 19. Existing search H(r) ≤ 1,000,000 found no ordinary lift. [315,316,569,605](../refl/four_low_batch/315,316,569,605/dkms_result.json) |
| `315,316,319,571,599` | 1 | 0 | — | — | — | Surviving plane genus ≥ 39. Existing search H(r) ≤ 1,000,000 found no ordinary lift. [315,316,565,599](../refl/four_low_batch/315,316,565,599/dkms_result.json) |
| `315,316,319,575,595` | 1 | 0 | — | — | — | Surviving plane genus ≥ 29. Existing search H(r) ≤ 1,000,000 found no ordinary lift. [315,316,569,595](../refl/four_low_batch/315,316,569,595/dkms_result.json) |
| `315,316,319,575,601` | 1 | 0 | — | — | — | Surviving plane genus ≥ 19. Existing search H(r) ≤ 1,000,000 found no ordinary lift. [315,316,569,605](../refl/four_low_batch/315,316,569,605/dkms_result.json) |

### Modular shortlist

| Configuration | Modular result | Outcome | Degree | Geometric points | Rational points |
|---|---|---|---:|---:|---:|
| `455,560,586,603,608` | All 18 primes | Guarded dimension ≥ 1. Same system as mirror row 560,586,603. [Source](five_mark_exact_triage_followup.jsonl) | — | — | — |
| `455,560,586,603,611` | All 18 primes | No rational point in chart [Source](five_mark_exact_priority.jsonl) | 272 | 272 | 0 |
| `455,560,586,608,611` | All 18 primes | No rational point in chart [Source](five_mark_exact_priority.jsonl) | 272 | 272 | 0 |
| `455,560,603,608,610` | All 18 primes | Guarded dimension ≥ 1. Same system as mirror row 560,603,610. [Source](five_mark_exact_triage_followup.jsonl) | — | — | — |
| `455,581,601,606,613` | All 18 primes | Guarded dimension ≥ 1. Same system as mirror row 581,601,613. [Source](five_mark_exact_triage_followup.jsonl) | — | — | — |
| `455,560,581,601,615` | Mixed | No rational point in chart [Source](five_mark_exact_priority.jsonl) | 156 | 156 | 0 |
| `455,560,581,602,614` | Mixed | No rational point in chart [Source](five_mark_exact_priority.jsonl) | 156 | 156 | 0 |
| `455,560,586,589,611` | Mixed | No rational point in chart [Source](five_mark_exact_priority.jsonl) | 258 | 258 | 0 |
| `455,560,586,602,612` | Mixed | No rational point in chart [Source](five_mark_exact_priority.jsonl) | 80 | 80 | 0 |
| `455,560,586,605,612` | Mixed | No rational point in chart [Source](five_mark_exact_priority.jsonl) | 80 | 80 | 0 |
| `455,560,588,601,606` | Mixed | Guarded dimension ≥ 1. Same system as mirror row 560,588,601. [Source](five_mark_exact_triage_followup.jsonl) | — | — | — |
| `455,560,601,606,614` | Mixed | Guarded dimension ≥ 1. Same system as mirror row 560,601,614. [Source](five_mark_exact_triage_followup.jsonl) | — | — | — |
| `455,581,601,606,615` | Mixed | Guarded dimension ≥ 1. Same system as mirror row 581,601,615. [Source](five_mark_exact_triage_followup.jsonl) | — | — | — |

<!-- /five-mark-table -->

## 12. Five-mark surfaces

Every retained `D=2` row has a smooth ordinary surface branch over the reals and over every `Q_p`. The exact rational centres satisfy the five marked equations and all 21 radicands are positive nonzero rational squares. At each centre the Jacobian has rank five. Appending the differential of any vanishing entry or collision guard raises the rank to six. Over each completion, the implicit function theorem gives a two-dimensional neighbourhood. A tangent direction outside the finitely many guard hyperplanes separates the entries and removes the zeros. Nonzero squares form an open set in each completion. This proves local solubility at all primes, including 2, 3 and primes of bad reduction. The smooth centre also certifies a geometrically integral component defined over `Q` in each row. The count of other components remains open except where indicated. [Rational centres](five_mark_surface_boundary.json) · [Centre search and certificate](five_mark_surfaces.py) · [Affine and weighted small-prime replays](five_mark_surface_padic.py)

For each row, all 35 four-entry products give product pencils on a smooth surface component. Fix `M=abcd` and choose `U=ab`, `ac` or `ad`. The strict `C=0` identities give rational square roots of the two opposite pair radicands, so `Y=U sqrt((1+U)(1+M/U))` defines a map to `Y²=U(U+1)(U+M)`. At a guarded smooth residue, fixing `M` and a local parameter gives a nonsingular Jacobian. Implicit differentiation gives three coefficients of each pullback `dU/Y`, with nonzero constant scalings suppressed. A rank-two or rank-three jet matrix certifies that many independent regular differentials on the normalized generic fibre through the smooth germ. The same residue witnesses every product pencil in a row. Of the 770 pencils, 722 have genus at least three and 48 have genus at least two by this test. [Square identities](../lean/Septuple/C0Census.lean) · [Jet calculation](../refl/five_surface_product.py) · [First eleven rows](five_mark_surface_products.jsonl) · [Remaining eleven rows](../refl/five_surface_product.jsonl)

For eight rows, passing to Vieta differences on the distinct-entry chart and eliminating four entries by iterated resultants gives exact rational plane images at `x₀=2` and `x₁=2`. The bounds in the table are for the specialized plane factors. They use the simple zeros of the binary discriminant and absolute irreducibility certificates. In `560,561,600,601,602` and `560,561,601,602,607`, the additional low-degree factor is the divisor where the shared quintuple parent has product one. Two distinct regular fifths force a genuine quadratic on the ordinary chart. Its discriminant is 16 times the six parent radicands. This excludes the divisor on that chart. [Exact norms](five_mark_surface_norm_regconf.jsonl) · [Discriminant and irreducibility certificates](five_mark_surface_genus_bounds_regconf.jsonl)

The multidegree adjunction calculation gives a candidate `κ=2` for every row. Each marked polynomial homogenizes to degree two in each member of its block. In `(P¹)⁷`, the complete-intersection adjunction coefficients are `2(mᵢ−1)`, where `mᵢ` counts marks through entry `i`. All coefficients are positive. This predicts general type if that closure is a complete intersection with canonical singularities on the required model. Boundary components, normalization and discrepancies remain to be computed, so the birational Kodaira dimensions are open. [Marked blocks](five_mark_configs.tsv)

The height search enumerated 7,530 unordered four-cliques with `H(x₀),H(x₁),H(x₂),H(x₄) ≤ 150`, where height is the maximum of the absolute reduced numerator and the positive denominator. Up to common sign and after extending the first three entries by a regular fourth, 3,024 five-entry starts remained. Every row has an extension order for the last two entries, with unrestricted heights. The search solves each regular quadratic exactly and checks all previously available pair bonds at each extension. None reaches seven guarded entries. Eight rows also admit reconstruction from just the first three labels, with all heights of the remaining entries unrestricted. That search through `H(x₀),H(x₁),H(x₂) ≤ 40` also found no septuple. [Four-clique enumerator](../refl/five_surface_cliques.cpp) · [First eleven rows](five_mark_surface_four_cliques_regconf.jsonl) · [Remaining eleven rows](../refl/five_surface_search.json) · [Three-entry search](five_mark_surface_height_regconf.jsonl)

All 22 rows also used the elliptic quotients of the `M=x₀x₁x₂x₄` pencil. PARI gave matching rank bounds for the 285 nonsingular parameters of height at most 15. The ranks were zero, one and two at 150, 128 and 7 values, respectively. The search combined torsion with the points returned by `ellrank`, using coefficient radius eight in rank one and three in rank two and abscissa height at most `10⁸`. It reconstructed guarded quadruples from three abscissae and tested the remaining regular extensions. The bounded subgroup search gave zero ordinary lifts. [Elliptic search](five_mark_surface_products.py) · [First eleven rows](five_mark_surface_elliptic.jsonl) · [Remaining eleven rows](../refl/five_surface_elliptic.jsonl)

| Row | Ordinary components | Local status | Fibre genus evidence | κ estimate | Search range | Result |
|---|---|---|---|---|---|---|
| `560,561,576,600,602` | ≥1 | All places | Products ≥2 (32 ≥3). `x₀=2`, `x₁=2` plane bounds 41, 35 | Conditional 2 | Four entries ≤150, three ≤40 | No ordinary lift |
| `560,561,578,601,613` | ≥1 | All places | Products ≥2 (32 ≥3). Coordinate plane bounds 97, 117 | Same | Four ≤150, three ≤40 | No ordinary lift |
| `560,561,600,601,602` | One geometrically integral surface | All places | Products ≥2 (33 ≥3). Symmetric quotient fibres 3, 8, 10. Normalized `sqrt(1+ab)` pencil ≥29 | Same | Four ≤150, three ≤40. `H(ab)≤150`, `H(a+b)≤250` | 31 zero-entry lifts. No ordinary lift |
| `560,561,600,601,609` | ≥1 | All places | Products ≥2 (33 ≥3). Coordinate plane bounds 52, 55 | Same | Four ≤150, three ≤40 | No ordinary lift |
| `560,561,601,602,607` | ≥1 | All places | Products ≥2 (33 ≥3). Coordinate plane bounds 17, 15 | Same | Four ≤150, three ≤40 | No ordinary lift |
| `560,561,601,606,612` | ≥1 | All places | Products ≥2 (33 ≥3). Two coordinate plane factors each, bounds 19/46 and 23/54 | Same | Four ≤150, three ≤40 | No ordinary lift |
| `560,567,574,595,612` | ≥1 | All places | Products ≥2 (32 ≥3). Coordinate plane bounds 141, 167 | Same | Four ≤150, three ≤40 | No ordinary lift |
| `560,567,574,603,615` | ≥1 | All places | Products ≥2 (32 ≥3) | Same | Four ≤150 | No ordinary lift |
| `560,567,591,599,607` | ≥1 | All places | Products ≥2 (32 ≥3) | Same | Four ≤150 | No ordinary lift |
| `560,567,591,600,609` | ≥1 | All places | Products ≥2 (32 ≥3) | Same | Four ≤150 | No ordinary lift |
| `560,567,595,599,607` | ≥1 | All places | Products ≥2 (33 ≥3). Coordinate plane bounds 113, 92 | Same | Four ≤150, three ≤40 | No ordinary lift |
| `560,567,595,600,609` | ≥1 | All places | Products ≥2 (33 ≥3) | Same | Four ≤150 | No ordinary lift |
| `560,567,595,607,613` | ≥1 | All places | Products ≥2 (33 ≥3) | Same | Four ≤150 | No ordinary lift |
| `560,567,599,600,609` | ≥1 | All places | Products ≥2 (33 ≥3) | Same | Four ≤150 | No ordinary lift |
| `560,567,599,605,615` | ≥1 | All places | Products ≥2 (33 ≥3) | Same | Four ≤150 | No ordinary lift |
| `560,567,599,607,609` | ≥1 | All places | Products ≥2 (33 ≥3) | Same | Four ≤150 | No ordinary lift |
| `560,567,606,607,613` | ≥1 | All places | Products ≥2 (33 ≥3) | Same | Four ≤150 | No ordinary lift |
| `560,579,598,599,614` | ≥1 | All places | Products ≥2 (33 ≥3) | Same | Four ≤150 | No ordinary lift |
| `560,579,598,602,612` | ≥1 | All places | Products ≥2 (33 ≥3) | Same | Four ≤150 | No ordinary lift |
| `560,579,598,611,614` | ≥1 | All places | Products ≥2 (33 ≥3) | Same | Four ≤150 | No ordinary lift |
| `560,598,599,603,609` | ≥1 | All places | Products ≥2 (34 ≥3) | Same | Four ≤150 | No ordinary lift |
| `560,598,602,607,613` | ≥1 | All places | Products ≥2 (34 ≥3) | Same | Four ≤150 | No ordinary lift |

### Symmetric quotient of `560,561,600,601,602`

Write the entries as `(a,b,c,d,e,f,g)` and put `u=a+b`, `v=ab`. Vieta on the two regular quadruples over `(a,b,c)` gives `d+e=2(u+c+2vc)` and `de=(u−c)²−4(1+v)`. The two regular quintuples over `(a,b,d,e)` give `f+g` and `fg`. Substituting these into the last quintuple gives one irreducible equation in `(u,v,c)` of multidegree `(10,9,10)`. The exact slices at `v=3,8`, `c=2,3` and `u=2` preserve bidegree and are absolutely irreducible with genera 3, 8 and 10 respectively for the three pencils. Their genera give lower bounds for the corresponding geometric generic fibres on the quotient. [Equation and exact factorizations](five_mark_surface_symmetric.json) · [Normalization genus certificates](five_mark_surface_symmetric_genus.json)

The physical reconstruction adjoins the three quadratic discriminants. Substituting `u=(w²−1−vc²)/c` splits the quotient equation into two conjugate factors, proving that `1+uc+vc²` is a square in its function field. The `d,e` extension therefore adjoins `ρ=sqrt(1+v)`, a rational base change of the `v` pencil. Over that base, the `a,b` and `f,g` extensions adjoin square roots of `u²−4v` and `1+de`, up to squares. The first discriminant has at least eight simple geometric zeros on the generic quotient fibre where the second is nonzero. The second has at least twelve where the first is nonzero. These follow from the squarefree `c`-factors after substituting `v=u²/4` and `u=z+c, v=(z²−3)/4`, respectively. The disjoint simple zeros prove independence. Thus the ordinary physical surface is geometrically integral, and its normalized generic fibre over `ρ` has degree four over the genus-at-least-three quotient fibre. Each of the twenty certified branch values has inertia two, giving geometric genus at least `1+4(3−1)+20=29` by Riemann–Hurwitz. The shared-parent discriminant excludes ordinary lifts on `abde=1`. [Cover calculation and branch factors](five_mark_surface_symmetric_cover.json)

The symmetric search specialized 103 values with `H(v)≤150` and rational square `1+v`, then specialized `u` through `H(u)≤250` up to common sign. Exact univariate factorization found 32 rational quotient points. Of these, 31 lifted through the three discriminants to rational tuples satisfying all 21 square checks and having zero entries. [Search and lifts](five_mark_surface_symmetric.json)

### Ten nominal `D=1` rows

The six distinct transferred signed-DKMS models cover the ten rows. Each retained plane factor has certified genus lower bound in the range 19–39 and a search through `H(r)≤10⁶` with zero ordinary lifts. This is a bound on the signed projection parameter `r`. The transfer is through the exact equivalences in §11. [Per-row bounds and archived searches](five_mark_positive.json)

## 13. The split \(S_3\) surface through AS039

The signed octad reconstruction selects \(t=-157/322\) at \((r,\eta)=(703/7888,-35/23)\). In the order \((a,b,c,d_+,d_-,e,f_+,f_-)\), it has 24 square edges. Omitting \(f_-\) gives AS039 with \(A=1+d_-f_+=(356401/63733)^2\) and \(B=1+cf_+=52198263049/688695049\). The other sign exchanges the two fourths and fifths and gives 19 square edges after the same labelled omission. The audit records all 28 radicands and the roots on both sheets. [Paper 143, §2 and Theorem 6](../nearfam/sources/p143.md) · [Catalogue](../nearfam/sources/canonical_bank92.csv) · [Signed audit](as039_audit.json)

Put \(U=\eta^2+3,\ V=(\eta^2-1)(\eta^2-9),\ W=4Vr^2+U^2\). The split chart is

\[
E:\quad T^2=P(r,\eta)=(4\eta W)^2-(r^2-1)U^2(16V^2r^2-U^4),\qquad t=T/(4\eta W).
\]

Substitution into the signed formulas verifies the 15 sextuple roots on this chart. The four edges from \(f_+\) to its regular parent \(\{a,b,d_+,e\}\) then give 19 squares. The 20-edge locus with its square root retained is the double-cover surface \(u^2=A\) of \(E\). Its rational point over AS039 has \(u=\pm356401/63733\). A coordinate fibre of this cover gives a curve with 20 roots. A level \(A=q^2\) also gives an intrinsic 20-edge curve on the split chart if it meets the ordinary locus. Lean checks the extra sextuple edge identity and the final two-edge decoder given the rooted sextuple and regular fifth. The genus and sieve calculations below are computational and unformalized. [Model and symbolic replay](as039_s3.py) · [Generic functions](as039_generic.json) · [Lean checks](AS039S3.lean)

### Coordinate fibres and a line through AS039

Write each residual function as \((a_0+a_1T)/d\). At each irreducible factor of \(P\), the numerator norms or the denominators, the calculation compares the orders on both sheets. At an unramified factor with a unique cancelling sheet the record identifies it by \(T=-a_0/a_1\) after removing common powers. Infinity uses \(1/x\) and the corresponding scaled ordinate, with \(x=r\) or \(\eta\) as appropriate. In particular on \(\eta=-35/23\), each gate has exactly one projected degree-16 irreducible factor supporting its odd orders. All 16 orders are simple zeros on the selected sheet. The two supports are disjoint, with even pole orders. Each simple zero of \(B\) has two unramified preimages on \(u^2=A\), so the last square root ramifies at exactly 32 geometric points there. [Sheet-specific valuations](as039_eta.json) · [Fixed \(r\)](as039_r.json) · [Line](as039_line.json)

| Slice | Split base genus | Odd places of \(A\), \(B\) | Genus with \(u^2=A\) | Branch places of the last root above it | Both roots genus |
|---|---:|---|---:|---:|---:|
| \(\eta=-35/23\) | 1 | 16, 16, disjoint | 9 | 32 | 33 |
| \(r=703/7888\) | 5 | 40, 40, disjoint | 29 | 80 | 97 |
| \(\eta=-35/23+r-703/7888\) | 7 | 56, 52, disjoint | 41 | 104 | 133 |

### Which fibres retain the 20th edge

Every ordinary rational constant-\(\eta\) fibre has the same branch pattern and genera as the first row. The generic valuation calculation gives two distinct odd-support polynomials of bidegree \((16,40)\), with orders \((0,1)\) on the two sheets for their own gate and \((0,0)\) for the other. The 20 nonconstant discriminant, leading-coefficient and pair-resultant tests of the six possible finite support factors give only \(0,\pm1,\pm3\) as rational critical \(\eta\). Those values are chart boundaries, as is \(\eta=\infty\). Away from them the finite places and their sheet orders persist. Thus \(A\) requires a genuinely ramified root on every ordinary rational constant-\(\eta\) fibre. [Generic orders](as039_fibres_eta.json) · [Full support specialization tests](as039_fibres_support.json)

The constant-\(r\) test also leaves no ordinary rational fibre where \(A\) is identically square. The projected odd norm factor specializes squarefree in \(\eta^2\) outside \(0,\pm1/4,\pm1/2,\pm1\), and the split-base squarefree degree is 12 there. The exact replays at \(r=\pm1/4,\pm1/2\) give 36 and 32 odd places of \(A\), respectively. At \(r=\pm1\) the entry \(b\) vanishes, and at \(r=0\) the chart has a pole. The published split section \(r=r_{\rm sec}(\eta)\) gives a separate control. Its value at \(\eta=-35/23\) differs from \(703/7888\). Both signed sheets have 96 odd places for each gate, with disjoint supports. The single-gate covers have genus 47 and the joint covers genus 189. [Constant-\(r\) exceptions](as039_fibres_r.json) · [Published section replay](as039_section.json)

### The constant-\(A\) curve through AS039

Set \(A_0=(356401/63733)^2\). Substituting \(T=(A_0d-a_0)/a_1\) into \(P=T^2\) and factoring gives a unique factor through AS039, of bidegree \((16,40)\). The coefficient \(a_1\) is nonzero at AS039, so this is a birational model of the level through the point. The point is smooth on the irreducible factor over \(\mathbb Q\), which certifies geometric integrality. The exact discriminant and local delta-invariant calculation gives geometric genus 73. The last radicand becomes a rational function on this plane curve. At least 144 of its branch places are simple and distinct. The exact numerator-times-denominator resultant has a simple degree-144 factor, and its reduction modulo 65521 is coprime to the leading and discriminant loci of the plane model. This gives geometric genus at least \(2\cdot73-1+144/2=217\) for the last cover. The sheet orders at the remaining projected places and at infinity remain open. [Exact level and last function](as039_fibres_level.json) · [Normalization](as039_level_exact.json) · [Exact projected divisor](as039_level_branch.json) · [Simple branch certificate](as039_level_geometry.json)

### Bounded search

The three coordinate or line covers have degree eight over the displayed projection coordinate. The constant-\(A\) cover has degree 32 over \(\eta\), the smaller of its two displayed coordinate projections. The sieve checks both sheets of the quadratic model and both square conditions on the same sheet at each prime for the first three covers. For the constant level it checks the plane equation and the last square condition. It includes projective reductions and keeps zero denominators as admissible residue cases. Surviving fractions are decoded with exact rational arithmetic and all 21 products plus one are checked. The height bound is \(10^6\) in each displayed parameter. [Two-sheeted sieve](as039_sieve.py) · [Constant-level sieve](as039_level.py)

| Slice | Sieve coordinate | Projective survivors | Exact tuples passing both gates |
|---|---|---:|---|
| Fixed \(\eta\) | \(r\) | 3 | Four, each with a zero and a collision |
| Fixed \(r\) | \(\eta\) | 4 | 0 |
| Line | \(r\) | 4 | 0 |
| \(A=A_0\) | \(\eta\) | 9 | 0 |

The explicit pole replays check the rational projections where either fifth's parent product becomes one on the first three slices, as well as \(r=\pm1,\pm1/2\) on the varying-\(r\) slices. They give no further return. [Fixed \(\eta\) sieve](as039_eta_sieve.json) · [Fixed \(r\) sieve](as039_r_sieve.json) · [Line sieve](as039_line_sieve.json) · [Constant-level sieve](as039_level_sieve.json) · [Fixed \(\eta\) poles](as039_eta_poles.json) · [Fixed \(r\) poles](as039_r_poles.json) · [Line poles](as039_line_poles.json)


## 14. Height pricing of the 54 near-septuple types

The degree calculation covers all 54 atlas types and their 100 controls. The main model flags types **3, 8, 11, 2 and 5** with septuple exponents \(2,0,0,0,0\). An equally explicit choice that builds two anchor square conditions into each loose endpoint gives exponents \(-8,-2,-2,-8,-8\) on the same types. Its maximum over the inventory is \(-2\). These flags are sensitive to the chart. The rankings are heuristic prices for a height shell. They give no all-height exclusion or infinitude statement. [Strategy and price model](../panel/computational.md#top-2-price-every-family-by-residual-septuple-mass-and-look-for-an-uncapped-locus) · [Atlas](../nearfam/atlas.tsv) · [Ranked TSV](atlas_pricing.tsv)

### Computing the prices

For each marked system, take a regular triple when available, using \(a,s\), \(b=(s^2-1)/a\), \(c=a+b+2s\). Otherwise use the three-parameter Lasić chart on a triple of passing edges. Apply a maximal chain of marked regular fourth and fifth extensions whose parent edges are already rooted. Both signs are available when needed to avoid zero entries or collisions. Keep the remaining labels as independent physical coordinates on this rational ambient chart. The procedure realizes zero to three extension steps per type. The sensitivity chart replaces each still-free endpoint \(f\) or \(g\) by the conic parametrization through the two available core anchors \(a,b\), using \(w=2(at-b)/(b-at^2)\) and the entry \(w(w+2)/a\). This imposes the two anchor squares and leaves the same number of parameters. The chart and exact degree calculations require seconds. [Implementation](atlas_pricing.py) · [Per-chart data](atlas_pricing.json)

The exact rational Jacobian rank at each representative agrees with the atlas rank. The dimension used is \(D=7-\operatorname{rank}J\). It is exact at 50 controls where the equations are independent. For types 6, 23, 24 and 35 the rank falls one short of the equation count, so \(D\) is a tangent-space upper bound there. The chart still carries independent unsolved mark equations in every row. Thus its rational parametrization is of an ambient chart with some marks and square roots built in. A dominating rational parametrization of the full marked component remains unestablished. [Atlas generator and identity basis](../nearfam/atlas.py) · [Control data](../nearfam/census.json)

For each gate \(q=N/D_q\), remove the even factors of \(ND_q\) and count its multidegree, including the odd pole at each parameter infinity. This is the degree in homogeneous parameter heights. The affine degrees are also in the TSV. The independent good-edge basis is obtained modulo the regularity square-class identities and all squares already built into the chart. The cheapest independent edge generators take priority. For a balanced box in the chart parameters, the conditional prices are

\[
\widehat\alpha_{\rm near}=2D-\delta_{\rm good}/2,\qquad
\widehat\alpha_7=2D-(\delta_{\rm good}+\delta_{fg})/2.
\]

The parameter height is the maximum reduced numerator or denominator of the chart inputs. Different maps have different height inflation into tuple coordinates. The JSON records the individual coordinate degrees. The TSV gives their maximum total multidegree \(h\), which would rescale a balanced-box price by \(1/h\) under generic height growth. An exponent below zero prices decay of the newly searched shell. The conditional prices make the marked dimension available at the same parameter height. In particular, specializing to the unsolved equations can change the degrees, split the square classes, or change the counting measure. The resulting order ranks those chart assumptions. [Exact degree and height data](atlas_pricing.json)

The TSV includes two controls. The flat physical-coordinate price uses \(\delta=4\) for each unresolved gate and flags 29 types, discarding the real growth of the dependent entries. The literal equality price starts with \(2d_{\rm chart}\), subtracts the degrees of the independent unsolved defining numerators as exact-zero costs, and then subtracts the gate prices. Its septuple exponents range from \(-264\) to \(-37\) in the main chart. It treats the unsolved equations as random integer equalities and penalizes their algebraic structure heavily. Neither control furnishes an exponent for the intrinsic marked locus. [Definitions and sensitivity columns](atlas_pricing.tsv)

### Ranked table

Sort by the main septuple price, then the main near price, then the calibrated last-gate mass on the controls. The calibration uses \(5/(2\sqrt{N})\) for positive failing radicands with square reduced denominator and numerator \(N\). The sum is 0.036, matching the strategist’s estimate before square-part corrections. The near price has Spearman correlation \(0.016\) with the observed type sizes, \(0.014\) with the conic chart. With only the 92 bank controls the corresponding values are \(0.010\) and \(0.012\). The catalogue sizes give essentially no validation of either ranking. [Calibrated mass](atlas_pricing.tsv) · [Strategist’s calibration](../panel/computational.md#22-the-worlds-near-septuples-priced)

| Rank | Type | Controls | \(D\) | \(\delta_{\rm good}\) | \(\delta_{fg}\) | \(\widehat\alpha_{\rm near}\) | \(\widehat\alpha_7\) | Conic \((\widehat\alpha_{\rm near},\widehat\alpha_7)\) | Flag |
|---:|---:|---:|---:|---:|---:|---:|---:|:---:|---|

| 1 | 3 | 1 | 2 | 0 | 4 | 4 | 2 | 4, -8 | Nonnegative |
| 2 | 8 | 1 | 2 | 0 | 8 | 4 | 0 | 4, -2 | Nonnegative |
| 3 | 11 | 1 | 2 | 0 | 8 | 4 | 0 | 4, -2 | Nonnegative |
| 4 | 2 | 1 | 2 | 4 | 4 | 2 | 0 | 4, -8 | Nonnegative |
| 5 | 5 | 1 | 2 | 4 | 4 | 2 | 0 | 4, -8 | Nonnegative |
| 6 | 47 | 9 | 3 | 0 | 14 | 6 | -1 | 6, -5 | Anchored geometry |
| 7 | 40 | 4 | 3 | 0 | 14 | 6 | -1 | 6, -5 | — |
| 8 | 41 | 2 | 3 | 0 | 14 | 6 | -1 | 6, -5 | — |
| 9 | 27 | 1 | 2 | 0 | 12 | 4 | -2 | 4, -2 | — |
| 10 | 7 | 1 | 2 | 4 | 8 | 2 | -2 | 4, -2 | — |
| 11 | 37 | 1 | 2 | 0 | 14 | 4 | -3 | 4, -7 | — |
| 12 | 34 | 2 | 2 | 0 | 14 | 4 | -3 | 4, -7 | — |
| 13 | 33 | 1 | 2 | 0 | 14 | 4 | -3 | 4, -7 | — |
| 14 | 29 | 4 | 2 | 0 | 14 | 4 | -3 | 4, -7 | — |
| 15 | 38 | 1 | 2 | 0 | 14 | 4 | -3 | 4, -7 | — |
| 16 | 18 | 1 | 2 | 0 | 14 | 4 | -3 | 4, -7 | — |
| 17 | 28 | 1 | 2 | 0 | 14 | 4 | -3 | 4, -7 | — |
| 18 | 32 | 1 | 2 | 0 | 14 | 4 | -3 | 4, -7 | — |
| 19 | 36 | 1 | 2 | 0 | 14 | 4 | -3 | 4, -7 | — |
| 20 | 21 | 1 | 2 | 0 | 14 | 4 | -3 | 4, -7 | — |
| 21 | 4 | 1 | 3 | 14 | 4 | -1 | -3 | 4, -8 | — |
| 22 | 1 | 3 | 3 | 14 | 4 | -1 | -3 | -1, -13 | — |
| 23 | 9 | 1 | 3 | 12 | 8 | 0 | -4 | 2, -4 | — |
| 24 | 30 | 1 | 1 | 0 | 14 | 2 | -5 | 2, -9 | — |
| 25 | 31 | 1 | 1 | 0 | 14 | 2 | -5 | 2, -9 | — |
| 26 | 35 | 1 | 1 | 0 | 14 | 2 | -5 | 2, -9 | — |
| 27 | 10 | 1 | 3 | 14 | 8 | -1 | -5 | 3, -3 | — |
| 28 | 16 | 3 | 2 | 0 | 24 | 4 | -8 | 4, -8 | — |
| 29 | 15 | 2 | 2 | 0 | 24 | 4 | -8 | 4, -8 | — |
| 30 | 22 | 2 | 3 | 14 | 14 | -1 | -8 | 6, -5 | — |
| 31 | 42 | 1 | 3 | 14 | 14 | -1 | -8 | 6, -5 | — |
| 32 | 17 | 1 | 2 | 14 | 14 | -3 | -10 | -7, -18 | — |
| 33 | 45 | 1 | 3 | 18 | 14 | -3 | -10 | -8, -19 | — |
| 34 | 39 | 1 | 3 | 18 | 14 | -3 | -10 | -10, -21 | — |
| 35 | 23 | 1 | 2 | 14 | 14 | -3 | -10 | -3, -14 | Elliptic quotient, rank 0 |
| 36 | 19 | 1 | 2 | 14 | 14 | -3 | -10 | 4, -7 | — |
| 37 | 20 | 1 | 2 | 14 | 14 | -3 | -10 | -4, -15 | — |
| 38 | 52 | 6 | 4 | 32 | 4 | -8 | -10 | 0, -16 | Anchored geometry |
| 39 | 25 | 1 | 3 | 28 | 4 | -8 | -10 | 6, -10 | — |
| 40 | 13 | 2 | 3 | 28 | 4 | -8 | -10 | -2, -18 | — |
| 41 | 24 | 2 | 3 | 28 | 4 | -8 | -10 | -5, -21 | — |
| 42 | 12 | 1 | 4 | 30 | 8 | -7 | -11 | -9, -15 | — |
| 43 | 44 | 1 | 3 | 28 | 14 | -8 | -15 | -1, -12 | — |
| 44 | 46 | 1 | 3 | 28 | 14 | -8 | -15 | 6, -5 | — |
| 45 | 6 | 1 | 3 | 36 | 8 | -12 | -16 | -10, -16 | — |
| 46 | 43 | 1 | 3 | 32 | 14 | -10 | -17 | -3, -14 | — |
| 47 | 49 | 4 | 4 | 46 | 14 | -15 | -22 | -13, -24 | — |
| 48 | 50 | 1 | 4 | 46 | 14 | -15 | -22 | -13, -24 | — |
| 49 | 48 | 2 | 4 | 46 | 14 | -15 | -22 | -8, -19 | — |
| 50 | 26 | 12 | 4 | 56 | 4 | -20 | -22 | -11, -27 | Anchored geometry |
| 51 | 53 | 3 | 5 | 68 | 4 | -24 | -26 | -10, -26 | — |
| 52 | 54 | 1 | 5 | 68 | 4 | -24 | -26 | -8, -24 | — |
| 53 | 51 | 1 | 5 | 82 | 4 | -31 | -33 | -25, -41 | — |
| 54 | 14 | 1 | 4 | 84 | 4 | -34 | -36 | -30, -46 | — |

### Comparison with the anchored geometry

The full atlas systems for 26, 47 and 52 have dimensions **4, 3 and 4** at their controls. Fixing a pair gives the two-dimensional 26 and 52 slices and a curve in type 47. Fixing a third anchor on 26 and 52 also gives curves. The prices below concern the full atlas marks. The geometry concerns the stated fixed-anchor slices. [Control relabelling and marks](../refl/atlas_busy.py) · [Exact anchored covers](../refl/atlas_busy_covers.jsonl) · [Type 47 plane models](../refl/atlas47_plane.jsonl)

| Type | Controls | Main near / septuple | Conic near / septuple | Geometry on the tested slices |
|---:|---:|---|---|---|
| 26 | 12 | \(-20,-22\) | \(-11,-27\) | All 12 rooted triple slices have genus 49 before the last gate and 161 after it. The separate Konavle component has genus 17 after closure. |
| 47 | 9 | \(6,-1\) | \(6,-5\) | All nine fixed-pair controls give \((20,20)\) projected curves. The best genus lower bounds on their finite-field images are 83–85. |
| 52 | 6 | \(-8,-10\) | \(0,-16\) | All six rooted triple slices have genus 33 before the last gate and 113 after it. |

No confirmed closing cover of genus at most one or of K3 type is available in this inventory. In particular, a small closing bidegree on a partial rational chart does not establish such a cover. Type 23 does have a genus-one **necessary quotient** of the fixed-ratio closing test. Its rank is zero and the full pencil has genus 17. The analysed moving full completion surface on that branch has Kodaira dimension two. Other known restrictions include the genus-33 AS039 fibre of type 19, the genus-15 olive branch of type 29 and the genus-23 Paper 72 completion of type 35. These results concern their specified branches. The five nonnegative flags and the other unclassified components remain heuristic or geometrically open. [Near-family geometry](../nearfam/REPORT.md#explicit-branches-and-rational-point-status) · [AS025 quotients and surfaces](../nearfam/REPORT.md#rank-zero-exclusion-for-the-fixed-ratio-as025-branches) · [AS039](#13-the-split-s_3-surface-through-as039)


## Lean statements

The statements below specify the algebraic handoff for Lean 4 and Mathlib. Existing Lean results are named where they apply. The additional identities and finite verification goals below are pending formalization. For the conclusion over `ℚ`, use `S = Finset.univ.image X` for `X : Fin 7 → ℚ`. Given `Function.Injective X`, `∀ i, X i ≠ 0`, and `∀ i < j, W i j ^ 2 = 1 + X i * X j`, conclude `DiophantineTuple.IsRationalDiophantineTuple S ∧ S.card = 7`. The algebraic witness identities below work over any field of characteristic zero.

### Regularity and Piezas witnesses

Put `q(a,b) = 1+a*b`. Write `σ_j(V)` for the elementary symmetric sum of degree `j` on the finite ordered list `V`. Define

```text
R4(a,b,c,d) = (a+b-c-d)^2 - 4 q(a,b) q(c,d)
R5(V)      = (σ_1(V) - σ_5(V))^2 - 4(1 + σ_2(V) + σ_4(V)),  |V| = 5
M          = abcd
L          = (M-1)^2
N          = σ_1(a,b,c,d)(M+1) + 2 σ_3(a,b,c,d)
```

`R4` also equals `σ_1^2 - 4(1 + σ_2 + σ_4)` on its four entries. Both polynomials are therefore invariant under all permutations. Each row below asserts that the displayed witness, squared, equals the indicated radicand product under the given equation. The witness formulas have no variable denominators.

| Equation | Edge subset | Witness |
|---|---|---|
| `R4(a,b,c,d)=0` | `ab,cd` | `(a+b-c-d)/2` |
| `R4(a,b,c,d)=0` | `ab,ac,bc` | `(d-a-b-c-2abc)/2` |
| `R5(a,b,c,d,e)=0` | `ab,ac,bc,de` | `(abcde+2abc+a+b+c-d-e)/2` |
| `R5(a,b,c,d,e)=0` | `ab,ac,ad,bc,bd,cd` | `(L e-N)/2` |

For the last row the unconditional identity is `(L e-N)^2 - 4 ∏ q(i,j) = L R5(a,b,c,d,e)`, with the product over the six board edges. The third row identifies `R5=0` with `DyadicDisproof.Reg` in the corresponding split, via its polynomial equation in `Link`. [Existing link equation](../lean/Disproof/Dyadic.lean:277)

**Piezas board with two labelled fifths.** Set `p=ab`, `q'=cd`, `v=a+b`, `s=c+d`, and `M=p q'`. Assume `M ≠ 1`, `e ≠ f`, both regular fifth equations `R5(abcde)=R5(abcdf)=0`, and `L=4(1+p)(1+q')`. Then

```text
e+f = 2N/L
1+ef = (v-s)^2/L
v-e-f = 2(1+2p+M)(v-s)/L
s-e-f = 2(1+2q'+M)(s-v)/L
```

In particular `R4(abef)=R4(cdef)=0`. The singleton witnesses for edges `ab,cd,ef` are, in that order, `(1+2p+M)/(M-1)`, `(1+2q'+M)/(M-1)`, and `(v-s)/(M-1)`. For Vieta, `R5(abcdT)` is `L T²-2N T+R4(abcd)`. Subtract the evaluations at `e,f` before dividing by `e-f`. No board square roots are needed for these assertions.

### Finite square certificates for the zero-cost configurations

For labelled physical coordinates `X`, set `q_ij=q(X i,X j)`. Give the 21 pairs `i<j` their lexicographic indices starting at 0. A certificate row consists of a mask `B` on these edge indices and a witness `W_B` with `W_B²=∏_{ij∈B}q_ij`. Assume every radicand used in the elimination is nonzero. For two certificate rows the XOR row has witness

```text
B xor C  ↦  W_B W_C / ∏_{ij∈B∩C} q_ij.
```

To make the output formulas deterministic, insert input rows in the orders below. Repeatedly reduce a row by the stored row at its highest set bit using this formula. If there is no row at that bit, store the row there. Drop rows that reduce to mask zero. For the requested singleton mask `h`, start with `R=1` and `B=h`. While `B≠0`, take the stored row `(C,W_C)` at its top bit and update `R ← R W_C/∏_{ij∈B∩C}q_ij`, `B ← B xor C`. If the reduction reaches 0, output `W_h=1/R`. Every step is defined because each stored witness squares to a nonzero product. The invariant is `R² * ∏_{ij∈h}q_ij = ∏_{ij∈B}q_ij`. Thus this recurrence gives actual rational-function roots. The rank checks concern only the masks, so the finite goals can be certified independently of field computation. [Reflected certificate implementation](piezas_reflection_curves.py)

**Reflected Piezas I and II.** The variables are `t,r₁,r₂,r₃`. Assume `t≠0`, `1-t²≠0`, and each `r_i≠0`. Define the seven coordinates by

```text
X 0 = τ = 2t/(1-t²),                    K = (1+t²)/(1-t²)
X (2i-1) = (r_i²-1)/τ,                 X (2i) = (τ-X (2i-1))/r_i²,  i=1,2,3.
```

Assume the coordinates are distinct and nonzero, all 21 `q_ij` are nonzero, and `X 2 * X 4 * X 5 * X 6 ≠ 1`. Impose the three equations `R5(12456)=0`, `R5(23456)=0`, and `L=4 q_ab q_cd` on board `2456`, with `(ab,cd)=(24,56)` for I and `(25,46)` for II. The two fifths are `1,3`. Use these input rows, with orbit list `[(1,2),(3,4),(5,6)]` and lexicographic iteration within each step.

1. For each orbit `(a,b)`, insert `{0a,0b} ↦ K`. Then insert `{0a} ↦ r_i` and `{0b} ↦ K/r_i` for each orbit in that order. This uses `K²=1+τ²` and `1+τ X a=r_i²`.
2. For two orbits `(a,b),(c,d)`, insert `{ac,bd,0a,0c} ↦ K q_ac` and `{ad,bc,0a,0c} ↦ 1+τ(X a+X c)-X a*X c`. These are product identities after clearing `r_i² r_j²`.
3. In matching order insert the three paired rows and the one triple row from each induced `R4`, using the ordered block `(a,b,1,3)` for matched pair `(a,b)`. For an ordered four-block `(a,b,c,d)`, the paired rows use `ab|cd`, `ac|bd`, `ad|bc`; the triple row uses `(a,b,c)`.
4. For `R5(12456)`, then `R5(23456)`, insert its ten triple-pair rows in order of the chosen pair, and its five board rows in order of the omitted vertex of the five-set.

The finite claim is that all 21 singleton masks reduce to zero with those 53 input rows, for either matching. For every singleton the resulting `W_h²=q_h` holds as an identity on the guarded chart. The six spoke witnesses can also be taken directly from step 1. This claim is component-independent and does not need irreducibility or a point count.

**Strict `C_inc=0` rows in §7.** Write `P(s;ef;ab|cd)` for the Piezas board with spare `s`, fifths `e,f`, matching `ab|cd`, and the hypotheses of the Piezas lemma above. Write `D(s;uvw)` for the three equations `R5(B∪uv)=R5(B∪uw)=R5(B∪vw)=0` where `B=Fin 7 \ {s,u,v,w}`. The claims concern these polynomial equations in physical coordinates. In this notation the 25 rows can be specified without orbit-index lookup.

| Common marks | Extra mark, one row per listed alternative |
|---|---|
| `P(0;12;34\|56)`, `P(1;03;24\|56)` | `R4(0125)`, `R4(0145)`, `R5(01235)`, `R5(01245)` |
| `P(0;12;34\|56)`, `P(1;03;25\|46)` | `R4(0125)`, `R4(0126)`, `R4(0146)`, `R5(01234)`, `R5(01245)`, `R5(01256)` |
| `P(0;12;34\|56)`, `D(1;034)` | `R4(0125)`, `R4(0156)`, `R5(01345)` |
| `P(0;12;34\|56)`, `D(1;035)` | `R4(0123)`, `R4(0134)`, `R4(0135)`, `R4(0136)`, `R4(0146)`, `R5(01234)`, `R5(01235)`, `R5(01236)`, `R5(01345)` |
| `P(0;12;34\|56)` | `R4(0345)` and `R5(01236)` together |
| `D(0;123)`, `D(1;045)` | `R4(0123)`, `R4(0126)` |

Assume injective nonzero coordinates and `q_ij≠0` for every edge. Use all three pairings and all four triple rows of each `R4`, all fifteen rows of each `R5`, and the three singleton witnesses and two induced `R4`s of each `P`. The finite assertion is rank 21 for each row, with no seeded edge roots. To fix output order, add Piezas singletons by the common-mark order first, then distinct `R4` blocks and `R5` blocks lexicographically in their respective sizes. Within `R4`, use ordered splits as above and triple rows indexed by the omitted vertex. Within `R5` use the order of step 4. A useful separate corollary for seeded rows is to insert the supplied square roots as singleton masks. If a designated zero edge is present, assign it witness 0 and drop every input mask containing that edge before reduction. [Census rows](superpositions.json) · [Mask generation](superpositions.py)

### Common-fifth Piezas surface and fixed-product decoding

**Regular fifth bridge.** Given `M≠1` and six roots `t_ij²=q_ij` on a four-board over `ℚ`, `R5(abcdx)=0` is equivalent to `Septuple.IsRegularFifth a b c d x`. Indeed `(Lx-N)^2=(2 ∏ t_ij)^2`. If `Lx-N=-2 ∏ t_ij`, negate the first root in lexicographic order. The chosen orientation then gives `x=(N+2 ∏ t_ij)/L`. For any board vertex `i`, if `j,k,l` are the other three, the extension witness for `q(i,x)` is `(X i * t_jk*t_jl*t_kl + t_ij*t_ik*t_il)/(M-1)`. This witness is already formalized for the signed Dujella formula. [Regular fifth definition and roots](../lean/Septuple/RegularFifth.lean:29)

**Chart I extension.** Take `a,b,c,d,e,f : ℚ` distinct and nonzero, and a rooted board `a,b,c,d`. Assume `abcd≠1`, the Piezas equation for matching `ad|bc`, and `R5(abcde)=R5(abcdf)=0`. The bridge gives witnesses for the eight edges from board to fifths, and the Piezas identity gives `(a+d-b-c)/(abcd-1)` for edge `ef`. If `abce≠1`, `bdef≠1`, `R5(abcex)=R5(bdefx)=0`, `x≠0`, and `x` differs from each of `a,b,c,d,e,f`, conclude `IsRationalDiophantineTuple {a,b,c,d,e,f,x}` and cardinality seven. The bridge applies to the rooted `abce` and `bdef` subsets covering all six entries. One can take `ax,bx,cx,ex` from `abce` and `dx,fx` from `bdef`. The algebraic bridge and Piezas identities suffice even if a radicand vanishes. The existing theorem takes the rooted sextuple and the two signed fifths as hypotheses. [Common regular fifth theorem](../lean/Septuple/RegularFifth.lean:179)

**Fixed-product projection and inverse.** Set `P=341/100`, `Q=320/121`, `M=P Q`. For `u,z≠0`, define the scaled board `V=(1,u/z,Q/u,P/z)`. For a four-vector `V'` let `B_(V',z)(T)` be

```text
z [σ_1(V')+(1-z² σ_4(V'))T]^2
  - 4 [1+z σ_2(V')+z² σ_4(V')+(z σ_1(V')+z² σ_3(V'))T].
```

If `a²=z`, it equals `R5` on the five entries of `a*(V',T)`. The leading coefficient for the main board `V` is `z(1-M)^2≠0`. Divide by it to obtain the monic polynomial `g(E)=E²+βE+γ`. Put `F=-β-E`; if `g(E)=0` then `g(F)=0`. In the closure calculations put

```text
A W²+B W+C = B_((V_a,V_b,V_c,E),z)(W)
X W²+Y W+Z = B_((V_b,V_d,E,F),z)(W)
L_c = A Y-B X,    N_c = A Z-C X,    H_c = B Z-C Y
R = N_c²-L_c H_c.
```

Divide `R` by `g` as a polynomial in `E` and write the remainder `R0+R1 E` (the identity to prove is `R=T(E)g(E)+R0+R1 E` for its quotient). Assume `R1≠0` and `R0²-β R0 R1+γ R1²=0`. Then `E=-R0/R1` solves `g(E)=0` and makes `R=0`. At this `E`, assume `L_c≠0` and set `W=-N_c/L_c`. The two quadratics evaluated there equal `A R/L_c²` and `X R/L_c²` respectively, hence both vanish. Conversely a common root `W` and `g(E)=0` give `R=0` and the displayed norm equation when `L_c≠0`. A retained factor of the cleared norm may be used as the hypothesis after a polynomial divisibility certificate and a nonzero test for the denominator of the reduced norm. The inverse applies to the norm equation directly. The PARI-dependent factor and genus claims are **computational, unformalized**. [Closure coefficients](superpositions_closure.py)

**Two-root form of the Chart I decoder.** Continue with the decoded `V^*=(1,u/z,Q/u,P/z,E,F,W)` and set `q_ij=1+z V^*_i V^*_j`. Assume all 21 `q_ij≠0` and the seven entries of `V^*` are distinct and nonzero. Given `r²=1+u`, `s²=1+M/u`, it suffices to recover the scale and all 21 roots. Use one extra mask bit for the radicand `z`. For each physical regularity row, write its witness as `a U`, where `a²=z`. The scaled row includes bit `z` and has witness `z U`. The four `U` formulas, in the order of the table above and with entries denoted by their scaled names, are

```text
(v_a+v_b-v_c-v_d)/2
(v_d-v_a-v_b-v_c-2z v_a v_b v_c)/2
(z² v_a v_b v_c v_d v_e+2z v_a v_b v_c+v_a+v_b+v_c-v_d-v_e)/2
((M'-1)² v_e-σ_1(v_a,v_b,v_c,v_d)(M'+1)-2z σ_3(v_a,v_b,v_c,v_d))/2,
  where M'=z² v_a v_b v_c v_d.
```

The identities hold directly on the scaled equations after clearing denominators. They can also be obtained by expanding the homogeneous expressions in a formal scale and substituting each even power `a^(2j)` by `z^j`. The scaled induced `R4`s are on `adef` and `bcef`. Insert singleton witnesses `21/10`, `21/11` on `ad,bc`. Insert the row `{ef,z}` with witness `z(V_a+V_d-V_b-V_c)/(M-1)`. The remaining rows come from the four regular quintuple blocks `abcde,abcdf,abcex,bdefx` and the two induced `R4`s, in the lexicographic order of blocks of each size. Insert the two seed witnesses `r,s` for `ab,cd` last. The mask assertion is rank 22 after adding these two seeds.

For a direct scale witness, let `U_1,U_2,U_3` be the scaled triple-pair `U` for the splits `bdf|ac`, `abc|ex`, and `bdf|ex`, respectively on `abcdf,abcex,bdefx`. Then

```text
a = (z U_1)(z U_2)(z U_3)(21/11) / (z q_ac q_bd q_bf q_df q_bc q_ex r)
```

satisfies `a²=z` by the same combine rule. The recovered physical entries `a V^*` are nonzero and distinct since `z≠0`. Their radicands are the `q_ij` rooted by the mask certificate. This gives the tuple directly even when a closure board product equals 1. With `x=0` the construction gives the six-element tuple and six additional unit bonds. [Chart I signed square-class rows](superpositions_kummer.py)

**Exact Chart I boundary theorem.** Fix the following `ℚ` entries and append `x=0`.

```text
(a,b,c,d,e,f) = (363/680,136/165,600/187,1054/165,-319/2040,8325/1496)
ab = 11/25,    a² = 131769/462400,    ad = 341/100,    bc = 320/121.
```

The six are nonzero and distinct. The point satisfies the Piezas matching equation `ad|bc` and the four `R5` equations of Chart I. The roots for the fifteen sextuple edges, grouped by first label in lexicographic order, are

```text
ab ac ad ae af   6/5    28/17  21/10  651/680  271/136
bc bd be bf      21/11  413/165 14/15  26/11
cd ce cf         51/11  12/17  812/187
de df            1/30   133/22
ef               49/136.
```

The six roots for bonds with `x` are all 1. The board products for `abcd,abce,bdef` are `496/55,-319/1445,-33263/7260`. For the signed regular-fifth formula take the listed positive board roots and negate the first lexicographic root for `e` on `abcd` and `0` on `abce`. Keep the positive roots for `f` on `abcd` and `0` on `bdef`. For the inverse projection at the listed `u,z`, `R1≡19` and `L_c(E)≡23` modulo 101, with `E=e/a`, `-β-E=f/a`, and `N_c(E)=0`. These equalities and the distinct nonzero conditions can be checked with rational normalization.

For an exact transversality certificate, use seven rows in order `R5(abcde), R5(abcdf), (ad*bc-1)²-4(1+ad)(1+bc), R5(abcex), R5(bdefx), ad-341/100, x` and columns `a,b,c,d,e,f,x`. For a chosen coordinate of a quintuple `V` with other entries `V_0`, its derivative is `2(σ_1(V)-σ_5(V))(1-σ_4(V_0))-4(σ_1(V_0)+σ_3(V_0))`. Reduction of the rational matrix modulo 101 is defined for every entry and gives

```text
[[51, 5,28,74,44, 0, 0], [83,30, 1,59, 0,57, 0],
 [64, 9,92,39, 0, 0, 0], [91,42, 6, 0,71, 0,27],
 [ 0,31, 0,47,59,74,46], [ 7, 0, 0, 9, 0, 0, 0],
 [ 0, 0, 0, 0, 0, 0, 1]].
```

Its determinant in `ZMod 101` is 81, so the rational determinant is nonzero. The local analytic implication from this certificate uses the implicit-function theorem over `ℝ` and `ℚ_[p]`, and openness of the nonzero squares in each field. This local analytic step is pending formalization. [Boundary search and exact control](superpositions_chart_i_boundary.py)

### Dyadic obstruction statements

Use `v : ℚ_[2] → WithTop ℤ` for the normalized valuation, with `v(2)=1` and `v(0)=⊤`. For a rational version, use the integer `padicValRat 2 x` on `x≠0` and assign `⊤` at zero. For integral arguments write `x ≡ y mod 2^n` for `v(x-y)≥n`. Statements about the parity of a valuation below refer to its finite integer value. `Bond(x,y)` means `IsSquare (1+x*y)`, including the zero square.

**Valuation and unit primitives.** For `h≠0`, `IsSquare h` implies `v(h)∈2ℤ`. If also `v(h)=0`, then `h≡1 mod 8`. If `v(x)=v(y)=v(z)=m∈ℤ` then `v(ε₁x+ε₂y+ε₃z)=m` for each `ε_i∈{1,-1}`: scaling by `2^(-m)` gives three units summing to 1 modulo 2. If `x,y` are units and `Bond(x,y)`, then `xy≡-1 mod 4`, also when `1+xy=0`. For a unit `x` and `v(y)∈{1,2}`, `Bond(x,y)` is impossible by reduction modulo 4 or 8. Consequently three units cannot have all three mutual bonds. [Existing unit obstructions](../lean/Septuple/LocalUnits.lean) · [Existing two-unit bound](../lean/Disproof/Dyadic.lean:577)

**Valuation of a reflected pair.** Assume `τ≠0`, `IsSquare (1+τ²)`, `1+τx≠0`, `y=(τ-x)/(1+τx)`, and `Bond(τ,x)`, `Bond(τ,y)`, `Bond(x,y)`. Then `v(τ)≤-2` or `v(τ)≥2`. With `D_τ(x)=1+2τx-x²`, one has `(1+τx)(1+xy)=D_τ(x)`, so `IsSquare D_τ(x)`, and likewise for `y` by the symmetric relation `x+y=τ(1-xy)`.

- If `v(τ)≥2` and `v(x)=-j<0`, the unit `D_τ(x)/x²` is 3 modulo 8 for `j=1` and 7 modulo 8 for `j≥2`. This is incompatible with a square. It follows that `v(x),v(y)≥0`.
- If `v(τ)=-k`, `k≥2`, put `λ=1/τ`. If `v(x),v(y)≥0`, the formula `y=(1-λx)/(x+λ)` forces `v(x)=v(y)=0`. Then `xy-1=-λ(x²+1)/(x+λ)` has valuation at least 2. This gives `v(1+xy)=1`, impossible. Thus there is a negative member, say `x`. Write `v(x)=-j`. The nonzero spoke has valuation `-k-j`, so `j≡k mod 2`. If `j<k`, `v(D_τ(x)/x²)=1+j-k<0` is odd. If `j>k`, `D_τ(x)/x²≡7 mod 8`, since parity gives `j≥k+2`. Hence `j=k`. Now `(1+τx)/τ²=x/τ+λ²` is a unit square, giving `x/τ≡1 mod 8`. The denominator of `y=(1-λx)/(x+λ)` has valuation `-k`, hence `v(y)≥k+3`.

Thus a reflected seven-set with those three pair hypotheses is entirely integral or has four entries at `-k` and three at valuations `≥k+3`. The sharpened residue assertions above are a separate statement. The existing formalized shape only needs `≥k+1` for the three high entries and works with the polynomial reflection relation. [Existing reflection identity and shape](../lean/Disproof/Dyadic.lean:184) · [Existing seven-label shape](../lean/Disproof/Dyadic.lean:358)

**Regular block obstructions.** Fix an integer `k≥2`. Assume `v(a)=v(b)=v(c)=-k` and `v(d),v(e)≥k+3`. Then `R5(a,b,c,d,e)≠0`. In the triple/pair split `ade|bc`, the witness numerator `abcde+2ade+a+d+e-b-c` has valuation `-k`: its `a-b-c` part has that valuation, while the degree-five and degree-three parts have valuations `≥-k+6` and `≥k+7` respectively. Its square has valuation `-2k`. The other side `4 q_ad q_ae q_de q_bc` has valuation `2-2k`. Likewise the Piezas matching equation cannot hold on a four-board with exactly one entry at `-k` and the other three at `≥k+3` (the sides have valuations 0 and 2), or with all four at `-k` (the sides have valuations `-8k` and `2-4k`). If all four board entries are integral, the Piezas matching equation is impossible given the three bonds of the first three board entries. Those bonds imply that at least one of the three is even, so the left side is odd. [Existing integral obstruction](../lean/Disproof/Dyadic.lean:34) · [Existing mixed block obstructions](../lean/Disproof/Dyadic.lean:280)

**Seven-label consequences.** Take `V : Fin 7 → ℚ_[2]` (or `ℚ` via the cast), with `∀ i≠j, Bond(V i,V j)`. Assume a permutation `σ` such that, with `τ=V (σ 0)`, the reflected pairs `(V (σ 1),V (σ 2))`, `(V (σ 3),V (σ 4))`, `(V (σ 5),V (σ 6))` satisfy `x+y=τ(1-xy)`. Under those hypotheses a Piezas mark is impossible. Relabel its board as `0123` with matching `01|23`, fifths `4,5`, and assume the matching equation and `R5(01234)=R5(01235)=0`. In the nonintegral case, omitting a bottom vertex forces both fifths to be bottom, as a high fifth would leave a mixed `R5` with three bottom vertices. Omitting a high vertex forces both fifths to be high. The board has one or four bottom vertices respectively. This is already covered by the existing local theorem after identifying `R5=0` with `Reg`.

Under the same hypotheses and injectivity, the three `R5` equations on `01234,01235,01245` are impossible. So are the four `R5` equations on `01235,01236,01245,01246`. These respectively specify the realized DKMS star and the regular-quintuple four-cycle. Both existing local theorems use these `R5` equations in `Reg` form and avoid any assumption on elliptic curve labels or torsion. Applying these theorems with the three reflected spoke equations gives the rational exclusions of §6. For the two zero-cost charts one first derives the bonds by the 21-root certificate, and the cross-multiplied reflection equation follows by their coordinate definition. [Existing local Piezas, triangle and rectangle exclusions](../lean/Disproof/Dyadic.lean:444) · [Existing rational wrappers](../lean/Disproof/Dyadic.lean:550)

**Anchored exclusions of §2.** Over `ℚ_[2]` take nonzero `a,u,v,w` and define

```text
X_a(s) = (a² s²-1)/(a(1+s²))
F_a(s) = (1+a²)(1+s²)
R(s)   = s/(1+s²).
```

All denominators `1+s²` are nonzero over `ℚ_[2]`. For `s≠0` the exact unit calculation is `v(1+s²)=1` if `v(s)=0`. Otherwise divide by `s²` if `v(s)<0`, and keep `1+s²` as is if `v(s)>0`. The result is a unit, congruent to 5 modulo 8 if `|v(s)|=1` and 1 modulo 8 if `|v(s)|≥2`. Therefore if `|v(a)|≤1` and `IsSquare (F_a(s))`, then `|v(s)|=|v(a)|`. The equality of valuations of the signed terms needed below is exact.

1. If `|v(a)|≤1`, `IsSquare (F_a(u))` and `IsSquare (F_a(v))`, then the Piezas equation fails for the matched pairs `(X_a(u),X_a(1/u))`, `(X_a(v),X_a(1/v))`. The matched pair roots are `r=(a+a⁻¹)/(u+u⁻¹)`, `s=(a+a⁻¹)/(v+v⁻¹)`, both nonzero. The Piezas equation with match roots `r,s` implies `(1/r ± 1/s)^2=1` for one sign by expanding `((r²-1)(s²-1)-1)^2=4r²s²`. This gives a signed zero sum of `u+u⁻¹,v+v⁻¹,a+a⁻¹`. All three valuations equal 1 if `v(a)=0`, or `-1` if `|v(a)|=1`, so no such sum can vanish. For the zero pair among the two fifths, add the Piezas regular equations and `e f=-1`. The induced `R4`s give each paired board sum equal to `e+f`. Substituting `{e,f}={a,-1/a}` and using the injectivity of `X_a` on positive rational labels yields the displayed reciprocal pairs. The same labels admit the polynomial identities over `ℚ_[2]` after casting.
2. Suppose `a u v w=1`, `|v(a)|≤1` and `IsSquare (F_a(s))` for each `s∈{u,v,w}`. Put `x=X_a(u)`, `y=X_a(v)`, `z'=X_a(w)`, `p=xyz'`, `A=xy+xz'+yz'`, and `B=p(x+y+z')`. The exact factorization, under the product hypothesis, is

   ```text
   (3+2A+B)² - 4(A+3)(1+A+B+p²)
     = (1+a²)^4/a^4 * ∏_(ε,δ in {1,-1}) (R(u)+ε R(v)+δ R(w)).
   ```

   It can be proved by substituting `w=1/(a*u*v)` and clearing denominators. Each factor on the right is nonzero by the three-unit sum lemma, since all three `R` terms have valuation `-1` if `v(a)=0`, or 1 if `|v(a)|=1`. Thus the flex polynomial cannot vanish. This statement isolates the algebraic obstruction, with the flex equation supplied as the DKMS order-three hypothesis. [Anchored label identities](../lean/Septuple/DegenerateT.lean)
