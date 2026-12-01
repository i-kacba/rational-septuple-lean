# RegularSeven / SignedSeven — sieve searches (piezsurf)

**No septuple and no near miss.**

* **Box sieve.** For every pair u = p/q < v = r/s in (0,1) with q, s ≤ 10⁴ (4.62·10¹⁴ pairs),
  exactly **12 first-stage solutions** exist (1+ab and 1−ab both squares).
* **u-fibre search.** Covering u height ≤ 2200 at k height ≤ 3000, and u height ≤ 200 at k height
  ≤ 30,000, gives only 2 more first-stage solutions, the largest of height 38191. There are 14 in total.
* **RegularSeven.** On every one of the 14 first-stage solutions, 1−d² is not a square, and neither is
  any of the four sign variants of 1−cd. So there are 0 near misses of the "1±ab plus one more" type.
* **General near misses.** A sieve for any 3 of the 4 conditions, every sign variant, over all
  9.6·10¹⁰ pairs of height ≤ 1200 found 0 candidates.
* **SignedSeven.** The first-stage graph has maximum degree 1, so it has no triangles and no SignedSeven
  candidate in range.

## 1. Reduction used by the sieve

Half-angle tangents: u = p/q and v = r/s, with a = (1−u²)/(1+u²), α = 2u/(1+u²), and b, β the same
from v. Then:

* 1+ab = 2(1+u²v²)/((1+u²)(1+v²)) and 1−ab = 2(u²+v²)/((1+u²)(1+v²)).
* c = w(a,b) = (1−u²v²)/(1+u²v²). This is the cosine whose half-angle tangent is uv.
* d = regD = 2uv(1+u²)(1+v²)/((1+u²v²)(u²+v²)).

With A = p²+q², B = r²+s², X = p²r²+q²s², Y = p²s²+q²r² and W = 2pqrs, the four conditions are
integer forms of even bidegree, so squareness mod ℓ depends only on u, v ∈ P¹(F_ℓ). They were checked
against the rational quantities on 300 random pairs ([regseven_ref.py](regseven_ref.py)).

| condition | form |
|---|---|
| C1: 1+ab | 2ABX |
| C2: 1−ab | 2ABY |
| C3: 1−d² | (XY)² − (WAB)² |
| C4: 1−cd | Y·(X²Y − W(q²s²−p²r²)AB) |

**Symmetries used.**
* u → −u and v → −v flip α and β, hence d.
* u → 1/u is a → −a; it swaps C1 and C2 and turns c into (a−b)/(1−ab).
* The swap u ↔ v fixes everything.

So the domain 0<u<v<1 together with the four variants 1 ∓ c1·d and 1 ∓ c2·d covers every sign choice
of (a,b,α,β) in the statement. Here c1 = (a+b)/(1+ab), c2 = (a−b)/(1−ab), and d > 0.
[verify_nm.py](verify_nm.py) maps each variant back to the theorem's (a,b,α,β).

**Both targets live on the same graph.** Call a pair an *edge* when 1+ab and 1−ab are both squares.
* **SignedSeven.** `Signed3 a b c` means exactly that each of the three pairs is an edge. So SignedSeven
  is an edge **triangle** together with J = 1+ab+ac+bc a square, tested for all 4 sign classes.
* **RegularSeven.** This is an edge together with its regular third vertex −d: RegularFour gives
  C3 ⇒ Signed3 a b (−d), and J(a,b,−d) = (1+ab)(1−cd). The four C4 variants are the four sign classes
  of J on the triangle {a, b, d}.
* Guards: any candidate would be checked by `regular_seven_check` / `signed_seven_check`, which
  transcribe signedChart, 1−bd ≠ 0, 1+bc ≠ 0 and Ordinary from the .lean file. As a test, triples
  containing 0 fail the guards: entries collide or are 0.

**Geometry of the edges.**
* κ = ab satisfies 1+κ = m² and 1−κ = n², with m²+n² = 2. The edges are therefore the rational
  points of an elliptic surface over the conic m²+n² = 2, with fibre E_κ = {1−a² = □, a²−κ² = □}.
  This is refl's `regular_hunt` fibration, whose t is κ. The edges (17/133, 49/153) and
  (2227/9947, 2121/8075) both lie on κ = 6240/7921, refl's rank-2 fibre.
* **New: the u-fibres are genus-3 hyperelliptic curves.** Fix u and put x = v².
  * C1/C2 = (1+u²x)/(u²+x) = ρ².
  * C2 ⇔ 2(1+ρ²) = □, so ρ = (k²−4k+2)/(k²−2) and x = (1−ρ²u²)/(ρ²−u²).
  * The edge condition x = v² is then w² = f_u(k), where f_u is the product of the four quadratics
    q(k²−2) ∓ p(k²−4k+2) and q(k²−4k+2) ∓ p(k²−2), of degree 8 in total.
  * PARI `hyperellratpoints` solves this in about 3–6 ms per u at k-height 3000. On v-heights it
    reaches roughly H(k)²·H(u).

## 2. Searches and results

| search | range | work | first-stage edges | near misses | septuples |
|---|---|---|---|---|---|
| (u,v) box sieve, [regsieve.cpp](regsieve.cpp) | 0<u<v<1, denominators ≤ **10⁴** (N = 30,397,485 fractions, 4.62·10¹⁴ pairs) | 3 × 11,100 s at machine load ≈ 30; blocked bitsets over 8 primes, then 32 extra primes, then exact __int128 | **12** | 0 | 0 |
| u-fibre, [ufibre.py](ufibre.py) | u height ≤ 1500 (684,181 curves), k height ≤ 3000 | 3 × 1060 s | 12, of which 2 are outside the box | 0 | 0 |
| u-fibre, small u, large k | u height ≤ 200 (12,231 curves), k height ≤ 30,000 | 3 × 205 s | 4, all already known | 0 | 0 |
| u-fibre, next u band | 1500 < u height ≤ 2200 (787,062 curves), k height ≤ 3000 | 3 × 1390 s | 2, both already in the box | 0 | 0 |
| general 3-of-4 sieve, [nearmiss.cpp](nearmiss.cpp) | 0<u<v<1, denominators ≤ 1200 (9.6·10¹⁰ pairs), all 4 C4 variants | 3 × ~10 min | n/a | **0** | 0 |
| SignedSeven triangles | the union of the 14 edges, plus every neighbour pair tested exactly | trivial | max degree 1 | n/a | 0 |

**Validation.**
* `regsieve` returns exactly the edge set of an exact brute force over all 1.2·10⁹ pairs at H = 400:
  3 edges, in 0.08 s versus 24 s ([brute_edges.cpp](brute_edges.cpp)).
* `nearmiss` matches an exact Python brute force at H = 40 with threshold 1 (33 pairs).
* Both sieves have no false negatives: a square is a residue mod every prime, and the forms have even
  bidegree.

**All first-stage edges found.** Each is listed as u, v, its height, and κ = ab. On every edge, C3 fails
and so do all four C4 variants, giving mask 1100000.

| u | v | height | κ = ab |
|---|---|---|---|
| 17/133 | 49/153 | 153 | 6240/7921 |
| 31/92 | 83/155 | 155 | 1567944/3553225 |
| 7/113 | 113/316 | 316 | 5544/7225 |
| 49/299 | 161/627 | 627 | 240/289 |
| 65/287 | 471/1022 | 1022 | 20064/34225 |
| 791/1947 | 491/791 | 1947 | 150960/474721 |
| 496/2603 | 411/781 | 2603 | 1871016/3553225 |
| 26/313 | 671/2817 | 2817 | 721056/819025 |
| 98/799 | 1309/2867 | 2867 | 188784/297025 |
| 1673/2921 | 1081/1778 | 2921 | 4896/21025 |
| 31/147 | 689/3007 | 3007 | 8145984/9891025 |
| 2227/9947 | 2121/8075 | 9947 | 6240/7921 |
| 2599/10447 | 337/736 | 10447 | u-fibre only |
| 2395/38191 | 41/363 | 38191 | u-fibre only |

Growth of the edge count with the box size: 3 edges up to H = 400, 6 up to 2000, 12 up to 10⁴. The
first stage is already sparse, so a box search cannot reach the final conditions by chance. Any further
progress has to come from the fibrations, along κ (refl) or along u (here).

## 3. What would be worth doing next

* The u-fibre curves w² = f_u(k) have genus 3. Their Jacobians may split, because the cover is built
  from conic covers; I did not check this. If they do, Chabauty or elliptic-quotient arguments per u
  would become feasible. The cheap route is to extend `ufibre.py` to u height 10⁴ (about 3·10⁷ curves,
  roughly 30 h per core) or to larger k-heights for small u.
* The RegularSeven conditions along a single κ-fibre E_κ:
  * d = 2αγ/(a·m²n²), with γ² = a²−κ², and c = (a²+κ)/(a(1+κ)).
  * C3: a²m⁴n⁴ − 4(1−a²)(a²−κ²) = □, a quartic in a.

  So on each fibre the problem is a (Z/2)² cover of an elliptic curve. This is refl's domain.

## Reproduction

* `g++ -O3 -march=native -o regsieve regsieve.cpp`, then `./regsieve H nproc tid out` for each tid.
  Merge the outputs and run `python process_edges.py edges...` for the RegularSeven test, the near
  misses and the SignedSeven triangles.
* `python ufibre.py Umax h nproc tid out [Umin]` runs the u-fibre search.
* `./nearmiss H nproc tid 3` runs the general near-miss sieve; check its candidates with
  `python verify_nm.py file`.
* Logs: `log_regsieve_10000_*.txt`, `log_uf_*.txt`, `log_nm_1200_*.txt`. Data: `edges_10000_all.txt`,
  `uf_1500_all.txt`, `edges_union.txt`, `processed_union.txt`.
