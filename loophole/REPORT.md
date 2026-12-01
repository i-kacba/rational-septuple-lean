# Degenerate septuple {a, -1/a, c1..c5}: research report

**Outcome: no septuple found. No new degenerate sextuple found either.**

What this work produced:

1. A reduction of the whole sector to monomial designs on one conic.
2. A proof-by-enumeration that, among small monomial designs, exactly one shape (problem **R**) needs the fewest conditions.
3. An exact, symbolically verified construction: any solution of R gives a septuple.
4. Searches showing that R's core (a "G2 4-clique") has no solutions at small height.

The search scripts are in this directory. Every identity below was checked with sympy or `Fraction`.

## 0. Corrections to the parent's facts

- `c(m) = (m-1)(m+1)(am-a-m-1)(am+a+m-1)/(a(m^2+1)^2)` is **correct**: there were 0 failures in 2000 random checks.
- The **trig form is wrong as stated.** The set `{(S+sin b)/K}` is the larger set `C'_a = {c : 1 + c*c0 - c^2 is a square}`. That set only requires the product `(ac+1)·a(a-c)` to be a square.
  - Counterexample: a=2, S=3/5, K=4/5, sin b=-4/5 gives c=-1/4. Then 2c+1 = 1/2 and 1-c/2 = 9/8, and neither is a square.
  - The real C_a is an index-2 "half" of C'_a.
- Prior work exists on this exact sector. These rStation papers are in `../lit/rs`:
  - Paper 1 (dyadic analysis; when v2(a)=0, every regular subtuple contains both anchors).
  - Paper 2 (the w-coordinates; regularity ⇔ w(c)w(d)w(e)=a^4; irregular quintuples exist).
  - Paper 75 §6: one sporadic degenerate sextuple, a=4820/6713, plus a 19/21 extension. `check7.py` reproduces both.
  - Paper 20: over a genus-1 base containing a fixed zero-pair triple, a tuple has at most 5 elements.
  - Paper 21: translation constructions stop at 6 elements over Q.

## 1. Label coordinates: everything is "monomial ∈ conic"

Use paper 75's label map x(μ) = (a^2-μ^2)/(a(1+μ^2)). The following identities were verified (`verify_labels.py`):

```
1 + a x(μ)      = (1+a^2)/(1+μ^2)
1 - x(μ)/a      = μ^2 (1+a^2)/(a^2(1+μ^2))
1 + x(μ)x(ν)    = (1+a^2)(1+(μν/a)^2)/((1+μ^2)(1+ν^2))
x(μ) + x(1/μ)   = c0
```

**Same coordinates as the parent's (T, t) form.** Put a = -1/T. Then x(μ) = (T²μ²-1)/(T(1+μ²)) = c(t) with t = μ. Also D = k, and the edge condition "T t_i t_j ∈ A_D" is "μ_iμ_j/a ∈ G_k" up to sign. Problem R (§2) is the **D = 2 sector** (1+T² = 2□). The D = 1 sector (strong T) is paper 2's correspondence with square-product sextuples that have a strong member; paper 2 proves only finitely many strong specialisations exist in the three DKP square-element quintuple families.

Let `G_k = {t : 1+t^2 ≡ k mod squares}` with `k = class(1+a^2)`. The septuple conditions are then exactly:

> a ∈ G_k, μ_i ∈ G_k (i=1..5), μ_iμ_j/a ∈ G_k (i<j)

That is 16 "monomial in a conic" conditions. The known identities are all monomial in these coordinates:
- The regular (free) quintuple is μ_cμ_dμ_e = ±a.
- Paper 75's companion involution is μ ↦ a/(βμ) (`companion.py`).

**Design enumeration** (`designs*.py`). Take the labels and a to be monomials in r free variables. N counts the distinct conditions, up to sign and inversion. A zero exponent vector means μ_iμ_j = a, which is free once k = 2. Define **excess = N - 2r**: after parametrising r conditions by the conic, this is the number of conditions left over beyond the parameters.

- **4 labels (sextuple):** the minimum excess is 0. Examples are paper 75's design and the symmetric {±1,±x_u,±x_v}.
  - The r=3, |e|≤2 box has 7,853 excess-0 designs (6,836 with free k, 1,017 with k=2). The r=4, |e|≤1 box has 17,886. None in either box has excess below 0.
  - An elliptic tower would need either excess ≤ -1 (a linear tower) or two collinear condition vectors (a genus-1 base). None of these 25,739 designs has collinear condition vectors (`collinear.py`).
  - So monomial designs give **no free infinite sextuple family**. Every sextuple design needs at least one "coupling" square on a product of elliptic curves, which is exactly paper 75's mechanism.
- **5 labels (septuple):** the minimum excess is **1**.
  - Boxes searched: r=2 (|e|≤3); r=3 (|e|≤2); r=4 (|e|≤1).
  - No excess-0 design exists in any of them.
  - Every excess-1 design has k=2 and contains label 1. All 60 listed per box have the same lattice-minor invariant as design R (`design_inv.py`).
  - An excess-0 run on r=5 (|e|≤1) hit its 25-minute limit before finishing, so r=5 is **not covered**.

## 2. Problem R (the best design)

**Theorem (verified symbolically, `verify_R.py`).** Suppose a, b, c are rationals such that each of

```
1+a^2, 1+b^2, 1+c^2, a^2+b^2, a^2+c^2, b^2+c^2, a^2+b^2c^2
```

is **twice a rational square**. Then

```
{ a, -1/a, (a^2-1)/(2a), x(b), x(a/b), x(c), x(a/c) },   x(μ)=(a^2-μ^2)/(a(1+μ^2))
```

has all 21 values xy+1 square, with {a,-1/a} as the zero pair. All 21 radicands factor as squares times products of these forms; the table is printed by `verify_R.py`. A solution still has to avoid degenerate choices such as b, c ∈ {±1, ±a} or b = ±c, ±a/c.

Facts about R:

- **h = c0/2 comes for free.** If 1+a^2 = 2□, then h = (a^2-1)/(2a) is compatible with every x whose N_h-partner (h-x)/(1+hx) also lies in C_a. That partner is the regular completion of {a,-1/a,h,x}.
  - So in this sector, **any sextuple {a,-1/a,x,N_h x,y,N_h y} extends to a septuple**.
  - The sextuple and the septuple need the same 7 conditions, so there is no intermediate step.
- **Equivalent form.** {1,a,b,c} must be a "G2 4-clique": four rationals whose squares pairwise average to squares, i.e. x_i^2+x_j^2 = 2□. In addition, one perfect matching must satisfy x_1x_2/(x_3x_4) ∈ G2. Each clique has 3 matchings to try.
- **Equivalent t-form.** Put t = (1-x^2)/(1+x^2). Each t_i satisfies 1±t_i □, each pair satisfies 1 - t_it_j □, and 1 + t_bt_c - t_a(t_b+t_c) □.
- **Geometry.** For fixed a ∈ G2, b and c are points of one genus-1 curve E'_a = {μ : 1+μ^2, a^2+μ^2 ∈ 2□}. That curve has torsion Z/4×Z/2 and is often of rank 2–3. On top of that come two coupling squares. Each level of the tower would need 4 conic conditions, so this is not an elliptic tower; heuristically the 4-clique variety is of general type. Over Q(√2) the 4-clique problem is the "four numbers with pairwise sums of squares square" (Euler 4-brick) twist.

## 3. Searches and results (all negative)

| Search | Scope | Result |
|---|---|---|
| R, fibre search (`search_R.py`) | a ∈ G2 from m=p/q, \|p\|,q ≤ 60: **737 fibres**. Points of E'_a via `ellrank` gens × torsion, coefficients ≤ 10/5/3/2 by rank. | **0** 4-cliques {1,a,μ,ν} |
| R, wider fibre search | \|p\|,q ≤ 150: **all 4,582 fibres**, 424,800 points μ in total | **0** 4-cliques |
| G2 4-cliques over the integers (`int4clique.py`) | all primitive integer 4-sets ≤ **3·10^6** with x_i²+x_j²=2□ | 31,646 triangles, **0 K4** |
| Diamonds + matching (`diamonds.py`, ≤2·10^5) | 34 diamonds | 14 matchings hold, all the trivial x1x2 = zw (product diamonds) |
| Pool cliques in (T,t) form (`poolclique.py 25 14 8`) | 821 values of T (p/q with p,q ≤ 25, plus strong-T and D=2 values of T); pool t from the conic param with \|r\|,s ≤ 14 | max clique 2 for 722 values of T, 3 for 99 (free quintuples only); **0 4-cliques** |
| Free quintuple + Dujella extension of {a,c,d,e} or {-1/a,c,d,e} (`dujext.py`) | 30 random (a, c), d from E_c group points, 1,072 candidates | **0** satisfy the single remaining square |

## 4. Dead ends, with reasons

- **Order-3 point S on the curve of {a,-1/a,c}.** This would be the DKMS sextuple mechanism. The flex condition becomes (c-c0)^2 = -4, which is impossible over R.
- **Two regular fifths of one quadruple multiplying to -1** (e+e- = -1). This is the parent's g0/g1 route. Paper 1 excludes it when a is a 2-adic unit, and the parent's discriminant test found no real solutions.
- **Free quintuple + Dujella extension.** Only one square condition is missing, but 0/1072 candidates satisfy it. Paper 1 forbids it outright for a 2-adic unit.
- **General-k version of the "free h" trick.** Use labels {1/ρ, μ1, aρ/μ1, μ2, aρ/μ2}. This has excess 2; only ρ=1 (k=2) collapses it to R.
- **Small-height clique search in C_a** (the parent's prototype). It is dominated by height growth; elliptic-group enumeration plus the integer search above supersede it.
- **Translation / good-difference constructions on E'_a.** Paper 21 shows these stop at 6 elements over Q.

## 5. Status of runs at report time

All runs are finished except one:
- `search_R_150.log`: complete, 0 hits.
- `int4_3M.log`: complete, 0 K4.
- `des_5_1_ex0.txt`: **timed out**. The excess-0 search over r=5 septuple designs is inconclusive. Rerunning it needs a faster enumerator, for example C or symmetry-reduced.

## 6. Suggested next steps for other agents

1. **G2 4-cliques are the crux.** These are four squares that pairwise average to squares. Look for special subvarieties: curves of genus ≤ 1 on the 3-fold {x_i^2+x_j^2=2y_ij^2}. One option is the Kummer / Euler-brick literature for the Q(√2)-twist.
2. **Paper-75-type sextuples with 1+a^2 = 2□.** If found with labels closed under μ ↦ a/μ, they become septuples via h for free (§2). This is a cheap filter to add to any degenerate-sextuple sieve: check whether 1+a^2 is twice a square and whether the pairs come as (x, (h-x)/(1+hx)).

## 7. Follow-up after the parent's update (papers 75 and 153, structural sextuples)

All runs in this section used at most 1 core. Paper 153's text is in `dl/` (untrusted download).

- **Paper 153's design.** In label form it is anchor a with labels {q, 1/q, an, a/n}. The sextuple conditions are {a, q, an, a/n, qn, q/n} ∈ G_D: free k, excess 0.
  - Fibred over q, n runs over the genus-1 curve E_q, and a then needs 3 conic conditions (genus 5).
  - Fibred over n, the curve {t : χ(tn) = χ(t/n) = χ(t)} has **genus 3, not 1**. Six branch points, each with e=2, in a (Z/2)² cover.
  - So the sixth entry is a genuine coupling. It is not a descent coset condition.
- **Cost of a 5th label on the known designs** (`fifth_label.py`, monomial labels with exponents ≤ 3):
  - Paper 153 design: every 5th label costs **≥ 2** extra squares. Paper 153's own qn costs χ(qn²) and χ(q²n/a), as they state.
  - Paper 75 design: **≥ 2** extra squares.
  - Design R: label 1 costs **0**.
  - So with free k, a septuple is a codimension-2 condition on the sextuple family. Only the D=2 sector (problem R) avoids this, at the price of a sextuple that is itself one condition harder.
- **Group-law curves on paper 75's fibre are a dead end** (`coupling75.py`, `coupling75b.py`). I took w = ±p + T on E_{q0}, with T in torsion + {0, g1, g2}, for q0 ∈ {-5/16, 3/5, 5/7}; q0 = 2/3 and 7/11 have rank 0.
  - The coupling D(1+a²) □ holds identically only for 8 torsion shifts (out of 16 shift/sign choices). Every one of those outputs is degenerate: a repeated or zero entry.
  - Non-torsion shifts give a constant handful of hits, also all degenerate.
  - **0 genuine sextuples** out of ~3,000 hits. No structural sextuple family comes from translates or reflections.
- **Seventh element of paper 75's known sextuple.** `hyperellratpoints` on the genus-2 curve y² = Π(1+x_i e), up to naive height 10⁶, finds only e ∈ {0, a, -1/a}. So no 7th element exists up to that height.
