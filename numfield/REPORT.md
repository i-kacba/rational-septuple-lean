# Number-field septuples: structure, fields, Galois action (numfield/)

**No rational septuple was found.** Everything below is **computational, unformalized** unless marked as literature.
All septuples claimed here were checked with exact number-field arithmetic (PARI `nfroots` in the stated field):
7 distinct nonzero entries, all 21 radicands squares.

## Summary

1. **Literature.** Septuples over quadratic fields with *rational* entries are already in print: Gibbs (2018) notes
   that every almost-septuple (one failing radicand `r`) is a Diophantine septuple over `Q(√r)`, and lists three.
   No published septuple over a number field with genuinely irrational entries was found. The number-field
   literature is about **integral** tuples (`Z[√D]`, rings of integers), not fields.
2. **Rational near-misses = quadratic septuples.** All 100 rational 20/21 sets of `nearfam/census.json` are
   septuples over `Q(√d)`. The fields are unrelated and large: smallest `|d|` is 3869 (`d=−3869`), and 7 of the 100
   are imaginary. None of the 22 19/21 sets has its two failing radicands in one square class.
3. **Zero-dimensional C=0 mirror systems (regconf §11).** I extracted every Galois orbit of 43 of the 50
   five-mark mirror systems with known geometric counts (table: §3). That is 1637 points of the `(t,a,b,c)` chart
   (3274 counting both signs of `τ`) in 89 Galois orbits: **63 ordinary orbits (1511 points)** and 26
   degenerate ones.
   - In every ordinary orbit `K=Q(t,a,b,c)`, **all 21 radicands lie in the subgroup `⟨t, 1+t⟩` of `K*/K*²`**.
     The test is exact in 60 orbits and uses Chebotarev symbols in the 3 of degree > 30. This independently
     confirms regconf's `C=0` claim on number-field points. The septuple field is therefore
     `L = K(√t, √(1+t))`.
   - Status of `(t, 1+t)` across the 63 orbits: both squares in 11 (septuple over `K` itself, degree 24–52);
     only `1+t` a square in 31; only `t` a square in 4; neither in 17.
   - Ordinary orbits have degree 3–52. Their fields look generic: Galois groups `S₃`, `S₆` and `S₇` (twice) where
     computable, no quadratic subfields in any orbit field of degree ≤ 12, and Frobenius statistics of large
     groups.
   - All orbits of degree 1–2 (and some of degree 3, 4, 5, 7, 8, 9 and 11) are **degenerate** boundary points:
     repeated entries, or a zero entry.
   - Smallest septuple field: `[L:Q]=12` (explicit below).
   - The 7 largest rows (regconf's signed-chart solves, 80–272 points) did not finish in the plain chart within
     5000 s. Only their eliminant factor structure is recorded (§3).
4. **Galois action on the 7 entries.** In 5 of the 63 orbits a Galois element permutes the septuple's own
   entries. The stabilizer always has order 2 and is one of two kinds:
   - the swap `x₁ ↔ ι(x₁)` inside one reflected pair (3 orbits);
   - the swap `(3 5)(4 6)` of two reflected pairs (2 orbits).

   The 7-*set* is then defined over a field of half the degree, while the labelled point needs the full field.
   No orbit has a Galois-stable set over `Q` or over a quadratic field.
5. **Galois-stable septuples exist on the 2-adically obstructed reflected-Piezas curve (row I `24/56`).**
   The genus-3 invariant curve has the rational point `(w,s)=(−3/5, 737/400)`. It gives a septuple with all
   entries in `Q(√−11, √97)` that is a Diophantine septuple over a degree-16 field. As a set it is **stable under
   `Gal(·/Q(√−11))`**, and up to global sign it is defined over `Q` (its even power sums are rational). This
   is an explicit "septuple closed under conjugation". It cannot descend: the obstruction vector of square
   classes is `(T, d₁, d₂, 1+T) = (−11, 1, −1067, −11)`.
6. **Descent verdict.** Galois-twisting does not change the problem's cost. A Galois-stable family over
   quadratic fields is a twist of the same configuration variety. Its rational septuples are the fibre over
   `d ∈ Q*²`, which is exactly one extra square condition. Number fields add one free parameter, the same gain
   a 20/21 near-miss family has. What they do give cheaply is the **obstruction vector**: the square classes
   that must all become trivial. The concrete leftover lead is in §6.

## 1. Literature (sources in `lit/`, downloaded, untrusted)

- **Gibbs, "Diophantine quintuples over quadratic rings"**, preprint 2018, Zenodo 10.5281/zenodo.2537800
  (`lit/gibbs_quadratic_rings_1802.0176v1.pdf`). Relevant observations:
  - A rational `D(n)`-tuple divided by `√n` is a `D(1)`-tuple over `Q(√n)`. This is exactly our shape
    `x_i = √A·y_i`.
  - The two non-regular extensions `a_{m+1}, a_{m+2}` of an `m`-tuple give an `(m+2)`-tuple over
    `X[√(a_{m+1}a_{m+2}+1)]`.
  - "three examples of almost Diophantine septuples … provides three examples of Diophantine septuples over
    `Q[√D]` for three different positive integers `D`."

  His search finds integral quintuples in `Z[√D]` for every positive squarefree `D ≤ 22`, and none for `D<0`
  (Gaussian integers included).
- **Dujella–Franušić–Petričević**, "Formulas for Diophantine quintuples containing two pairs of conjugates in
  some quadratic fields", Period. Math. Hungar. 85 (2022) 303–311 (`lit/dujezrinvin3.pdf`). Galois-stable
  *integral* quintuples `{e, a±b√D, c±d√D}` with `c±d√D` the regular extensions of `{e, a±b√D}`. Families such
  as `D=1+n²(n+1)²`. They also note the trivial construction: for an integer triple, `{a₁,a₂,a₃,d₊,d₋}` lives over
  `Z[√D]`, `D=d₊d₋+1`. This is the integral analogue of item 2 of the summary.
- **Dujella, open problems list (14 Nov 2026)** (`lit/open2.pdf`). Problem 3.2 (rational septuple) is open.
  Problems 1.11–1.13 concern `D(1)`-tuples in **rings of integers**:
  - Fraga (Sept 2026): the size is bounded by `C_d` depending only on `[K:Q]`; `|A|<2233` for quadratic `K`.
  - Franušić–Pejković (Oct 2026): at most 5 elements in imaginary quadratic `O_K`.
  - Problem 1.11 (a `D(1)`-quintuple in imaginary quadratic `O_K`) is open.

  Nothing bounds tuples over a number *field*, since that would include the rational case.
- **Dujella–Jukić Bokun–Soldo**, "On the torsion group of elliptic curves induced by Diophantine triples over
  quadratic fields", arXiv:1604.06136 (`lit/1604.06136.pdf`). Over quadratic fields, triple curves
  `y²=(x+ab)(x+ac)(x+bc)` can have torsion `Z/2×Z/10`, `Z/2×Z/12` and `Z/4×Z/4`, impossible over `Q`, and
  infinitely many triples realize each. This is a mechanism (more torsion, hence more automatic compatible
  elements, as in DKMS) that exists only over number fields and cannot descend.
- **Dujella–Kazalicki**, "More on Diophantine sextuples" (arXiv:1609.06986). Piezas' sextuple
  `{a,b,c,d,x₁,x₂}` has `x₁,x₂` as roots of a quadratic. But `x₁,x₂ = x(W±V)/abc` with `W,V ∈ E_abc(Q)`, so
  they are **automatically rational** for a rational quadruple satisfying the Piezas condition. There is no
  quadratic-field relaxation hiding there.
- **Kazalicki**, "Quadratic twists of genus one curves and Diophantine quintuples" (`lit/twists.pdf`). No
  rational `D(d)`-sextuple is known for nonsquare `d` (also Dujella Problem 5.10). By Gibbs' rescaling, a
  septuple over `Q(√d)` of the form `Y/√d` with every radicand in `dQ²` would be a rational `D(d)`-septuple.
  That would answer Problem 5.10, which asks only for a `D(d)`-sextuple, in a stronger form.
- No source gives a septuple over a number field with irrational entries, or any structure theory of such
  septuples. Searched: Dujella's papers, references page and book bibliography; Kazalicki; Petričević; Gibbs;
  arXiv keyword searches.

## 2. Quadratic septuples with rational entries (`nearmiss_fields.py`, output `nearmiss_fields.txt`)

A rational 7-set whose failing radicands all lie in one class `dQ*²` is a septuple over `Q(√d)`.

- All **100** 20/21 sets of the census qualify. Smallest fields: `d = −3869` (rStation post 110 #29),
  `5961` (#49), `14881` (#6), `19291` (#11), `−20599` (#34). Only `7918234` occurs twice. Seven are imaginary.
- **0 of 22** 19/21 sets have their two failing radicands in the same class, so none is a quadratic septuple.
- The Croatian olive (Dujella Problem 3.3) gives infinitely many septuples over quadratic fields `Q(√r(k))`. Over a
  *fixed* field each such family has finitely many members (the twist `d·w² = r(k)` has genus 15).

The fields show no pattern; `d` is effectively random. This is the "one free parameter" picture of §6.

## 3. Algebraic points of the zero-dimensional five-mark mirror systems

**Method.** `extract.py` rebuilds each regconf mirror chart `(t,a,b,c)` system (`five_mark_solve.system`,
`τ²=t`), computes its lex basis with Singular as regconf does, and factors the eliminant. `analyze.py` splits
the points into Galois orbits:

- per factor, by triangular back-substitution;
- for non-shape fibres, through a generic coordinate change on `G + (f)`.

For each orbit `K = Q[z]/P` it computes:

- degeneracy (zero or repeated entries);
- square classes of `t`, `1+t` and the 21 radicands `R_ij = 1+t·y_i y_j ∈ K`;
- `[L:Q]`;
- entry degrees;
- Galois group data (`polgalois` for degree ≤ 7, Frobenius cycle types otherwise), plus `nfinit` and subfields
  for degree ≤ 12.

`galois_perm.py` computes the label permutations realized by Galois elements, numerically, at 270 digits.

Note: regconf's mirror solver keeps boundary points when the chart ideal is already finite. Its "geometric
points" counts therefore include degenerate points. Those are separated here.

**Per-row results** (`summarize.py` → `orbits_table.md`, full per-orbit data in `orbits_table.tsv`).
"Points" counts both signs of `τ`, as regconf does. It equals regconf's "geometric points" column in 42 rows,
including `455,565,580,581,592` (scheme degree 84, 78 distinct). For `455,560,581,587,588` regconf lists scheme
degree 96 with the geometric count pending; the radical has **92** points (new count). "min set field" is the degree of the field of
definition of the unordered 7-set (from `galois_perm.py`, 270-digit arithmetic).

| Configuration | Points | Ordinary orbit degrees | Degenerate orbit degrees | min `[L:Q]` | min set field | Nontrivial stabilizer (orbit degree: permutation) |
|---|---:|---|---|---:|---:|---|
| `455,560,562,564,578` | 38 | 3, 8 | 1, 2, 2, 3 | 12 | 6 | — |
| `455,560,562,587,589` | 40 | 10, 10 | — | 20 | 10 | 10: (3 5)(4 6), both orbits |
| `455,560,565,569,586` | 50 | 25 | — | 50 | 25 | — |
| `455,560,565,580,588` | 50 | 25 | — | 50 | 50 | — |
| `455,560,562,564,589` | 52 | 12, 14 | — | 24 | 12 | — |
| `455,560,562,576,585` | 52 | 16 | 5, 5 | 32 | 16 | 16: (1 2) |
| `455,560,565,588,594` | 54 | 27 | — | 54 | 54 | — |
| `455,560,565,569,577` | 56 | 6, 7, 7, 8 | — | 24 | 12 | — |
| `455,560,564,567,589` | 58 | 14, 15 | — | 56 | 28 | — |
| `455,565,581,590,593` | 58 | 29 | — | 58 | 58 | — |
| `455,560,562,564,592` | 60 | 12, 18 | — | 24 | 24 | — |
| `455,560,562,580,588` | 60 | 30 | — | 30 | 30 | — |
| `455,560,562,580,589` | 60 | 12, 18 | — | 24 | 24 | — |
| `455,560,565,586,589` | 66 | 33 | — | 66 | 33 | — |
| `455,560,580,586,588` | 66 | 33 | — | 66 | 66 | — |
| `455,560,562,587,594` | 68 | 31 | 3 | 31 | 31 | — |
| `455,560,564,581,592` | 74 | 18, 19 | — | 72 | 36 | — |
| `455,560,580,583,589` | 74 | 37 | — | 74 | 74 | — |
| `455,560,580,586,589` | 74 | 37 | — | 74 | 74 | — |
| `455,560,565,569,594` | 76 | 38 | — | 38 | 38 | — |
| `455,560,565,575,586` | 76 | 19, 19 | — | 38 | 38 | — |
| `455,565,580,581,592` | 78 | 29 | 1, 9 | 58 | 58 | — |
| `455,560,562,576,588` | 80 | 10, 14 | 3, 3, 5, 5 | 20 | 20 | — |
| `455,560,562,576,589` | 80 | 24 | 3, 5, 8 | 24 | 24 | — |
| `455,560,586,589,594` | 80 | 30 | 3, 7 | 60 | 60 | — |
| `455,560,565,569,591` | 84 | 42 | — | 42 | 42 | — |
| `455,560,565,582,594` | 84 | 18, 24 | — | 36 | 36 | — |
| `455,560,565,585,586` | 84 | 42 | — | 42 | 42 | — |
| `455,560,565,586,593` | 84 | 42 | — | 42 | 42 | — |
| `455,560,580,583,594` | 84 | 16 | 4, 11, 11 | 32 | 16 | 16: (1 2) |
| `455,560,565,580,589` | 88 | 44 | — | 44 | 44 | — |
| `455,560,581,585,594` | 88 | 30 | 7, 7 | 60 | 30 | 30: (1 2) |
| `455,560,564,567,592` | 92 | 20, 26 | — | 40 | 40 | — |
| `455,560,564,581,594` | 92 | 22, 24 | — | 44 | 44 | — |
| `455,560,581,587,588` | 92 | 33 | 1, 1, 11 | 66 | 66 | — |
| `455,565,580,583,588` | 94 | 22, 25 | — | 44 | 44 | — |
| `455,560,564,581,589` | 96 | 24, 24 | — | 48 | 48 | — |
| `455,560,567,589,594` | 96 | 48 | — | 48 | 48 | — |
| `455,560,565,589,594` | 104 | 52 | — | 52 | 52 | — |
| `455,560,569,580,586` | 104 | 52 | — | 52 | 52 | — |
| `455,565,580,583,593` | 104 | 25, 27 | — | 50 | 50 | — |
| `455,560,580,583,588` | 108 | 27, 27 | — | 54 | 54 | — |
| `455,560,583,586,593` | 116 | 27, 31 | — | 54 | 54 | — |

**The 7 large rows.** Eliminant factor structure in regconf's signed `(w,u,y)` chart (`big_rows_eliminant.py`,
`logs/big_rows.log`), listed as irreducible factor (degree, multiplicity). A factor of multiplicity > 1 has
several points per fibre, so these are projection orbits, not yet point orbits.

| Rows | Eliminant | Factors |
|---|---:|---|
| `455,560,586,602,612` and `455,560,586,605,612` | 52 | 9, 8, 7, 5, 5, 3, 3, (2,×4), (1,×4) |
| `455,560,581,601,615` and `455,560,581,602,614` | 93 | 8 ×8, 7, 7, (2,×5), (1,×5) |
| `455,560,586,589,611` | 174 | 22, 22, 17, 16, 14, 14, 14, 12, 12, 10, 3, (2,×8), 2 |
| `455,560,586,603,611` and `455,560,586,608,611` | 187 | 12 ×4, 10 ×4, 8 ×6, 3, (2,×19), (2,×3), 2, 2 |

regconf already found that these have no rational points. Whether their low-degree multiple factors carry
ordinary points was not resolved here.

**Smallest explicit septuple (exact check: `explicit_septuple.py rows/row_455_560_562_564_578.json 3 1`).**
Row `455,560,562,564,578`, orbit `K = Q(θ)`, `θ³−θ²+θ+35=0` (an `S₃` cubic, disc `−2³·1049`):

```text
t = −23/7056 θ² + 229/3528 θ − 1049/1008       a = −7/144 θ² + 1/8 θ − 151/144
b = −25/1764 θ² − 11/882 θ − 271/252           c = 31/882 θ² + 5/49 θ − 173/126
x_i = τ·y_i,  τ² = t,  y = (1, a/t, (t−a)/((1+a)t), b/t, (t−b)/((1+b)t), c/t, (t−c)/((1+c)t)):
y1 = 20483/477445 θ² − 5850/95489 θ + 87082/95489      y2 = −5753/190978 θ² + 14133/477445 θ + 168389/190978
y3 = 15233/954890 θ² + 7251/95489 θ + 192623/190978    y4 = −80231/954890 θ² + 145143/477445 θ + 205307/190978
y5 = −7927/190978 θ² − 6021/477445 θ + 268139/190978   y6 = −382/477445 θ² + 64152/477445 θ + 62099/95489
```

`t` and `1+t` are independent nonsquares in `K`. `L = K(√t, √(1+t))`, `[L:Q]=12`, and `polredbest(L)` is
`z¹²+1200z¹⁰+537399z⁸+105937808z⁶+7567935471z⁴−44025625440z²+117376815609`. Result: nonzero, distinct,
21/21 squares in `L`.

## 4. Galois action on the entries

`galois_perm.py` lists, for each ordinary orbit, the label permutations `π` with `σ(S)=π(S)`.

Labels are mirror labels: `0=τ`, `(1,2)=(x₁,ι(x₁))`, `(3,4)=(x₂,ι(x₂))`, `(5,6)=(x₃,ι(x₃))`.

- In 58 of 63 orbits only the identity appears, together with `S ↦ −S` from `τ ↦ −τ`. The labelled field and
  the set's field then coincide.
- **`(1 2)`** in rows `455,560,562,576,585`, `455,560,580,583,594` and `455,560,581,585,594` (orbit degrees 16,
  16, 30). A Galois element swaps `x₁ ↔ ι(x₁)` and fixes the other five entries. The pair `{x₁, ι(x₁)}` is then
  conjugate over the set field `F`, and the shape is `{τ, z, z̄, x₂, ι(x₂), x₃, ι(x₃)}` with `ι(z) = z̄`. This
  is the one-pair twisted mirror of §6.
- **`(3 5)(4 6)`** in row `455,560,562,587,589` (both degree-10 orbits). A Galois element fixes `τ, x₁, ι(x₁)`
  and swaps the reflected pairs `{x₂,ι(x₂)} ↔ {x₃,ι(x₃)}`. The shape is `{τ, x, ι(x), z, ι(z), z̄, ι(z̄)}`.
- In each case `[K(τ):F] = 2`. No orbit has a larger stabilizer, and no set is defined over `Q` or a quadratic
  field. The smallest set field is degree 6 (row `…564,578`, the degree-12 septuple below).

## 5. Galois-stable septuples from the reflected-Piezas invariant curves

regconf §6 proved that **no reflected Diophantine septuple over `Q₂` contains a Piezas sextuple**. The two
`C=0` curves `24/56` (row I) and `25/46` (row II) therefore have no rational septuple. The proof uses entries
in `Q₂`. In the invariant coordinates of regconf (`p=BD`, `q=EF`, `s=(B+D)/τ`, `T=τ²`) the entries are:

- `τ = √T`;
- `B, D` = roots of `X² − τsX + p` (discriminant `d₁ = Ts² − 4p`);
- `E, F` = roots of `X² − τ(1−q)X + q` (`d₂ = T(1−q)² − 4q`; row II fixes `E−F` instead);
- `A = ι(B)`, `C = ι(D)`.

So a **rational point of the invariant curve is a septuple whose 7-set is stable under `Gal(·/Q(τ))`**.
Conjugating `√d₁` swaps `B↔D` and `A↔C`; conjugating `√d₂` swaps `E↔F`. Up to sign the set is defined over `Q`.
The 2-adic obstruction does not apply to these Galois-stable sets unless all entries lie in `Q₂`.

**Row I** (`galois_stable_I.py`, height of `w` ≤ 1200, `logs/rowI_1200.log`): five rational points on the
genus-3 curve `F(w,s)=0`, the same five as at height 300:
`(−1, 3/2)`, `(0, 2)`, `(2, −2)`, `(1/2, 0)` and `(−3/5, 737/400)`. The first four are guard or degenerate.
**`(w,s) = (−3/5, 737/400)` is ordinary.** Here `p=−55/64`, `q=−16/25`, `T=−100/99`, `d₁=(11/120)²`,
`d₂=−388/2475`, `1+T=−1/99`. The entries are:

```text
τ = (10/33)√−11
A = 1/15 + (109/330)√−11      C = −Ā = −1/15 + (109/330)√−11
B = 11/240 + (67/240)√−11     D = −B̄ = −11/240 + (67/240)√−11
E, F = (41√−11 ± √−1067)/165        (√−1067 = √−11·√97)
```

Exact check (`verify_rowI_point.py`, self-contained, no regconf code): nonzero, distinct, 21/21 radicands squares
in a degree-16 field `L`, a quadratic extension of `Q(i, √11, √97)`. `nfdisc(L) = 2¹⁶·11⁸·97⁸`. Further facts:

- The entries generate only `Q(√−11, √97)`.
- Three radicands are rational: `1+AC = −9/44`, `1+BD = 9/64`, `1+EF = 9/25`.
- The power sums `Σx²`, `Σx⁴`, `Σx⁶` are rational; `Σx` and `Σx³` lie in `Q(√−11)`.

Galois structure on `Q(√−11, √97)`: `√97 ↦ −√97` swaps `E ↔ F` and fixes the other five entries, so `S` is
stable over `Q(√−11)`. `c: √−11 ↦ −√−11` (fixing `√97`) gives `c(τ)=−τ`, `c(A)=−C`, `c(B)=−D`, `c(E)=−E`, `c(F)=−F`, so
`c(S) = −S`.
Hence `{x_i²}` is a Galois-stable set over `Q`. A rational septuple in this family would need `T, d₁, d₂, 1+T`
and the three spoke radicands all to be squares. regconf §6 excludes that 2-adically for every point. Here
`−11 ≡ 5 (mod 8)`, so `√−11 ∉ Q₂`: this septuple escapes the 2-adic argument only because it is not over `Q₂`.

**Row II** (`galois_stable_II.py`, height of `q` ≤ 80, PARI resultants): all rational points found are on the
degenerate `T=−1` component or fail guards. regconf's logged "simple rational point" `(q,p)=(15,11/5)` has no
affine `s`: the product and cross equations have no common root. It is a solution at infinity. No ordinary point.

## 6. Descent analysis

- **Twists.** Let `V` be a configuration variety, with labelled points and all 21 square roots, and
  `G = Aut(config) × {±1}`. The 7-set of `P ∈ V(Q̄)` is defined over `F` iff its image in `V/G` is `F`-rational.
  Galois-stable septuples over quadratic fields are rational points of twists `V^{(π,d)}`, `π ∈ G` an involution.
  For fixed `d` this is a `Q`-form of `V`, with the same genus and the same expected dimension. Over all `d` it
  is one free parameter more. Rational septuples are the `d ∈ Q*²` fibre. Example: take mirror septuples with all
  three reflected pairs conjugate over `K = Q(√d)`, i.e. `ι(x_k) = x̄_k ⇔ Tr x_k = τ(1−N x_k)`.
  - The norms of `1+τx_k`, `1+x_k x_l` and `1+x_k ι(x_l)` are automatically in `Q ∩ K²`, by the reflection
    identities of CONTEXT fact 6. So each of these `K`-conditions costs one rational (trace) condition.
  - `1+x_kι(x_k) = 1+N(x_k)` must lie in `Q² ∪ dQ²`.
  - In the counting of fact 6 (spokes parametrized) this gives 9 conditions on 5 parameters (`s, d`, one per
    pair), against 9 on 4 over `Q`.
- **Consequence.** Number fields lower no barrier. A Galois-stable family costs the same as a 20/21 near-miss
  family, and the descent condition plays the role of the 21st radicand. The quadratic fields that occur (§2,
  §3, §5) are unrelated across families, so no single field (e.g. `Q(i)`, `Q(√2)`) suggests a construction over
  `Q`. One structural difference: some septuple mechanisms over quadratic fields use torsion impossible over `Q`
  (Dujella–Jukić Bokun–Soldo). Septuples built that way can never descend.
- **What is useful.** Rational points on quotient (invariant) curves of `C=0` families are cheap to find and
  give number-field septuples together with their **obstruction vector** of square classes. A rational septuple
  is a quotient point where that vector vanishes. regconf already uses quotients; the quotient points whose
  lifts were rejected as irrational are exactly Galois-stable septuples. Lead: run the obstruction-vector
  bookkeeping on regconf's §8 quotient points with irrational lifts (genus-2 quotient of shared `596 (16,8)`:
  `R = 45/32, 137/2048, 17/81, 5/4, 1525/4, 5/32`), and on the plane quotients of the 13 open §8 models.

## 7. Dead ends recorded

- regconf §8 plane points rejected only as "nonsquare scale" (`closure_shared_598_14x5` at `(r,U)=(−3/5,−1)`
  and `(−1/5,−8/9)`, `twisted_decode.py`) are **degenerate**: their lifts `√A·Y` (`A=125/64`, `−125/144`) have
  repeated entries.
- Plane sieve of all 13 open §8 models **without** the scale test (`twisted_sieve.py --height 2000`,
  `logs/twisted_2000.log`): every rational plane point (7–14 per model) is a guard, entry-guard or no-scale
  point. There is no septuple over `Q(√A)` of the form `√A·Y` on these curves at that height. regconf's scale
  filter was not hiding twisted points; the plane curves themselves have almost no rational points.
- No ordinary orbit of a zero-dimensional five-mark mirror system has degree ≤ 2. Every septuple from these
  systems needs `[L:Q] ≥ 12`.

## Reproduction (heavy steps on compute-host via `../hl.sh`)

```sh
./hl.sh run numfield batch2 ./run_batch.sh keys.txt        # extract.py + analyze.py per row
../venv/bin/python -I galois_perm.py rows/row_KEY.json      # Galois label permutations
../venv/bin/python -I explicit_septuple.py rows/row_455_560_562_564_578.json 3 1
../venv/bin/python -I big_rows_eliminant.py 455,560,586,602,612 ...   # signed-chart eliminants (big rows)
../venv/bin/python -I galois_stable_I.py 1200 ; ../venv/bin/python -I verify_rowI_point.py
../venv/bin/python -I rowI_radicals.py                      # the Row I septuple in radicals (sympy)
../venv/bin/python -I galois_stable_II.py 80
../venv/bin/python -I twisted_sieve.py --height 2000 --jobs 3   # needs projection_sieve_bin built on the host
../venv/bin/python -I nearmiss_fields.py ../nearfam/census.json
python3 summarize.py                                        # orbits_table.md / .tsv
```

Notes for reuse: `analyze.py`'s `distinct_conjugate_sets` field is unreliable. It was computed at cypari2's
default 38-digit precision; use `galois_perm.py`. cypari2's `polroots` ignores both
`default("realprecision")` and `set_real_precision`, so pass `precision=` in bits. `hl.sh run/push` re-uploads
local files, so delete stale outputs on both sides before rerunning.
