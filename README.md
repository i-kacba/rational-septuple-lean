# Rational Diophantine septuples — a machine-checked attack log

This repository records a multi-agent attack (30 Nov – 1 Dec 2026) on the open problem

> Does there exist a **rational Diophantine septuple**: seven distinct nonzero rationals such that
> `x*y + 1` is the square of a rational for every pair?

stated in Lean as `DiophantineTuple.rational_7_tuple` in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(`∃ t, IsRationalDiophantineTuple t ∧ t.card = 7`) and listed on
[Left to Solve](https://lefttosolve.com/p/DiophantineTuple.rational_7_tuple).

**No septuple was found and non-existence was not proved.** What is here is a map: reductions that would produce a
septuple, structural constraints valid for every septuple, exclusions of many structured families, search ranges,
and the dead ends — with a clear split between what is kernel-checked in Lean and what is only computational.

Credit: [@i-kacba](https://github.com/i-kacba) (owner); work done by AI agents (Claude Code / Codex) under his
direction. License: Apache-2.0.

## Where to start

- [`docs/ATTACK_LOG.md`](docs/ATTACK_LOG.md) — numbered facts 1–21 with their status tags
  (`[Lean: file#theorem]`, computational, unverified), written during the attack.
- [`panel/SYNTHESIS.md`](panel/SYNTHESIS.md) — a fresh-eyes strategy panel (four perspectives) on what is
  exhausted and what is still worth trying; individual opinions in `panel/*.md`.
- [`lean/INDEX.md`](lean/INDEX.md) — index of the formal results.
- [`docs/scout_report.md`](docs/scout_report.md) — literature digest (Dujella et al., rStation corpus).

## What is proved in Lean (selection)

About 1,900 theorems/lemmas (`lean/Septuple`, `lean/Disproof`, `refl`, `honest`, `regconf`, `funcfield`); no file contains
`sorry` or `native_decide`. Every file was checked with `lean/check.sh` (which rejects `sorry` and any axiom other
than `propext`, `Classical.choice`, `Quot.sound`) by its author, and the results cited below were re-checked
independently. Final audit (1 Dec 2026): every `.lean` file in `lean/Septuple`, `lean/Disproof`, `refl`, `honest`
and `regconf` re-checked with `lean/check.sh` — 161/161 `CHECK: OK` (`lean/audit_all.tsv`); the three
`Disproof` modules finished after the audit started and the three `funcfield/*.lean` files were re-checked
separately, also OK.

- **Every septuple** (any rational Diophantine tuple where stated): at most one pair with `xy = -1`
  (`Septuple/ZeroPair`); a product of two pair-products is never `-1`, `2`, `1/2` (`Disproof/GlobalProducts`);
  at most 9 regular quintuples, 6 DKMS stars and 11 realized Piezas boards; no `K_{2,3}` in the
  regular-quintuple graph; at most 3 regular quadruples in any 5-subset; incidence limits for a zero pair
  (`Disproof/QuintupleGraphBounds`, `QuintupleIncidence`, `FiveMarkBoardBound`, `RegularFourLinks`,
  `ZeroPairIncidence`); real-place and small-prime unit constraints (`Septuple/RealPlace`, `LocalUnits`).
- **Reductions to smaller problems** (a solution of the smaller problem gives the official 7-tuple): reflection
  families (`refl/ReflectionProofs#regularSeven_proof`, `signedSeven_proof`, …), the degenerate `{a,-1/a}` sector
  (`Septuple/DegenerateT`, `ProblemR`, `ZeroOrbit`), common regular fifths (`Septuple/RegularFifth`).
- **C = 0 configurations**: 25 + 396 superpositions of regular quadruples/quintuples, Piezas boards, DKMS stars and
  reflections for which the defining equations force all 21 squares (`Septuple/C0Census`, `C0Reflected`,
  `refl/Exceptional*`) — any rational point on these loci is a septuple.
- **Exclusions**: 2-adic impossibility of reflected Piezas/DKMS marks (`Disproof/Dyadic`); 10 four-mark
  configurations empty in characteristic 0 (`Septuple/FourEmpty`); a fully formal 2-isogeny descent showing
  `Y^2 = X^3+73X^2+1848X+17424` has only `X ∈ {0,-24,-33}`, which kills a pattern occurring in 236 five-mark
  configurations (`Disproof/Elliptic66Descent`); 7,892 five-mark configurations pruned by Lean lemmas
  (`regconf/five_mark_pruned.tsv`).

- **Final round** (`lean/Disproof/ProgressionShapes`, `FunctionFieldAnchors`, `RealTranslation`,
  `funcfield/*.lean`): each of the 21 five-element subsets of a septuple forces two distinct arithmetic progressions
  taking square values at its positions (`pentad_two`, unconditional); with the González-Jiménez–Xarles
  classification as an explicit hypothesis, 32,699 affine position classes are excluded and windows of length
  10 / 15 / 23 hold at most 4 / 5 / 6 septuple entries (`short_windows`). Over `K(t)`: one constant entry forces
  even degree of every moving entry, two constant entries force degree divisible by 4. The known `Q(i)` septuple
  families do not descend to `Q`; an explicit sextuple over `Q(i)(t)` (Klein) is certified.

## Computational (not formalized)

Searches (all negative): 15 double-Piezas curves and 36 mirror configurations to projection height `10^6`;
342 locally soluble four-mark configurations (2,331 of 3,573 factor occurrences excluded at all heights via
rank-0 quotients, Prym/Chabauty, norm forms; the rest sieved to `H ≤ 10^6`); RegularSeven sieve over
`4.6·10^14` parameter pairs; five-mark census (23,372 C=0 orbits) with modular triage and exact solving of the
shortlist. About 60 tuples satisfying all 21 conditions were found — all degenerate (a zero entry or repeated
values). Later rounds: the three most populated two-dimensional near-septuple types (26/47/52) lie on surfaces of
general type, closing curves of genus 113–273 (`refl/REPORT.md`); pricing of all 54 near-septuple types gives no
non-negative septuple exponent (`regconf/REPORT.md` §14); function-field searches over `F_p(t)` found no septuple
family of low degree (`funcfield/REPORT.md`); a 2-descent census of 76,857 sextuples (`sextext/REPORT.md`) found
no new rank-1 case for Chabauty and suggests an unproved pattern: minimal 2-Selmer bound = 1 + [not regular] +
number of rational extensions. Rank/genus/Chabauty inputs come from PARI/GP, Singular and python-flint and are labelled as such.

## Reproducing

Lean: Lean 4.33.1 + Mathlib via the pinned formal-conjectures checkout (commit `9097e2f90e66`). Build its
`FormalConjectures.Wikipedia.DiophantineTuple` module once, then

```sh
FC=/path/to/formal-conjectures lean/check.sh lean/Disproof/Elliptic66Descent.lean
```

`check.sh` builds local imports and prints the axioms of every declared theorem. Python scripts expect sympy,
gmpy2, cypari2 and python-flint. Large per-configuration batch data was omitted; the ledgers
(`refl/exceptional_loci.tsv`, `refl/four_pool_*.tsv`, `regconf/five_mark_*.tsv`) are included.

## Caveats

Much of the background (zero-pair reductions, near-septuple banks, many exclusions) overlaps the
[rStation](https://rstation.ai/problems/diophantine_septuple) AI-paper corpus and the human literature; see
`panel/redteam.md` for the overlap review and corrections. Reports were written by agents and contain claims of
varying certainty — trust the Lean files, check the rest.
