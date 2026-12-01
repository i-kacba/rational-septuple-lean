# Panel synthesis (Dec 1, ~10:30 UTC)

Panel: arithmetic geometer (Claude), constructive/Dujella school (Codex), computational strategist (Claude),
literature + red team (Codex). Full texts: arithmetic_geometer.md, constructive.md, computational.md, redteam.md.

## Agreement
- Blind or deeper height searches on fixed curves/surfaces are dead: all 428 rational points found in boxes up to
  10^6 have height <= 11; expected septuples below height 10^6 in total ~0.01-0.3; RegularSeven-type loci only have
  tiny points. Stop: fixed-curve height extensions (regconf §8, refl four-mark), RegularSeven/SignedSeven fibres,
  reflsweep, fact-9 K3 residuals, zero-pair (loophole) search, family sextuple generation.
- The only route not capped by these numbers: a STRUCTURAL mechanism forcing the 21st condition. Best concrete
  targets: near-septuple surfaces where 20/21 hold automatically (nearfam atlas: 11 two-dimensional types, busiest
  26/47/52; Kodaira dimension unknown) and the S_3 surface through AS039 (two independent votes); price all 54 atlas
  types by growth exponents (non-negative septuple exponent or genus<=1/K3 closing condition = candidate).
- Function-field families (septuples over Q(t)/C(t), <= 2 fixed entries) are the clean "exceptional set" question.
- No global (local / Brauer–Manin) obstruction can exist: V7 has smooth rational points ({0} ∪ sextuple). Non-
  existence is provable only curve-by-curve or family-by-family (function-field rigidity) without Lang.

## Conflicts and resolution
- Per-curve Lean exclusions (geometer: stop) vs formalization policy: stop NEW per-curve formalization; keep Lean for
  constructions, any witness, and class-level theorems.
- Fixed-sextuple extension work (geometer: largely done by rStation — 14 proved, 308 ranks, 4388 descent census;
  computational + red team: keep, in height order, for the class "no septuple contains a sextuple below 10^4"):
  keep only the height-ordered class version, after checking rStation overlap.
- Breadth search in the 10^4-10^6 window (computational #1: complete elliptic extension sets of all triples below
  height 500-700, all signs, 3-/4-cliques; ~150-500 core-hours; P(septuple) ~1-8%): run a timed pilot (first 10% of
  triples) with the stated gate (>= 1.5x new sextuples over the known list) before scaling; scaling needs the owner's
  OK (it occupies compute-host for about a day).

## New observations to carry
- Every known positive-dimensional family of septuples needs sqrt(-1); CM by Q(i) on the quadruple variety's newform
  and on the Piezas K3 (computational test, 18 primes) — possible theorem: no such family over Q (geometer #3).
- Zero pairs suppress extension ~150x; none of 100 near-septuples has one.
- Arithmetic-progression classification (González-Jiménez–Xarles) excludes 32,699 quintuple-family position patterns;
  no 23-term AP contains a septuple (constructive #1; unformalized consequence of a published theorem).
- Red team corrections: rStation paper 77 v4 retracts H69; our rank-0 triple argument excludes two mutually
  compatible extensions only (positive-rank conclusion for triples inside quintuples stands).

## Assignments
- regconf (Codex): S_3 surface / AS039.
- refl (Codex): finish surface components with boxes <= 10^4 only, then atlas 2-D types 26/47/52 + growth-exponent
  pricing of all 54 types.
- new Codex agent: breadth-search pilot + red team's Paper 122 signed-root interpolation test + DKP last genus-2 case.
- disproof (Codex): after the current item, switch to class-level theorems (function-field <= 2 fixed entries with
  funcfield's results, sqrt(-1)/twist pattern, AP-classification consequence as a Lean reduction).
- Claude agents (funcfield, sextext, numfield) finish; their follow-ups go to Codex.
