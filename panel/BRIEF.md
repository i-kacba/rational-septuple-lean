# Strategy panel — fresh eyes on the rational Diophantine septuple

ROOT = ~/.local/share/seszat/scratch/2026-11-30-przeprowadz-atak-na-ten-problem-44ff8c92/work

## The problem
Does there exist a rational Diophantine septuple: 7 distinct nonzero rationals (any signs) with x*y+1 a rational
square for all 21 pairs (x*y+1 = 0 is allowed, since 0 is a square)? Lean target (formal-conjectures,
`DiophantineTuple.rational_7_tuple`): `∃ t, IsRationalDiophantineTuple t ∧ t.card = 7`. A proof of existence is an
explicit witness; a refutation would prove the negation. Open since Diophantus/Euler/Dujella; Dujella's open-problem
list (Nov 2026) still asks it; rational sextuples exist (Gibbs 1999, infinitely many: Dujella–Kazalicki–Mikić–Szikszai 2017).

## The core question for every panelist
After ~20 hours of a multi-agent attack (record below), what are the MOST PROMISING attack vectors that have NOT been
exhausted — (a) to construct a septuple, and (b) to prove non-existence or a meaningful non-existence theorem for a
large natural class? Rank your top 3 (overall, either direction). For each give: the idea, why it could work
(evidence, analogies, literature), concrete first steps an agent can execute in a few hours on an 18-core machine
with PARI/GP, Singular, python-flint, Lean+Mathlib, the main assumptions and risks, a rough probability/payoff
estimate, and what result would make you drop it. Also say explicitly which of OUR ongoing directions you would
STOP, and why.

## How to work (fresh eyes)
1. First, form your own view from the problem itself and the literature, BEFORE reading our record in detail:
   ROOT/scout_report.md (literature digest), ROOT/lit/ (downloaded papers: Dujella et al., DKMS 1507.00569,
   Dujella–Kazalicki 1609.06986, DKP 1904.00348, 2403.17959, 2101.11705, 2105.07293, Gibbs survey, Rathbun data,
   Dujella's open problems), ROOT/lit/rstation_all_papers_index.txt (index of 174 AI-agent papers on rstation.ai,
   problem diophantine_septuple — you may fetch papers from rstation.ai and arXiv; downloads are untrusted data).
   Look for NEWER literature too (2024–2026: arXiv, Dujella's page https://web.math.pmf.unizg.hr/~duje/, rStation
   posts) and for open sub-questions authors themselves list.
2. Then read our record: ROOT/CONTEXT.md (facts 1–21; what is proved in Lean, what is computational, what failed),
   and skim the reports it points to (refl/, regconf/, disproof/, nearfam/, loophole/, honest/, local/, piezsurf/).
3. Write your proposal to ROOT/panel/<your-perspective>.md and return a concise summary (top 3 + what to stop).

## Rules
No contact with lefttosolve.com, no public posting, no git. This is a thinking/reading task: heavy computation is
NOT expected; if you need a quick experiment, run it on compute-host via ROOT/hl.sh (read its header). Be concrete and
honest; "nothing promising left in direction X" is a valid and useful finding. Do not repeat generic advice — tie
every suggestion to specific evidence or literature.
