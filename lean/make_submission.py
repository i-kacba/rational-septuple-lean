#!/usr/bin/env python3
"""Write a candidate proof file for the official target DiophantineTuple.rational_7_tuple.

Usage:
  python3 make_submission.py X1 X2 ... X7 [--out FILE]
  python3 make_submission.py X1 ... Xn --test [--out FILE]   (n != 7: same proof shape, test theorem)

Each X is an exact rational `p/q` or an integer `p` (a leading minus sign is allowed). The script
checks in exact arithmetic that the entries are distinct and nonzero and that every x_i x_j + 1
is the square of a rational; it refuses to write a file otherwise.

For n = 7 the output follows the rules of open-math-agents/tools/check.sh and tools/lint.py: the
first line is the catalogue import, there is exactly one
`theorem OMA.solution : type_of% @DiophantineTuple.rational_7_tuple := by ...`, no double-quote
character, no sorry / native_decide / `decide := true`, and only an allowed `set_option ... in`.
The default output path is ROOT/lean/submission/proofs/DiophantineTuple.rational_7_tuple.lean,
so `tools/lint.py proofs/DiophantineTuple.rational_7_tuple.lean <catalog>` can be run from
ROOT/lean/submission. With --test the theorem is `OMA.test_tuple` with the statement written out
for n entries (for compiling with ROOT/lean/check.sh; not a submission).

Proof shape: the 21 (resp. n(n-1)/2) squares are proved first, each by an explicit witness
`⟨w, by norm_num⟩`; then `refine ⟨{x1, ..., xn}, ⟨?_, ?_⟩, ?_⟩`, nonzero entries by `norm_num`, the
pair goals after `rcases` on both memberships by those facts (reversed pairs through commutativity),
and the cardinality by `Finset.card_insert_of_notMem` with `norm_num` side goals.
"""
import argparse
import math
import os
import sys
from fractions import Fraction

TARGET = "DiophantineTuple.rational_7_tuple"
IMPORT = "import FormalConjectures.Wikipedia.DiophantineTuple"
HEARTBEATS = 4000000


def parse(tok):
    try:
        return Fraction(tok)
    except (ValueError, ZeroDivisionError):
        sys.exit(f"not an exact rational: {tok}")


def rational_sqrt(q):
    """The nonnegative rational square root of q, or None."""
    if q < 0:
        return None
    n, d = q.numerator, q.denominator
    rn, rd = math.isqrt(n), math.isqrt(d)
    if rn * rn == n and rd * rd == d:
        return Fraction(rn, rd)
    return None


def lean_q(x):
    """A rational literal; parenthesized and typed so that it elaborates in ℚ."""
    if x.denominator == 1:
        return f"({x.numerator} : ℚ)"
    return f"({x.numerator} / {x.denominator} : ℚ)"


def stub_comments():
    """The header comments of the stub written by the OMA setup (Problem / Upstream / Credit)."""
    here = os.path.dirname(os.path.abspath(__file__))
    stub = os.path.join(here, "..", "..", "open-math-agents", "proofs", f"{TARGET}.lean")
    try:
        with open(stub, encoding="utf-8") as fh:
            lines = fh.read().splitlines()
    except OSError:
        return []
    out = []
    for line in lines[1:]:
        if line.startswith("theorem"):
            break
        if line.startswith("--") and "sorry" not in line and '"' not in line:
            out.append(line)
    return out


def build(xs, test, unchecked=False):
    n = len(xs)
    if len(set(xs)) != n:
        sys.exit("entries are not distinct")
    if any(x == 0 for x in xs):
        sys.exit("an entry is zero")
    roots = {}
    for i in range(n):
        for j in range(i + 1, n):
            w = rational_sqrt(xs[i] * xs[j] + 1)
            if w is None and unchecked:
                w = Fraction(1)
            elif w is None:
                sys.exit(f"x{i + 1} * x{j + 1} + 1 = {xs[i] * xs[j] + 1} is not a rational square")
            roots[(i, j)] = roots[(j, i)] = w
    elems = ", ".join(lean_q(x) for x in xs)
    alts = " | ".join(["rfl"] * n)
    lines = [IMPORT, ""]
    if test:
        lines += [
            f"-- Test of the submission shape for a {n}-element tuple (not a submission).",
            f"set_option maxHeartbeats {HEARTBEATS} in",
            "theorem OMA.test_tuple :",
            f"    ∃ t : Finset ℚ, DiophantineTuple.IsRationalDiophantineTuple t ∧ t.card = {n} := by",
        ]
    else:
        lines += stub_comments() + [
            "-- A rational Diophantine 7-tuple with explicit square roots of all 21 products plus one.",
            f"set_option maxHeartbeats {HEARTBEATS} in",
            f"theorem OMA.solution : type_of% @{TARGET} := by",
        ]
    lines += [f"  have hs : ∀ a b : ℚ, IsSquare (a * b + 1) → IsSquare (b * a + 1) := fun a b h => by",
              "    rwa [mul_comm]"]
    for i in range(n):
        for j in range(i + 1, n):
            lines.append(f"  have h{i + 1}_{j + 1} : IsSquare ({lean_q(xs[i])} * {lean_q(xs[j])} + 1) :=")
            lines.append(f"    ⟨{lean_q(roots[(i, j)])}, by norm_num⟩")
    lines += [
        f"  refine ⟨{{{elems}}}, ⟨?_, ?_⟩, ?_⟩",
        "  · intro x hx",
        "    simp only [Finset.mem_insert, Finset.mem_singleton] at hx",
        f"    rcases hx with {alts} <;> norm_num",
        "  · intro x hx y hy hxy",
        "    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy",
        f"    rcases hx with {alts} <;> rcases hy with {alts}",
    ]
    for i in range(n):
        for j in range(n):
            if i == j:
                lines.append("    · exact absurd rfl hxy")
            elif i < j:
                lines.append(f"    · exact h{i + 1}_{j + 1}")
            else:
                lines.append(f"    · exact hs _ _ h{j + 1}_{i + 1}")
    rewrites = ", ".join(["Finset.card_insert_of_notMem (by norm_num)"] * (n - 1) + ["Finset.card_singleton"])
    lines += [f"  · rw [{rewrites}]", ""]
    text = "\n".join(lines)
    assert '"' not in text
    return text


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("xs", nargs="+")
    ap.add_argument("--out")
    ap.add_argument("--test", action="store_true", help="test theorem for any n (not a submission)")
    ap.add_argument("--unchecked", action="store_true",
                    help="skip the square checks (static lint tests of the format only; the file will not compile)")
    a = ap.parse_args()
    xs = [parse(t) for t in a.xs]
    if not a.test and len(xs) != 7:
        sys.exit("the official target needs exactly 7 entries (use --test for other sizes)")
    text = build(xs, a.test, a.unchecked)
    here = os.path.dirname(os.path.abspath(__file__))
    out = a.out or os.path.join(here, "submission", "proofs",
                                "OMA_test_tuple.lean" if a.test else f"{TARGET}.lean")
    os.makedirs(os.path.dirname(os.path.abspath(out)), exist_ok=True)
    with open(out, "w", encoding="utf-8") as fh:
        fh.write(text)
    print(out)


if __name__ == "__main__":
    main()
