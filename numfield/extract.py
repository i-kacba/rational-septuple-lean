"""Extract the algebraic (number-field) points of zero-dimensional C=0 five-mark mirror systems.

For a row key, rebuild the regconf mirror-chart system (t,a,b,c), saturate poles and guards,
compute the lex basis with Singular (same code path as regconf/five_mark_solve.py), factor the
eliminant in c and dump everything needed for field analysis to JSON.

Mirror chart: tau^2 = t, entries (tau, a/tau, (t-a)/((1+a)tau), b/tau, ..., c/tau, (t-c)/((1+c)tau)).
"""
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
for p in ("regconf", "refl", "disproof", "refl/.four-python"):
    sys.path.insert(0, str(ROOT / p))

from five_mark_solve import MIRROR, commands, singular, system  # noqa: E402
from flint import fmpq_mpoly, fmpq_poly  # noqa: E402


def lex_basis(key, budget):
    ctx, polys, poles, guards, _ = system(key)
    assert ctx == MIRROR, ctx
    status, out = singular(commands(ctx, polys, poles, guards, "std"), budget)
    basis = [l[7:] for l in out.splitlines() if l.startswith("@basis ")]
    info = {l.split()[0][1:]: l.split()[1] for l in out.splitlines()
            if l.startswith(("@dimension ", "@degree ", "@distinct "))}
    return status, info, basis


def main():
    key = tuple(int(x) for x in sys.argv[1].split(","))
    budget = int(sys.argv[2]) if len(sys.argv) > 2 else 600
    outdir = Path(sys.argv[3]) if len(sys.argv) > 3 else Path("rows")
    outdir.mkdir(exist_ok=True)
    status, info, basis = lex_basis(key, budget)
    rec = dict(key=key, status=status, info=info, basis=basis)
    if basis:
        ctx = MIRROR
        polys = [fmpq_mpoly(s, ctx) for s in basis]
        uni = [f for f in polys if all(d == 0 for d in f.degrees()[:3])]
        assert len(uni) == 1, len(uni)
        u = uni[0]
        cf = {ex[3]: c for ex, c in u.to_dict().items()}
        g = fmpq_poly([cf.get(i, 0) for i in range(max(cf) + 1)])
        rec["eliminant_degree"] = g.degree()
        rec["factors"] = [(str(f), m) for f, m in g.factor()[1]]
        # shape position: basis = {f(c), b - B(c), a - A(c), t - T(c)}
        rec["shape"] = len(polys) == 4 and all(sum(f.degrees()[:3]) <= 1 for f in polys if f is not u)
    (outdir / ("row_" + "_".join(map(str, key)) + ".json")).write_text(json.dumps(rec))
    print(key, status, info, "basis", len(basis), "eliminant", rec.get("eliminant_degree"),
          "factor degrees", sorted((int(fmpq_poly_degree(s)), m) for s, m in rec.get("factors", [])),
          "shape", rec.get("shape"), flush=True)


def fmpq_poly_degree(s):
    import re
    exps = [int(e) for e in re.findall(r"x\^(\d+)", s)]
    return max(exps) if exps else (1 if "x" in s else 0)


if __name__ == "__main__":
    main()
