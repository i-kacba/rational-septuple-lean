"""Galois-orbit degree structure of the large five-mark rows via regconf's signed-mirror-560 chart.

Reuses five_mark_priority: anchored_model(key) + resultant_hints() give the univariate eliminant whose
irreducible factors are the Galois orbits of the projection (each fibre then has 1 or more points over the
root field). We print factor degrees and multiplicities only (no fibre solving).
Run from numfield/: ../venv/bin/python -I big_rows_eliminant.py KEY [KEY ...]
"""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
for p in ("regconf", "refl", "disproof", "refl/.four-python"):
    sys.path.insert(0, str(ROOT / p))

from five_mark_priority import anchored_model, check_signed_chart, resultant_hints, fmpq_poly  # noqa: E402

check_signed_chart()
for arg in sys.argv[1:]:
    key = tuple(int(x) for x in arg.split(","))
    ctx, polys, poles, guards = anchored_model(key)
    augmented, eliminant = resultant_hints(ctx, polys, poles, guards)
    cf = eliminant.to_dict()
    g = fmpq_poly([cf.get((0, 0, i), 0) for i in range(eliminant.degrees()[-1] + 1)])
    fac = sorted(((f.degree(), m) for f, m in g.factor()[1]), reverse=True)
    print("KEY", arg, "chart", ctx.names(), "eliminant degree", g.degree(), "factor (degree, mult):", fac, flush=True)
