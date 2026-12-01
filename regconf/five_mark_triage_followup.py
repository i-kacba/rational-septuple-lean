"""Replay the exact redundancy and signed elimination on the modular shortlist."""
import json
import subprocess
import sys

from five_mark_solve import (ALL_MARKS, HERE, MIRROR, REFL, audit,
                            count_resultant_fibres, fmpq_mpoly_ctx,
                            guarded_board_equations, localize, normalized_regular,
                            rational_points, reflected, resultant_hints)
from five_mark_census import live_pruning
from five_mark_triage import read_triage
from exceptional_reflection import orbit


def entries(axis,u,v,w):
    one = axis.context().constant(1)
    return (axis*(1-axis),[1-axis,u-axis,axis*(1-u),v-axis,axis*(1-v),w-axis,axis*(1-w)],
            [one,one,u,one,v,one,w])


def check_signed_chart():
    ctx = fmpq_mpoly_ctx.get(("w","u","v","L"))
    w,u,v,axis = ctx.gens()
    scale,n,d = entries(axis,u,v,w)
    regular = normalized_regular(ALL_MARKS[560][1],scale,n,d)
    step = (u*u+axis+u*v-u)**2-4*u*u*v
    unit,residual = divmod(regular,step)
    assert not residual and unit and localize(unit,(axis,1-axis,u,v,w)).is_constant()


def anchored_model(key):
    assert key[:2]==(455,560)
    ctx = fmpq_mpoly_ctx.get(("w","u","y"))
    w,u,y = ctx.gens()
    axis = u*(1+2*y-y*y-u)
    scale,n,d = entries(axis,u,y*y,w)
    poles = (u,y,w,axis,1-axis)
    guards = tuple(g for g in guarded_board_equations(scale,n,d,set()) if not g.is_constant())
    polys = [localize(normalized_regular(ALL_MARKS[i][1],scale,n,d),poles+guards) for i in key[2:]]
    return ctx,polys,poles,guards


def anchored_solution(key):
    ctx,polys,poles,guards = anchored_model(key)
    augmented,eliminant = resultant_hints(ctx,polys,poles,guards)
    rational = []
    for w0,u0,y0 in rational_points(augmented,ctx):
        from flint import fmpq

        coords = tuple(fmpq(*q.as_integer_ratio()) for q in (w0,u0,y0))
        if not all(g(*coords) for g in (*poles,*guards)):
            continue
        L = u0*(1+2*y0-y0*y0-u0)
        rational.extend(audit(((1-L)/L,u0/L-1,y0*y0/L-1,w0/L-1),key,MIRROR))
    eliminant_degree = int(eliminant.degrees()[-1])
    print(key,"signed eliminant degree",eliminant_degree,"rational lifts",len(rational),flush=True)
    for hit in rational:
        if hit["septuple"]:
            print("SEPTUPLE",hit,flush=True)
            subprocess.run([sys.executable,str(HERE.parent/"lean"/"make_submission.py"),
                            *hit["values"],"--out",str(HERE/"FiveMarkSubmission.lean")],check=True)
            return {"status":"partial","rational":rational}
    counts = count_resultant_fibres(ctx,augmented,eliminant,poles,guards,45)
    info = {"status":"partial","rational":rational,"eliminant_degree":eliminant_degree}
    if counts is not None:
        degree,distinct = counts
        info.update(status="complete",dimension=0 if degree else -1,degree=int(2*degree),distinct=int(2*distinct))
    return info


def main():
    check_signed_chart()
    triage = read_triage()
    census = {tuple(r["key"]):r for r in json.loads((HERE/"five_mark_census.json").read_text())}
    archive = {tuple(r["key"]):r for r in json.loads((REFL/"exceptional_jet_rows.json").read_text())}
    coupled = (455,560,586,603,611),(455,560,586,608,611)
    solution = None
    print("The signed 560 chart and its inverse equation agree exactly",flush=True)
    with (HERE/"five_mark_exact_triage_followup.jsonl").open("w") as out:
        for category in ("all_primes_positive","mixed"):
            for key,entry in triage.items():
                if entry["triage_class"]!=category or key[0]!=455 or key in live_pruning():
                    continue
                terms = {}
                for i in key[1:]:
                    f = reflected(ALL_MARKS[i][1])
                    terms.setdefault(str(f/f.leading_coefficient()) if f else "0",i)
                if len(terms)==3:
                    rep = min(orbit(tuple(sorted(terms.values()))))
                    if not archive.get(rep,{}).get("smooth_boundary"):
                        continue
                    info = {"status":"partial","dimension_lower":1,"inherited_row":rep}
                    print(key,"reduces to archived curve",rep,flush=True)
                elif key in coupled:
                    if solution is None or solution["rational"]:
                        solution = anchored_solution(key)
                    else:
                        assert set(terms)=={
                            str(f/f.leading_coefficient()) for i in coupled[0][1:]
                            if (f:=reflected(ALL_MARKS[i][1]))}
                    info = {**solution,"chart":"signed-mirror-560"}
                else:
                    continue
                out.write(json.dumps({**census[key],**info})+"\n")
                out.flush()
                if any(hit["septuple"] for hit in info.get("rational",())):
                    return


if __name__=="__main__":
    main()
