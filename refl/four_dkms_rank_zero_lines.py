"""A rank-zero elliptic quotient excludes four DKMS projection equations."""
import json
from pathlib import Path

import sympy as sp
from cypari2 import Pari

from four_height import tag
from four_low_queue import ROOT, join
from four_pool_genus import forms


def main():
    U, r, v, u = sp.symbols('U r v u')
    D = (r*r*U-1)*(U-1)*(r*r*U-(r+1)**2)*(r+1)**2
    cases = (
        ('U*r^2 - r^2 - 2*r - 2', r+1, (r+1)**2/r**2),
        ('U*r^2 - r^2 - 1', -r, (r+1)/r),
        ('U*r^2 - 2*r^2 - 2*r - 1', (r+1)/r, r*(r+1)**2),
    )
    proofs = {}
    for form, t, scale in cases:
        f = sp.sympify(form.replace('^', '**'))
        value = sp.solve(f, U)[0]
        assert sp.cancel(value*D.subs(U, value) - 2*t*(t*t+1)*scale**2) == 0
        # Both U and D are nonzero squares on an ordinary lift, so X=2t
        # lies on Y²=X³+4X. The two affine torsion abscissas give t=0,1.
        exceptions = {x for c in (0, 1) for x in sp.solve(t-c, r)}
        poles = set(sp.solve(sp.denom(t), r))
        assert exceptions | poles <= {-1, 0, 1}
        proofs[tag(form)] = dict(form=form, t=str(t), square_multiplier=str(scale),
                                 exceptional_r=sorted(map(str, exceptions | poles)))
    native = v*u-v-u
    f = sp.sympify(cases[1][0].replace('^', '**'))
    assert sp.expand(native.subs({v: U, u: r*r*U}) - U*f) == 0
    native_form = 'k*r - k - r'
    proofs[tag(native_form)] = dict(form=native_form, native='v*u-v-u', reduces_to=tag(cases[1][0]))
    pari = Pari()
    E = pari.ellinit([0, 0, 0, 4, 0])
    rank, torsion = E.ellrank(), E.elltors()
    assert list(map(int, rank[:2])) == [0, 0] and int(torsion[0]) == 4
    points = [[0], [0, 0], [2, 4], [2, -4]]
    assert all(E.ellisoncurve(point) for point in points)
    matches = {}
    for path in Path('../regconf/four_mark_batch').glob('*/model.json'):
        model = json.loads(path.read_text())
        if model['chart'] not in ('dkms', 'dkms-ratio'):
            continue
        for polynomial in forms(model):
            form = str(polynomial)
            if model['chart'] == 'dkms-ratio':
                form = form.replace('k', 'U')
            ident = tag(form)
            if ident in proofs and proofs[ident]['form'] == form:
                matches.setdefault(path.parent.name, set()).add(ident)
    for path in ROOT.glob('*/dkms_model.json'):
        for ident, form in json.loads(path.read_text())['forms'].items():
            if ident in proofs and proofs[ident]['form'] == form:
                matches.setdefault(path.parent.name, set()).add(ident)
    dest=ROOT/'dkms_rank_zero_lines.json'
    result = dict(curve='Y^2=X^3+4X', rank=[0, 0], torsion_order=4, points=points,
                  factors=proofs, rows={k:sorted(v) for k,v in sorted(matches.items())})
    dest.write_text(json.dumps(result, indent=2))
    def publish(rows):
        for row in rows:
            if row['family'] != 'four marks':
                continue
            for ident in sorted(matches.get(row['key'], set())):
                proof = f'{ident}: rank-zero DKMS square-class quotient Y^2=X^3+4X: {dest}'
                previous = row['excluded_components'].split('; ')
                if proof not in previous:
                    row['excluded_components'] = '; '.join(filter(None, [*previous, proof]))
        return True
    join(publish)
    print('rank 0, four rational points;', len(proofs), 'projection equations on', len(matches), 'rows')


if __name__ == '__main__':
    main()
