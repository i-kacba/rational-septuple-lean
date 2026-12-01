import sys; sys.argv=['x']
exec(open('lean/c0_work/check_c0.py').read().split('# gaussian elimination')[0])
def span_ok(sel):
    basis={}
    for m,tag in rows:
        if not sel(tag): continue
        while m:
            t=m.bit_length()-1
            if t in basis: m^=basis[t]
            else: basis[t]=m; break
    def ins(h):
        m=1<<h
        while m:
            t=m.bit_length()-1
            if t not in basis: return False
            m^=basis[t]
        return True
    return len(basis), [E[h] for h in range(21) if not ins(h)]
variants={
 'all':lambda t:True,
 'no induced R4':lambda t:':R4' not in t,
 'no fifth-fifth singletons':lambda t:not (t.endswith('single12') or t.endswith('single03')),
 'no induced R4, no fifth-fifth':lambda t:':R4' not in t and not (t.endswith('single12') or t.endswith('single03')),
 'only R5 rows + matched singletons':lambda t:(':R5' in t or t.startswith('X')) or t.endswith('single34') or t.endswith('single56') or t.endswith('single24'),
 'only R5 rows':lambda t:(':R5' in t or t.startswith('X')),
}
for k,v in variants.items(): print(k, span_ok(v))
