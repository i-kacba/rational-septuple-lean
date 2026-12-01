from exceptional_reflection import *
from superpositions_weak import grad_regular
def run():
    rows=json.loads(Path('exceptional_reflection_rows.json').read_text());lookup={tuple(t[:3]):t[3] for t in json.loads(Path('exceptional_reflection_lookup.json').read_text())}
    for l in Path('exceptional_mirror_211.dat').open():
        z=list(map(int,l.split()));p=z[0];x=z[1:8];ms=z[8:]
        for combo in combinations(ms,3):
            r=rows[lookup[combo]]
            if r['Cinc']>1 or str(p) in r['primes']:continue
            J=jacobian(x,(F,*(ALL_MARKS[i] for i in combo)))
            if rank_mod(p,J)==6:r['primes'][str(p)]=[x,combo]
    print('smooth odd',Counter((r['Cinc'],bool(r['primes'])) for r in rows if r['Cinc']<=1));print('all C0',[(r['key'],len(r['primes'])) for r in rows if r['Cinc']==0]);Path('exceptional_mirror_local.json').write_text(json.dumps(rows))
if __name__=='__main__':run()
