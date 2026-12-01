from exceptional_four_local import *
from superpositions import transform,permutations_to_seed
from math import prod
def run():
    unknown={tuple(map(int,l.split(','))) for l in json.loads(Path('four_local_cert_2.json').read_text())};allr=readall()
    left=[r for r in allr if tuple(r) not in unknown];out={}
    for l in Path('exceptional_four_127.dat').read_text().splitlines():
        p,*v=list(map(int,l.split()));x=v[:7];blocks=set(v[7:]);g=graph5([ALL_MARKS[i][1] for i in blocks if i>=595]);heads=[('D',j,tuple(sorted(e))) for _,e,j in dkms_triples(g)]
        for m in GROUPS['P']:
            if set(m[2])<=g[m[1]] and not pieces(x,m[3])%p and prod(x[i] for pair in m[3] for i in pair)%p!=1:heads.append(m)
        found=blocks|{IDS[h] for h in heads}
        for h in heads:
            for perm in perms(h):
                ids={IDS[transform(ALL_MARKS[j],perm)] for j in found}
                for r in left:
                    key=','.join(map(str,r))
                    if not set(r)<=ids or key in out:continue
                    y=[x[perm.index(i)] for i in range(7)];rank=rank_mod(p,jacobian(y,[ALL_MARKS[i] for i in r]));out[key]=[p,y,rank]
    print(len(out),out);Path('four_unseen_modular.json').write_text(json.dumps(out))
def readall():return [r['key'] for f in ('exceptional_four_local.json','exceptional_multi_local.json') for r in json.loads(Path(f).read_text()) if r['C']==0]
perms=permutations_to_seed
if __name__=='__main__':run()
