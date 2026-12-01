"""Factor the two individual square conditions over the fixed round-eight plane curves."""
from four_factored_resultant import irreducible_factors
import json
from flint import fmpz_mpoly, fmpz_mpoly_ctx
from four_mark_priority import ROOT,census,tsv

D=ROOT/'disproof'
R=fmpz_mpoly_ctx.get(('k','r'))
k,r=R.gens()
def cover(f,num,den,variable):
    d=int(f.degrees()[variable])
    coeff=[R.constant(0) for _ in range(d+1)]
    for (i,j),c in f.to_dict().items():
        if variable==0: coeff[i]+=c*r**j
        else: coeff[j]+=c*k**i
    g=sum(c*num**i*den**(d-i) for i,c in enumerate(coeff))
    ds=sorted(int(h.degrees()[variable]) for h,e in irreducible_factors(g) if h.degrees()[variable]>0 for _ in range(e))
    assert ds in ([d,d],[2*d]),ds
    return ds

def main():
    keys={r['row'] for r in tsv(D/'four_mark_singleton_orbits.tsv')}
    assert len(keys)==48
    _,models,_,genera=census();cache={};out={}
    jobs=[]
    for row in tsv(D/'four_mark_priority.tsv'):
        key=row['row']
        if key not in keys:continue
        tag=row['open_factor_ids']
        chart,_,fs=next(m for m in models[key] if m[1]==row['model'])
        form=fs[tag]; genus=row['known_genera']
        jobs.append((int(genus) if genus.isdecimal() else 2000, key,tag,chart,form))
    for _,key,tag,chart,form in sorted(jobs):
        if (tag,chart) not in cache:
            f=fmpz_mpoly(form.replace('U','k'),R)
            if chart=='P':
                # a²=1+(r²-1)k and b²=1+(2r-1)/((r-1)² k).
                a=cover(f,k*k-1,r*r-1,0)
                b=cover(f,2*r-1,(r-1)**2*(k*k-1),0)
            elif chart=='V':
                a=cover(f,k*k,1,0);b=cover(f,r*r,1,1)
            else:
                a=cover(f,k*k,1,0);b=None
            cache[tag,chart]=[a,b]
        out[key]=dict(tag=tag,chart=chart,degrees=cache[tag,chart])
        print(key,chart,cache[tag,chart],flush=True)
    (D/'four_mark_singleton_squares.json').write_text(json.dumps(out,indent=1)+'\n')

if __name__=='__main__': main()

