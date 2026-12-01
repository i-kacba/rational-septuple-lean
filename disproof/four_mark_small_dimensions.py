"""Ordinary Frobenius dimensions on the small direct planes from the current combined ledger."""
import csv
from four_mark_factors import ROOT, images, load, integral, toric_factors, subset_sums, Pari, PariError, json
from sympy import primerange

def main():
    par=Pari(); par.default('nbthreads',1); par.allocatemem(48<<20,256<<20,silent=True)
    destination=ROOT/'disproof/four_mark_small_dimensions.json'
    memo={tag:(g,traces,dims) for _,tag,g,traces,dims in load(destination)} if destination.is_file() else {}
    cuts=load(ROOT/'disproof/four_mark_intersections.json')
    studied={rec['factor_id'] for records in cuts.values() for rec in records}
    refl=images(); out=[]
    with (ROOT/'refl/four_pool_factors.tsv').open() as f:
        rows=list(csv.DictReader(f,delimiter='\t'))
    for row in rows:
        key,tag=row['row'],row['factor_id']
        if row['plane_genus'] not in ('3','4'):continue
        if row['ordinary_rational_status']!='open' and tag not in memo and tag not in studied:continue
        g=int(row['plane_genus'])
        if tag in memo:
            assert memo[tag][0]==g
            out.append([key,tag,*memo[tag]]);continue
        src=next((x for x in row['sources'].split(' | ') if '../regconf/' in x and 'model.json#' in x),None)
        if src:
            path,index=src.rsplit('#',1); model=load(ROOT/'refl'/path)
            if model['chart']=='dkms' and g==3 and int(index)==6:continue
            form=model['factors'][int(index)]; names=model['variables']
        else:
            if tag in refl:
                form,known=refl[tag];assert known==g
            else:
                local=ROOT/'refl/four_low_batch'/key/'model.json'
                form=load(local)['forms'][tag]
            names=('k','r')
        f=par(form); u,v=map(par,names); possible=set(range(1,g)); witnesses=[]
        for prime in primerange(5,140):
            p=int(prime)
            if not (integral(par,f,u,v,p) or integral(par,f,v,u,p)):continue
            try: parts=toric_factors(par,f,u,v,p)
            except PariError as exc:
                if 'stack overflows' not in str(exc):raise
                continue
            if sum(parts)!=g:continue
            narrowed=possible&subset_sums(parts)
            if narrowed!=possible:witnesses.append([p,parts]);possible=narrowed
            if not possible:break
        memo[tag]=(g,witnesses,sorted(possible));out.append([key,tag,*memo[tag]])
        print(key,tag,g,witnesses,sorted(possible),flush=True)
    destination.write_text(json.dumps(out,indent=1)+'\n')

if __name__=='__main__':main()
