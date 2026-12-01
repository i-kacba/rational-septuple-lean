"""Find ordinary smooth modular controls on the four unsettled C=0 six-block rows."""
from itertools import combinations

ROWS = {
    34220033: ('abcd abfg acfg adef adeg bcde', 'adefgbc'),
    34220040: ('abef abfg aceg adeg bcde bcdf', 'aegcdbf'),
    34228228: ('abfg acef aceg adeg bcde bcdf', 'aegcdbf'),
    34478080: ('abeg abfg acdg adef bcdg bcef', 'cdgabef'),
}


def rank_mod(p, rows):
    rows=[[(t % p) for t in row] for row in rows]
    rank=0
    for idx in range(len(rows[0])):
        pivot=next((j for j in range(rank,len(rows)) if rows[j][idx]),None)
        if pivot is None:
            continue
        rows[rank],rows[pivot]=rows[pivot],rows[rank]
        inv=pow(rows[rank][idx],-1,p)
        for j in range(rank+1,len(rows)):
            scale=rows[j][idx]*inv
            rows[j]=[(l-scale*r)%p for l,r in zip(rows[j],rows[rank])]
        rank+=1
        if rank==len(rows):
            break
    return rank


def r4(a,b,c,d):
    return (a+b-c-d)**2-4*(1+a*b)*(1+c*d)


def jac(row, values):
    out=[0]*7
    i,j,k,l=row
    a,b,c,d=(values[index] for index in row)
    delta=a+b-c-d
    out[i]=2*delta-4*b*(1+c*d)
    out[j]=2*delta-4*a*(1+c*d)
    out[k]=-2*delta-4*d*(1+a*b)
    out[l]=-2*delta-4*c*(1+a*b)
    return out


def find(p, spec):
    blocks, ordering=spec
    rank_abc={c:i for i,c in enumerate(ordering)}
    blocks=[tuple(sorted(rank_abc[c] for c in key)) for key in blocks.split()]
    complete=[[b for b in blocks if b[-1]==i] for i in range(7)]
    sqrt={i*i%p:i for i in range(1,(p+1)//2)}
    compatible={i:{j for j in range(1,p) if j!=i and (1+i*j)%p in sqrt}
                for i in range(1,p)}

    def visit(values, pool):
        i=len(values)
        if i==7:
            return values if rank_mod(p,[jac(row, values) for row in blocks])==6 else None
        closed=complete[i]
        if closed:
            a,b,c=(values[j] for j in closed[0][:-1])
            r=sqrt[(1+a*b)%p]*sqrt[(1+a*c)%p]*sqrt[(1+b*c)%p]
            middle=a+b+c+2*a*b*c
            choices=pool & {(middle-2*r)%p,(middle+2*r)%p}
        else:
            choices=pool
        for item in choices:
            new_values=(*values,item)
            if any(r4(*(new_values[i] for i in row))%p for row in closed[1:]):
                continue
            ret=visit(new_values,pool&compatible[item])
            if ret is not None:
                return ret
        return None

    v=visit((),set(range(1,p)))
    if v is None:
        return None
    return tuple(v[rank_abc[c]] for c in 'abcdefg')


if __name__ == '__main__':
    for id_,row in ROWS.items():
        for p in (79,83,89,97,101,103,107,109,113,127,131,137,139,149):
            values=find(p,row)
            if values is not None:
                print(id_,p,values,flush=True)
                break
        else:
            print(id_,'no sample in the tested primes',flush=True)
