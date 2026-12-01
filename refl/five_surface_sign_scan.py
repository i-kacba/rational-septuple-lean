"""Collect Hensel witnesses for sign-separated components using labelled residue cliques."""
import json
import subprocess
import sys
from collections import defaultdict
from itertools import combinations as choose,permutations
from pathlib import Path
from flint import nmod_mat as Mat
from five_surface_signs import inputs,signature,gradient,EDGES

def relations(bs):
    globalbase={};deps=[];off=0
    for b in bs:
        single={}
        for mask,_ in inputs([0]*7,[b]):
            local=mask
            while local and local.bit_length() in single:local^=single[local.bit_length()]
            if local:
                single[local.bit_length()]=local; m=mask; v=1<<off
                while m and m.bit_length() in globalbase:
                    n,u=globalbase[m.bit_length()]; m^=n; v^=u
                if m:globalbase[m.bit_length()]=(m,v)
                else:deps.append(v)
            off+=1
    return [[i for i in range(off) if x>>i&1] for x in deps]

def fast(x,bs,deps,p):
    W=list(inputs(x,bs));q=[1+x[i]*x[j] for i,j in EDGES];tag=''
    for ix in deps:
        powers=[0]*21;num=1
        for k in ix:
            m,w=W[k];num=num*w%p
            for i in range(21):powers[i]+=(m>>i)&1
        den=pow(2,len(ix),p)
        for v,h in zip(q,powers):den=den*pow(v,h//2,p)%p
        assert den and (num==den or (num+den)%p==0);tag+=('+' if num==den else '-')
    return tag

def main():
    lookup=defaultdict(list);rows={k:[b for _,b in row] for k,row in json.loads(Path('five_surface_rows.json').read_text()).items()}
    marks=[*choose(range(7),4),*choose(range(7),5)];ids={b:i+560 for i,b in enumerate(marks)};checks={k:relations(bs) for k,bs in rows.items()}
    for k,bs in rows.items():
        for I in permutations(range(7)):lookup[tuple(sorted(ids[tuple(sorted(I[i] for i in b))] for b in bs))].append((k,I))
    found=defaultdict(dict);seen=defaultdict(int)
    with subprocess.Popen(['./five_surface_mod',sys.argv[1]],stdout=subprocess.PIPE,text=True) as job:
        for line in job.stdout:
            p,*rest=map(int,line.split());x=rest[:7]
            for group in choose(rest[7:],5):
                for k,I in lookup.get(group,()):
                    if len(found[k])==2**len(checks[k]) or seen[k,p]>=400:continue
                    bs=rows[k];v=[x[i] for i in I];seen[k,p]+=1
                    for sign in (-1,1):
                        xx=[sign*t%p for t in v];tag=fast(xx,bs,checks[k],p)
                        if tag in found[k] or Mat([gradient(xx,b) for b in bs],p).rank()!=5:continue
                        full=signature(xx,bs,p);found[k][tag]=full
                        assert list(found[k].values()).count(full)==1
                        print(json.dumps(dict(row=k,tag=full,compact=tag,p=p,x=xx)),flush=True)
        assert job.wait()==0

if __name__=='__main__':main()
