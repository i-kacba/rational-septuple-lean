"""Minimal positive-nominal-dimension four marks with at least two Piezas/DKMS marks."""
from exceptional_marks import *
from superpositions import inspect,transform,permutations_to_seed
def primary(m):
    r4,r5,_,_=atom(m);eq={IDS[('5',b)] for b in r5}
    if m[0]=='P':eq.add(IDS[m])
    else:eq.update(IDS[('4',b)] for b in r4)
    return sum(1<<i for i in eq)
def main():
    marks=[m for m in ALL_MARKS if m[0] in ('P','D','4','5')];eq={m:primary(m) for m in marks};rows={};reasons=Counter()
    def rec(row,bits,nxt):
        need=4-len(row)
        if not need:
            uc=cost(row)
            if uc>1 or min(cost(s) for s in combinations(row,3))<=uc:return
            info=inspect(row)
            if isinstance(info,str):reasons[info]+=1;return
            assert info[0]>=1
            k=canon(row);rows[k]=[uc,info[0]];return
        for j in range(nxt,len(marks)):
            m=marks[j]
            if len(row)==1 and m[0] not in ('P','D'):continue
            B=bits|eq[m]
            if B==bits or B.bit_count()>7-need:continue
            rec((*row,m),B,j+1)
    for k in ('P','D'):
        first=GROUPS[k][0];rec((first,),eq[first],marks.index(first)+1)
    print(Counter((tuple(ALL_MARKS[i][0] for i in k),*v) for k,v in rows.items()));print('ordinary filters',reasons)
    Path('exceptional_multi_rows.json').write_text(json.dumps([[k,*v] for k,v in sorted(rows.items())]))
if __name__=='__main__':main()
