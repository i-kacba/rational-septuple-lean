"""Exact plane factors and ordinate equations for the last two local-status rows."""
from four_height import EXCLUDED,tag
from four_piezas_plane import make,make_chart
import json
from pathlib import Path

def main():
    _,X,D=make_chart()
    for ky in ["0,564,601,606","0,565,586,606"]:
        k=tuple(map(int,ky.split(",")));ch,n,d,fs=make(k,X,D)
        out=[]
        for a in fs[0]:
            for b in fs[1]:
                r=a.resultant(b,"h")
                assert r
                for f,e in r.factor()[1]:
                    if str(f) in EXCLUDED:continue
                    out.append(dict(id=tag(str(f)),F=str(f),A=str(a),B=str(b)))
                    print(ky,tag(str(f)),f.degrees(),flush=True)
        Path("four_last_"+ky+".json").write_text(json.dumps(out))

if __name__=="__main__":main()
