"""Exact maps from three four-mark components to the rank-zero Prym cover.

Option --lean regenerates the packed polynomial identities checked by lean/check.sh.
The remaining PARI gcds use the singular input planes, including the base loci of the maps.
"""
import argparse
from flint import fmpz_mpoly as poly, fmpz_mpoly_ctx as ctx
from four_mark_factors import ROOT, images, load, Pari
RING=ctx.get(('r','k'))

def lean_coeffs(f):
    a,b=map(int,f.degrees())
    return '['+',\n  '.join('['+','.join(str(f[i,j]) for i in range(a+1)).rstrip(',')+']' for j in range(b+1))+']'

def verify():
    models=images(); data=load(ROOT/'disproof/four_mark_598.json')
    par=Pari();par.default('nbthreads',1);par.allocatemem(128<<20,512<<20,silent=True)
    rr,kk=map(par,('r','k'));certificates=[]
    for tag,rec in data.items():
        assert models[tag][1]==5
        F=poly(models[tag][0],RING)
        X,Y,Z,U,V=(poly(rec[j],RING) for j in ('X','Y','Z','U','V'))
        identities=(U**2-(X+Y)**2-4*(Y+Z)*Z,U*V-X*Z+2*Y**2+3*Y*Z+2*Z**2,
                    V**2-4*(X+Y)**2-4*X*Z-12*Y*Z-9*Z**2)
        qs=[divmod(v,F) for v in identities];assert not any(rem for q,rem in qs)
        certificates.append([F,X,Y,Z,U,V,*[q for q,rem in qs]])
        FF=par(str(F))
        for a,b,c in ((0,1,0),(2,-1,0),(0,-1,1),(1,-1,1)):
            eq=[par(str(f)) for f in (a*Y-b*X,b*Z-c*Y,c*X-a*Z) if f]
            g=par.gcd([par.polresultant(FF,f,kk) for f in eq])
            roots=list(map(str,par.nfroots(None,g)))
            print(tag,(a,b,c),roots,flush=True)
            assert g
            for value in set(roots) - {'-1','0','1/2','1'}:
                assert tag == 'c3249e79461916cc' and value == '2'
                fibre = FF.subst(rr,2)
                quintic = 5617*kk**5+16059*kk**4+8586*kk**3-5994*kk**2-6507*kk-1377
                assert fibre == 3*quintic**2 and not len(par.polrootsmod(quintic,5))
    return certificates

def render(certs):
    defs=[]
    for i,pols in enumerate(certs):
        defs.append('private def data'+str(i)+' : Fin 9 → Formula := ![\n'+',\n'.join('  poly '+lean_coeffs(f) for f in pols)+']')
    return '''import Disproof.MirrorPacking
import Disproof.DoublePiezas598

namespace FourMark598
open MirrorPacking
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def horner (x : Formula) (cs : List Formula) := cs.foldr (fun a z => a+x*z) 0
private def poly (cs : List (List ℤ)) := horner .y (cs.map (fun v => horner .x (v.map Formula.num)))

'''+ '\n\n'.join(defs)+'''

/-- The order of the three source tags is 6b911b0aa392c14f, c3249e79461916cc, d7b0c98b74392abf. -/
def data (i : Fin 3) : Fin 9 → Formula := ![data0,data1,data2] i

private def residual (v : Fin 9 → Formula) : Fin 3 → Formula := ![
  v 4^2-(v 1+v 2)^2-4*(v 2+v 3)*v 3-v 0*v 6,
  v 4*v 5-v 1*v 3+2*v 2^2+3*v 2*v 3+2*v 3^2-v 0*v 7,
  v 5^2-4*(v 1+v 2)^2-4*v 1*v 3-12*v 2*v 3-9*v 3^2-v 0*v 8]

theorem certificates : ∀ i j, certificate (residual (data i) j) (2^80) (2^4400) = true := by
  decide +kernel

theorem to_model (i : Fin 3) (r k : ℚ) (hf : ((data i) 0).val r k = 0) :
    let f := fun j => ((data i) j).val r k
    DoublePiezas598.Model (f 1) (f 2) (f 3) (f 4) (f 5) := by
  let f := fun j => ((data i) j).val r k
  have a := certify _ _ _ (certificates i 0) r k
  have b := certify _ _ _ (certificates i 1) r k
  have c := certify _ _ _ (certificates i 2) r k
  change f 4^2-(f 1+f 2)^2-4*(f 2+f 3)*f 3-f 0*f 6=0 at a
  change f 4*f 5-f 1*f 3+2*f 2^2+3*f 2*f 3+2*f 3^2-f 0*f 7=0 at b
  change f 5^2-4*(f 1+f 2)^2-4*f 1*f 3-12*f 2*f 3-9*f 3^2-f 0*f 8=0 at c
  change f 0=0 at hf
  unfold DoublePiezas598.Model DoublePiezas598.q1 DoublePiezas598.q2 DoublePiezas598.q3
  change f 4^2=_ ∧ f 4*f 5=_ ∧ f 5^2=_
  rw [hf] at a b c
  constructor
  · linear_combination a
  constructor
  · linear_combination b
  · linear_combination c

theorem to_boundary (hb : DoublePiezas598.BoundaryOnly) (i : Fin 3) (r k : ℚ)
    (hf : ((data i) 0).val r k = 0) :
    let f := fun j => ((data i) j).val r k
    DoublePiezas598.Boundary (f 1) (f 2) (f 3) := hb _ _ _ _ _ (to_model i r k hf)

end FourMark598
'''
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--lean',action='store_true');opt=parser.parse_args()
    certs=verify()
    if opt.lean:(ROOT/'lean/Disproof/FourMark598.lean').write_text(render(certs))
