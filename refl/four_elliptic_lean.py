"""Generate concrete polynomial certificates for the weighted Piezas quotient and its elliptic map."""
from four_height import *
from math import lcm
def horner(coeff,x):
    if not coeff:return '0'
    z=coeff[-1]
    for s in reversed(coeff[:-1]):z=f'({z} * {x} + {s})'
    return z
def emit(name,f):
    data=f.to_dict();d=max(i for i,j in data);groups=[]
    for i in range(d+1):
        cs={int(j):str(c) for (a,j),c in data.items() if a==i}
        groups.append(horner([cs.get(j,'0') for j in range(max(cs,default=0)+1)],'r'))
    return f'def {name} (u r : ℚ) : ℚ :=\n  '+horner(groups,'u')+'\n'
def main():
    key='a14f69d834d85649';f=fmpq_mpoly(json.loads(Path('four_quotient.json').read_text())[key]['F'],R);u,r=R.gens();j=json.loads(Path('four_elliptic.json').read_text());N=fmpq_mpoly(j['N'],R);D=fmpq_mpoly(j['D'],R)
    m=lcm(*(int(c.denominator) for z in (N,D) for c in z.to_dict().values()));N*=m;D*=m
    v=2*r-1;w=r+1;L=2*w*w*N**3-3*v*w*N*D**2-2*v*(v-w)*D**3;co=L//f;assert L==co*f
    # In the reciprocal substitution, t = p*k*(r-1)^2, and t*u = t*k+(2r-1).
    orig=fmpq_mpoly(next(s for d,s in load_rows()['0,565,605,607']['factors'] if tag(s)==key),R)
    t=(r*r-1)*(r-1)**2*u;v0=u*t+(2*r-1)
    cleared=sum(c*v0**i*t**(3-i)*r**j for (i,j),c in f.to_dict().items());co2=cleared//orig;assert cleared==co2*orig
    src=['import Mathlib','namespace FourEllipticMap','set_option maxHeartbeats 0']
    src.extend(emit(name,z) for name,z in [('plane',orig),('cubic',f),('numer',N),('denom',D),('cofactor',co),('reciprocalFactor',co2)])
    coeff=[R.from_dict({(0,j):c for (h,j),c in f.to_dict().items() if h==i}) for i in range(4)]
    src.extend(emit('c'+str(i),z) for i,z in enumerate(coeff))
    src.append("""def homog (u t r : ℚ) : ℚ := c0 0 r*t^3+c1 0 r*u*t^2+c2 0 r*u^2*t+c3 0 r*u^3

theorem homogenize (u t r : ℚ) : t^3*cubic u r=homog (u*t) t r := by
  dsimp only [cubic,homog,c0,c1,c2,c3]; ring

theorem from_plane (k r : ℚ) (hp : plane k r=0)
    (ht : (r*r-1)*(r-1)^2*k≠0) :
    let t := (r*r-1)*(r-1)^2*k
    cubic ((k*t+(2*r-1))/t) r=0 := by
  let t := (r*r-1)*(r-1)^2*k
  let b := k*t+(2*r-1)
  change cubic (b/t) r=0
  have E : homog b t r=plane k r*reciprocalFactor k r := by
    dsimp only [b,t,homog,c0,c1,c2,c3,plane,reciprocalFactor];ring
  have H := homogenize (b/t) t r
  rw [div_mul_cancel₀ _ ht,E,hp,zero_mul] at H
  exact (mul_eq_zero.mp H).resolve_left (pow_ne_zero _ ht)
""")
    src.append('''theorem cleared_map (u r : ℚ) :
  2*(r+1)^2*(numer u r)^3 - 3*(2*r-1)*(r+1)*(numer u r)*(denom u r)^2 -
  2*(2*r-1)*(r-2)*(denom u r)^3 = cubic u r * cofactor u r := by
  dsimp only [numer,denom,cubic,cofactor]
  ring

theorem on_cubic (u r : ℚ) (hc : cubic u r=0) :
  2*(r+1)^2*(numer u r)^3 - 3*(2*r-1)*(r+1)*(numer u r)*(denom u r)^2 -
  2*(2*r-1)*(r-2)*(denom u r)^3 = 0 := by rw [cleared_map,hc,zero_mul]

end FourEllipticMap''')
    Path('FourEllipticMap.lean').write_text('\n\n'.join(src)+'\n')
if __name__=='__main__':main()
