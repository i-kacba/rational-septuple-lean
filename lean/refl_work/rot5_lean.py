import json
d=json.load(open('rot5_forms.json'))
P8m='(f^8 - 2*f^7 + 4*f^5 + f^4 + 4*f^3 - 2*f + 1)'
P8p='(f^8 + 2*f^7 - 4*f^5 + f^4 - 4*f^3 + 2*f + 1)'
def A(x):
    x=x.replace(P8m,'Pm').replace(P8p,'Pp').replace('(f^2 - f + 1)','Q1').replace('(f^2 + f + 1)','Q2')
    x=x.replace('(f^2 + 1)','G').replace('(f - 1)','A1').replace('(f + 1)','A2')
    return x
D={k:(A(v) if isinstance(v,str) else (v[0],A(v[1]))) for k,v in d.items()}
for k,v in D.items(): print(k, v if isinstance(v,str) else v[1][:200])
FIN='field_simp\n    subst hG hA1 hA2 hQ1 hQ2 hPm hPp\n    ring'
def sq(name, expr, rws):
    kind,W=D['W_'+name]
    if kind=='':
        return f'''  have S_{name} : IsSquare ({expr}) := ⟨{W}, by
    rw [{", ".join(rws)}]
    {FIN}⟩'''
    return f'''  have S_{name} : IsSquare ({expr}) := ⟨g * ({W}), by
    rw [show g * ({W}) * (g * ({W})) = (g * g) * (({W}) * ({W})) by ring, hg', {", ".join(rws)}]
    {FIN}⟩'''
def eq(name, lhs, rhs, rws):
    return f'''  have {name} : {lhs} = {rhs} := by
    rw [{", ".join(rws)}]
    {FIN}'''
out=f'''set_option maxHeartbeats 4000000 in
theorem rotatedFive_proof : RotatedFive := by
  intro f hf0 hf1 hsq
  obtain ⟨g, hg⟩ := hsq
  intro s k h a b r v m z L out hk hs2 hs2' h4 hm1 hL hord hd1 hd2
  have ds : s = 2*f/(1+f^2) := rfl
  have dk : k = (1-f^2)/(1+f^2) := rfl
  have dh : h = s/k := rfl
  have da : a = (s-1)*(s^2-4*s-4)/(k*(s-2)^2) := rfl
  have db : b = (s+1)*(s^2+4*s-4)/(k*(s+2)^2) := rfl
  have dr : r = 4*s/(4-s^2) := rfl
  have dv : v = (s*(1+r^2)-2*r)/k := rfl
  have dm : m = h*a*b*v := rfl
  have dz : z = 2*((h+a+b+v)*(1+m)+2*(h*a*(b+v)+b*v*(h+a)))/(1-m)^2 := rfl
  have dL : L = [0,h,a,b,z] := rfl
  have dout : out = L.map (rotation v) := rfl
  clear_value out L z m v r b a h k s
  subst dout dL
  -- opaque factors, so that `field_simp` sees products of nonzero atoms
  obtain ⟨G, hG⟩ : ∃ G : ℚ, G = f ^ 2 + 1 := ⟨_, rfl⟩
  obtain ⟨A1, hA1⟩ : ∃ A : ℚ, A = f - 1 := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A : ℚ, A = f + 1 := ⟨_, rfl⟩
  obtain ⟨Q1, hQ1⟩ : ∃ Q : ℚ, Q = f ^ 2 - f + 1 := ⟨_, rfl⟩
  obtain ⟨Q2, hQ2⟩ : ∃ Q : ℚ, Q = f ^ 2 + f + 1 := ⟨_, rfl⟩
  obtain ⟨Pm, hPm⟩ : ∃ P : ℚ, P = {P8m[1:-1]} := ⟨_, rfl⟩
  obtain ⟨Pp, hPp⟩ : ∃ P : ℚ, P = {P8p[1:-1]} := ⟨_, rfl⟩
  have nG : G ≠ 0 := by rw [hG]; positivity
  have nA1 : A1 ≠ 0 := by rw [hA1]; intro h0; linarith
  have nA2 : A2 ≠ 0 := by rw [hA2]; intro h0; linarith
  have nQ1 : Q1 ≠ 0 := by rw [hQ1]; intro h0; nlinarith [sq_nonneg (2 * f - 1)]
  have nQ2 : Q2 ≠ 0 := by rw [hQ2]; intro h0; nlinarith
  have ds' : s = 2 * f / G := by rw [ds, hG]; ring
  have dk' : k = -(A1 * A2) / G := by rw [dk, hG, hA1, hA2]; ring
  have hg' : g * g = G := by rw [hG, ← hg]; ring
{eq('hs2e','s - 2',D['s2'],['ds\''])}
{eq('hs2pe','s + 2',D['s2p'],['ds\''])}
{eq('h4e','4 - s ^ 2',D['4s'],['ds\''])}
{eq('eh','h',D['h'],['dh','ds\'','dk\''])}
{eq('ea','a',D['a'],['da','hs2e','ds\'','dk\''])}
{eq('eb','b',D['b'],['db','hs2pe','ds\'','dk\''])}
{eq('er','r',D['r'],['dr','h4e','ds\''])}
{eq('ev','v',D['v'],['dv','er','ds\'','dk\''])}
{eq('em','m',D['m'],['dm','eh','ea','eb','ev'])}
{eq('e1m','1 - m',D['1m'],['em'])}
  have nP : Pm * Pp ≠ 0 := by
    intro h0; apply hm1; rw [e1m, mul_assoc, h0, mul_zero, zero_div]
  have nPm : Pm ≠ 0 := left_ne_zero_of_mul nP
  have nPp : Pp ≠ 0 := right_ne_zero_of_mul nP
{eq('ez','z',D['z'],['dz','e1m','em','eh','ea','eb','ev'])}
{sq('v2','1 + v ^ 2',['ev'])}
{sq('vh','1 + v * h',['ev','eh'])}
{sq('va','1 + v * a',['ev','ea'])}
{sq('vb','1 + v * b',['ev','eb'])}
{sq('vz','1 + v * z',['ev','ez'])}
{sq('ha','1 + h * a',['eh','ea'])}
{sq('hb','1 + h * b',['eh','eb'])}
{sq('hz','1 + h * z',['eh','ez'])}
{sq('ab','1 + a * b',['ea','eb'])}
{sq('az','1 + a * z',['ea','ez'])}
{sq('bz','1 + b * z',['eb','ez'])}
{eq('hT','(0 + h) * (1 - a * b)','(a + b) * (1 - 0 * h)',['eh','ea','eb'])}
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hL
  obtain ⟨h0, hvh, hva, hvb, hvz⟩ := hL
  refine ⟨?_, rot_angle h0 hvh hva hvb hd1 hd2 hT⟩
  rw [tuple_iff hord (by simp)]
  simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff,
    implies_true]
  exact ⟨⟨(rot_zero_sq_iff hvh S_v2).mpr S_vh, (rot_zero_sq_iff hva S_v2).mpr S_va,
      (rot_zero_sq_iff hvb S_v2).mpr S_vb, (rot_zero_sq_iff hvz S_v2).mpr S_vz⟩,
    ⟨rot_sq hvh hva S_v2 S_ha S_vh S_va, rot_sq hvh hvb S_v2 S_hb S_vh S_vb,
      rot_sq hvh hvz S_v2 S_hz S_vh S_vz⟩,
    ⟨rot_sq hva hvb S_v2 S_ab S_va S_vb, rot_sq hva hvz S_v2 S_az S_va S_vz⟩,
    rot_sq hvb hvz S_v2 S_bz S_vb S_vz⟩
'''
open('rot5.part.lean','w').write(out)
