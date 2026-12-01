set_option maxHeartbeats 4000000 in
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
  obtain ⟨Pm, hPm⟩ : ∃ P : ℚ, P = f^8 - 2*f^7 + 4*f^5 + f^4 + 4*f^3 - 2*f + 1 := ⟨_, rfl⟩
  obtain ⟨Pp, hPp⟩ : ∃ P : ℚ, P = f^8 + 2*f^7 - 4*f^5 + f^4 - 4*f^3 + 2*f + 1 := ⟨_, rfl⟩
  have nG : G ≠ 0 := by rw [hG]; positivity
  have nA1 : A1 ≠ 0 := by rw [hA1]; intro h0; linarith
  have nA2 : A2 ≠ 0 := by rw [hA2]; intro h0; linarith
  have nQ1 : Q1 ≠ 0 := by rw [hQ1]; intro h0; nlinarith [sq_nonneg (2 * f - 1)]
  have nQ2 : Q2 ≠ 0 := by rw [hQ2]; intro h0; nlinarith
  have ds' : s = 2 * f / G := by rw [ds, hG]; ring
  have dk' : k = -(A1 * A2) / G := by rw [dk, hG, hA1, hA2]; ring
  have hg' : g * g = G := by rw [hG, ← hg]; ring
  have hs2e : s - 2 = -2*Q1/G := by
    rw [ds']
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring
  have hs2pe : s + 2 = 2*Q2/G := by
    rw [ds']
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring
  have h4e : 4 - s ^ 2 = 4*Q1*Q2/G^2 := by
    rw [ds']
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring
  have eh : h = -2*f/(A1*A2) := by
    rw [dh, ds', dk']
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring
  have ea : a = -A1*(f^4 + 2*f^3 + f^2 + 2*f + 1)/(A2*Q1^2) := by
    rw [da, hs2e, ds', dk']
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring
  have eb : b = A2*(f^4 - 2*f^3 + f^2 - 2*f + 1)/(A1*Q2^2) := by
    rw [db, hs2pe, ds', dk']
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring
  have er : r = 2*f*G/(Q1*Q2) := by
    rw [dr, h4e, ds']
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring
  have ev : v = 2*f*(f^4 - f^2 - 1)*(f^4 + f^2 - 1)/(A1*A2*Q1^2*Q2^2) := by
    rw [dv, er, ds', dk']
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring
  have em : m = 4*f^2*(f^4 - f^2 - 1)*(f^4 + f^2 - 1)*(f^4 - 2*f^3 + f^2 - 2*f + 1)*(f^4 + 2*f^3 + f^2 + 2*f + 1)/(A1^2*A2^2*Q1^4*Q2^4) := by
    rw [dm, eh, ea, eb, ev]
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring
  have e1m : 1 - m = G^2*Pm*Pp/(A1^2*A2^2*Q1^4*Q2^4) := by
    rw [em]
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring
  have nP : Pm * Pp ≠ 0 := by
    intro h0; apply hm1; rw [e1m, mul_assoc, h0, mul_zero, zero_div]
  have nPm : Pm ≠ 0 := left_ne_zero_of_mul nP
  have nPp : Pp ≠ 0 := right_ne_zero_of_mul nP
  have ez : z = -8*f*A1*A2*(f^2 - f - 1)*Q1^3*(f^2 + f - 1)*Q2^3*(f^6 - f^5 - 2*f^4 - f^3 - 2*f^2 - f + 1)*(f^6 + f^5 - 2*f^4 + f^3 - 2*f^2 + f + 1)/(Pm^2*Pp^2) := by
    rw [dz, e1m, em, eh, ea, eb, ev]
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring
  have S_v2 : IsSquare (1 + v ^ 2) := ⟨G*(f^8 + 2*f^6 - 5*f^4 + 2*f^2 + 1)/(A1*A2*Q1^2*Q2^2), by
    rw [ev]
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring⟩
  have S_vh : IsSquare (1 + v * h) := ⟨G*(f^2 - f - 1)*(f^2 + f - 1)/(A1*A2*Q1*Q2), by
    rw [ev, eh]
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring⟩
  have S_va : IsSquare (1 + v * a) := ⟨g * ((f^6 - f^5 - 2*f^4 - f^3 - 2*f^2 - f + 1)/(A2*Q1^2*Q2)), by
    rw [show g * ((f^6 - f^5 - 2*f^4 - f^3 - 2*f^2 - f + 1)/(A2*Q1^2*Q2)) * (g * ((f^6 - f^5 - 2*f^4 - f^3 - 2*f^2 - f + 1)/(A2*Q1^2*Q2))) = (g * g) * (((f^6 - f^5 - 2*f^4 - f^3 - 2*f^2 - f + 1)/(A2*Q1^2*Q2)) * ((f^6 - f^5 - 2*f^4 - f^3 - 2*f^2 - f + 1)/(A2*Q1^2*Q2))) by ring, hg', ev, ea]
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring⟩
  have S_vb : IsSquare (1 + v * b) := ⟨g * ((f^6 + f^5 - 2*f^4 + f^3 - 2*f^2 + f + 1)/(A1*Q1*Q2^2)), by
    rw [show g * ((f^6 + f^5 - 2*f^4 + f^3 - 2*f^2 + f + 1)/(A1*Q1*Q2^2)) * (g * ((f^6 + f^5 - 2*f^4 + f^3 - 2*f^2 + f + 1)/(A1*Q1*Q2^2))) = (g * g) * (((f^6 + f^5 - 2*f^4 + f^3 - 2*f^2 + f + 1)/(A1*Q1*Q2^2)) * ((f^6 + f^5 - 2*f^4 + f^3 - 2*f^2 + f + 1)/(A1*Q1*Q2^2))) by ring, hg', ev, eb]
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring⟩
  have S_vz : IsSquare (1 + v * z) := ⟨(f^8 - 4*f^7 + 2*f^6 + 3*f^4 + 2*f^2 - 4*f + 1)*(f^8 + 4*f^7 + 2*f^6 + 3*f^4 + 2*f^2 + 4*f + 1)/(Pm*Pp), by
    rw [ev, ez]
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring⟩
  have S_ha : IsSquare (1 + h * a) := ⟨g * (Q2/(A2*Q1)), by
    rw [show g * (Q2/(A2*Q1)) * (g * (Q2/(A2*Q1))) = (g * g) * ((Q2/(A2*Q1)) * (Q2/(A2*Q1))) by ring, hg', eh, ea]
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring⟩
  have S_hb : IsSquare (1 + h * b) := ⟨g * (Q1/(A1*Q2)), by
    rw [show g * (Q1/(A1*Q2)) * (g * (Q1/(A1*Q2))) = (g * g) * ((Q1/(A1*Q2)) * (Q1/(A1*Q2))) by ring, hg', eh, eb]
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring⟩
  have S_hz : IsSquare (1 + h * z) := ⟨(f^16 + 4*f^14 - 22*f^12 - 16*f^10 + 19*f^8 - 16*f^6 - 22*f^4 + 4*f^2 + 1)/(Pm*Pp), by
    rw [eh, ez]
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring⟩
  have S_ab : IsSquare (1 + a * b) := ⟨2*f*G/(Q1*Q2), by
    rw [ea, eb]
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring⟩
  have S_az : IsSquare (1 + a * z) := ⟨(f^16 + 4*f^15 - 4*f^14 - 8*f^13 - 6*f^12 - 20*f^11 + 28*f^9 + 3*f^8 + 28*f^7 - 20*f^5 - 6*f^4 - 8*f^3 - 4*f^2 + 4*f + 1)/(Pm*Pp), by
    rw [ea, ez]
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring⟩
  have S_bz : IsSquare (1 + b * z) := ⟨(f^16 - 4*f^15 - 4*f^14 + 8*f^13 - 6*f^12 + 20*f^11 - 28*f^9 + 3*f^8 - 28*f^7 + 20*f^5 - 6*f^4 + 8*f^3 - 4*f^2 - 4*f + 1)/(Pm*Pp), by
    rw [eb, ez]
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring⟩
  have hT : (0 + h) * (1 - a * b) = (a + b) * (1 - 0 * h) := by
    rw [eh, ea, eb]
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring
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
