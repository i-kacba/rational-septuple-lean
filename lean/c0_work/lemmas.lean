/-- Triple-pair row of `R5`: triple `cde`, pair `ab`. -/
theorem r5_tp_ab {a b c d e : ℚ} (h : R5 a b c d e = 0) :
    IsSquare (q c d * q c e * q d e * q a b) :=
  ⟨(c * d * e * a * b + 2 * c * d * e + c + d + e - a - b) / 2, by unfold q; unfold R5 at h; linear_combination (-1 / 4 : ℚ) * h⟩

/-- Triple-pair row of `R5`: triple `bde`, pair `ac`. -/
theorem r5_tp_ac {a b c d e : ℚ} (h : R5 a b c d e = 0) :
    IsSquare (q b d * q b e * q d e * q a c) :=
  ⟨(b * d * e * a * c + 2 * b * d * e + b + d + e - a - c) / 2, by unfold q; unfold R5 at h; linear_combination (-1 / 4 : ℚ) * h⟩

/-- Triple-pair row of `R5`: triple `bce`, pair `ad`. -/
theorem r5_tp_ad {a b c d e : ℚ} (h : R5 a b c d e = 0) :
    IsSquare (q b c * q b e * q c e * q a d) :=
  ⟨(b * c * e * a * d + 2 * b * c * e + b + c + e - a - d) / 2, by unfold q; unfold R5 at h; linear_combination (-1 / 4 : ℚ) * h⟩

/-- Triple-pair row of `R5`: triple `bcd`, pair `ae`. -/
theorem r5_tp_ae {a b c d e : ℚ} (h : R5 a b c d e = 0) :
    IsSquare (q b c * q b d * q c d * q a e) :=
  ⟨(b * c * d * a * e + 2 * b * c * d + b + c + d - a - e) / 2, by unfold q; unfold R5 at h; linear_combination (-1 / 4 : ℚ) * h⟩

/-- Triple-pair row of `R5`: triple `ade`, pair `bc`. -/
theorem r5_tp_bc {a b c d e : ℚ} (h : R5 a b c d e = 0) :
    IsSquare (q a d * q a e * q d e * q b c) :=
  ⟨(a * d * e * b * c + 2 * a * d * e + a + d + e - b - c) / 2, by unfold q; unfold R5 at h; linear_combination (-1 / 4 : ℚ) * h⟩

/-- Triple-pair row of `R5`: triple `ace`, pair `bd`. -/
theorem r5_tp_bd {a b c d e : ℚ} (h : R5 a b c d e = 0) :
    IsSquare (q a c * q a e * q c e * q b d) :=
  ⟨(a * c * e * b * d + 2 * a * c * e + a + c + e - b - d) / 2, by unfold q; unfold R5 at h; linear_combination (-1 / 4 : ℚ) * h⟩

/-- Triple-pair row of `R5`: triple `acd`, pair `be`. -/
theorem r5_tp_be {a b c d e : ℚ} (h : R5 a b c d e = 0) :
    IsSquare (q a c * q a d * q c d * q b e) :=
  ⟨(a * c * d * b * e + 2 * a * c * d + a + c + d - b - e) / 2, by unfold q; unfold R5 at h; linear_combination (-1 / 4 : ℚ) * h⟩

/-- Triple-pair row of `R5`: triple `abe`, pair `cd`. -/
theorem r5_tp_cd {a b c d e : ℚ} (h : R5 a b c d e = 0) :
    IsSquare (q a b * q a e * q b e * q c d) :=
  ⟨(a * b * e * c * d + 2 * a * b * e + a + b + e - c - d) / 2, by unfold q; unfold R5 at h; linear_combination (-1 / 4 : ℚ) * h⟩

/-- Triple-pair row of `R5`: triple `abd`, pair `ce`. -/
theorem r5_tp_ce {a b c d e : ℚ} (h : R5 a b c d e = 0) :
    IsSquare (q a b * q a d * q b d * q c e) :=
  ⟨(a * b * d * c * e + 2 * a * b * d + a + b + d - c - e) / 2, by unfold q; unfold R5 at h; linear_combination (-1 / 4 : ℚ) * h⟩

/-- Triple-pair row of `R5`: triple `abc`, pair `de`. -/
theorem r5_tp_de {a b c d e : ℚ} (h : R5 a b c d e = 0) :
    IsSquare (q a b * q a c * q b c * q d e) :=
  ⟨(a * b * c * d * e + 2 * a * b * c + a + b + c - d - e) / 2, by unfold q; unfold R5 at h; linear_combination (-1 / 4 : ℚ) * h⟩

/-- Board row of `R5`: the six edges of `bcde`. -/
theorem r5_bd_a {a b c d e : ℚ} (h : R5 a b c d e = 0) :
    IsSquare (q b c * q b d * q b e * q c d * q c e * q d e) :=
  ⟨((b * c * d * e - 1) ^ 2 * a - ((b + c + d + e) * (b * c * d * e + 1) + 2 * (b * c * d + b * c * e + b * d * e + c * d * e))) / 2, by unfold q; unfold R5 at h; linear_combination (-(b * c * d * e - 1) ^ 2 / 4 : ℚ) * h⟩

/-- Board row of `R5`: the six edges of `acde`. -/
theorem r5_bd_b {a b c d e : ℚ} (h : R5 a b c d e = 0) :
    IsSquare (q a c * q a d * q a e * q c d * q c e * q d e) :=
  ⟨((a * c * d * e - 1) ^ 2 * b - ((a + c + d + e) * (a * c * d * e + 1) + 2 * (a * c * d + a * c * e + a * d * e + c * d * e))) / 2, by unfold q; unfold R5 at h; linear_combination (-(a * c * d * e - 1) ^ 2 / 4 : ℚ) * h⟩

/-- Board row of `R5`: the six edges of `abde`. -/
theorem r5_bd_c {a b c d e : ℚ} (h : R5 a b c d e = 0) :
    IsSquare (q a b * q a d * q a e * q b d * q b e * q d e) :=
  ⟨((a * b * d * e - 1) ^ 2 * c - ((a + b + d + e) * (a * b * d * e + 1) + 2 * (a * b * d + a * b * e + a * d * e + b * d * e))) / 2, by unfold q; unfold R5 at h; linear_combination (-(a * b * d * e - 1) ^ 2 / 4 : ℚ) * h⟩

/-- Board row of `R5`: the six edges of `abce`. -/
theorem r5_bd_d {a b c d e : ℚ} (h : R5 a b c d e = 0) :
    IsSquare (q a b * q a c * q a e * q b c * q b e * q c e) :=
  ⟨((a * b * c * e - 1) ^ 2 * d - ((a + b + c + e) * (a * b * c * e + 1) + 2 * (a * b * c + a * b * e + a * c * e + b * c * e))) / 2, by unfold q; unfold R5 at h; linear_combination (-(a * b * c * e - 1) ^ 2 / 4 : ℚ) * h⟩

/-- Board row of `R5`: the six edges of `abcd`. -/
theorem r5_bd_e {a b c d e : ℚ} (h : R5 a b c d e = 0) :
    IsSquare (q a b * q a c * q a d * q b c * q b d * q c d) :=
  ⟨((a * b * c * d - 1) ^ 2 * e - ((a + b + c + d) * (a * b * c * d + 1) + 2 * (a * b * c + a * b * d + a * c * d + b * c * d))) / 2, by unfold q; unfold R5 at h; linear_combination (-(a * b * c * d - 1) ^ 2 / 4 : ℚ) * h⟩
