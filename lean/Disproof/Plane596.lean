import Mathlib

/-! Explicit projection from the shared 596 (16,8) plane. R=r² and t=s+4. -/
namespace Plane596

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def plane (R w : ℚ) : ℚ :=
  (R^8 - 14 * R^7 + 79 * R^6 - 236 * R^5 + 415 * R^4 - 446 * R^3 + 289 * R^2 - 104 * R + 16) * w^8
  + (-92 * R^7 + 684 * R^6 - 2208 * R^5 + 3928 * R^4 - 4092 * R^3 + 2460 * R^2 - 776 * R + 96) * w^7
  + (32 * R^8 - 464 * R^7 + 3014 * R^6 - 9368 * R^5 + 15924 * R^4 - 15512 * R^3 + 8454 * R^2 - 2320 * R + 240) * w^6
  + (-1248 * R^7 + 7464 * R^6 - 21348 * R^5 + 33540 * R^4 - 29996 * R^3 + 14868 * R^2 - 3600 * R + 320) * w^5
  + (384 * R^8 - 1824 * R^7 + 9504 * R^6 - 23296 * R^5 + 34049 * R^4 - 29738 * R^3 + 14017 * R^2 - 3080 * R + 240) * w^4
  + (-2816 * R^7 + 1472 * R^6 - 1632 * R^5 + 8520 * R^4 - 12344 * R^3 + 6552 * R^2 - 1384 * R + 96) * w^3
  + (2048 * R^8 - 512 * R^7 - 6016 * R^6 + 15008 * R^5 - 9648 * R^4 + 672 * R^3 + 992 * R^2 - 256 * R + 16) * w^2
  + (-6144 * R^7 + 5120 * R^6 + 4736 * R^5 - 4992 * R^4 + 1408 * R^3 - 128 * R^2) * w^1
  + (4096 * R^8 - 10240 * R^7 + 8448 * R^6 - 2560 * R^5 + 256 * R^4)

def num (R w : ℚ) : ℚ :=
  (3 * R^6 - 35 * R^5 + 138 * R^4 - 214 * R^3 + 119 * R^2 + 9 * R - 20) * w^4
  + (-12 * R^6 - 162 * R^5 + 664 * R^4 - 968 * R^3 + 400 * R^2 + 138 * R - 60) * w^3
  + (-8 * R^6 + 60 * R^5 + 951 * R^4 - 1105 * R^3 + 297 * R^2 + 249 * R - 60) * w^2
  + (-64 * R^6 + 112 * R^5 - 1612 * R^4 - 168 * R^3 + 96 * R^2 + 120 * R - 20) * w^1
  + (64 * R^6 + 1584 * R^5 - 1744 * R^4 + 16 * R^3 + 80 * R^2)

def den (R w : ℚ) : ℚ :=
  (2 * R^6 - 14 * R^5 - 14 * R^4 + 154 * R^3 - 124 * R^2 - 4 * R) * w^3
  + (-20 * R^6 - 54 * R^5 - 352 * R^4 + 506 * R^3 - 232 * R^2 - 8 * R) * w^2
  + (32 * R^6 + 560 * R^5 - 180 * R^4 + 276 * R^3 - 108 * R^2 - 4 * R) * w^1
  + (-256 * R^5 + 320 * R^4 - 64 * R^3)

def multiplier (R w : ℚ) : ℚ :=
  (81 * R^18 - 2970 * R^17 + 48195 * R^16 - 454992 * R^15 + 2761753 * R^14 - 11232830 * R^13 + 30877587 * R^12 - 56127884 * R^11 + 62585371 * R^10 - 32357718 * R^9 - 9206271 * R^8 + 20802888 * R^7 - 5767221 * R^6 - 3981394 * R^5 + 1822505 * R^4 + 450900 * R^3 - 178000 * R^2 - 40000 * R) * w^8
  + (-1728 * R^18 + 33588 * R^17 - 159876 * R^16 - 1219168 * R^15 + 18669576 * R^14 - 101677364 * R^13 + 300437780 * R^12 - 504054328 * R^11 + 425911664 * R^10 - 45190452 * R^9 - 213028124 * R^8 + 130191056 * R^7 + 18440008 * R^6 - 34685132 * R^5 + 3282700 * R^4 + 3881800 * R^3 - 592000 * R^2 - 240000 * R) * w^7
  + (14688 * R^18 - 26352 * R^17 - 2061162 * R^16 + 15366160 * R^15 - 17020468 * R^14 - 181903176 * R^13 + 778943738 * R^12 - 1319874536 * R^11 + 1064934776 * R^10 - 216710592 * R^9 - 368305686 * R^8 + 275944448 * R^7 + 53329388 * R^6 - 88056392 * R^5 - 4578874 * R^4 + 10887640 * R^3 - 283600 * R^2 - 600000 * R) * w^6
  + (-62976 * R^18 - 1049056 * R^17 + 6153896 * R^16 + 42550508 * R^15 - 305337612 * R^14 + 693072356 * R^13 - 573723996 * R^12 - 1540871912 * R^11 + 4319463176 * R^10 - 3190248664 * R^9 - 168423632 * R^8 + 931778204 * R^7 - 78797628 * R^6 - 138036716 * R^5 - 10900668 * R^4 + 14009120 * R^3 + 1225600 * R^2 - 800000 * R) * w^5
  + (142720 * R^18 + 5236448 * R^17 + 35151456 * R^16 - 134199136 * R^15 - 86022623 * R^14 + 2384106906 * R^13 - 2066262939 * R^12 - 4859499604 * R^11 + 8797139906 * R^10 - 5052310036 * R^9 - 614511934 * R^8 + 1859766288 * R^7 - 207047347 * R^6 - 185570870 * R^5 + 30137 * R^4 + 9076020 * R^3 + 2128400 * R^2 - 600000 * R) * w^4
  + (-167936 * R^18 - 9981696 * R^17 - 163854912 * R^16 - 619302112 * R^15 + 670784648 * R^14 - 3006040408 * R^13 + 1556198104 * R^12 + 6126587544 * R^11 - 2221417520 * R^10 - 2998096240 * R^9 + 355129584 * R^8 + 1483591120 * R^7 - 111368408 * R^6 - 168998456 * R^5 + 8517112 * R^4 + 3291640 * R^3 + 1337600 * R^2 - 240000 * R) * w^3
  + (104448 * R^18 + 8720896 * R^17 + 234132096 * R^16 + 2082139808 * R^15 + 3485762000 * R^14 - 2417898400 * R^13 - 16475214048 * R^12 + 22068828992 * R^11 - 9772782480 * R^10 - 3496664448 * R^9 + 2100649792 * R^8 + 477389856 * R^7 - 37960528 * R^6 - 73673888 * R^5 + 3174176 * R^4 + 1088000 * R^3 + 304400 * R^2 - 40000 * R) * w^2
  + (-32768 * R^18 - 3520512 * R^17 - 132992000 * R^16 - 1950970240 * R^15 - 7011128704 * R^14 + 10420197760 * R^13 + 760673152 * R^12 + 2709369600 * R^11 - 4005011200 * R^10 - 2051587328 * R^9 + 1200968448 * R^8 + 103376000 * R^7 - 29008768 * R^6 - 10202240 * R^5 - 451200 * R^4 + 320000 * R^3) * w^1
  + (4096 * R^18 + 530432 * R^17 + 25706752 * R^16 + 533699072 * R^15 + 3364177152 * R^14 - 15036087296 * R^13 + 16828379648 * R^12 - 4405425152 * R^11 - 1614958080 * R^10 + 187152384 * R^9 + 107007232 * R^8 + 13519360 * R^7 - 3065600 * R^6 - 640000 * R^5)

def bezoutNum (R w : ℚ) : ℚ :=
  (9312 * R^26 - 159128 * R^25 + 2932392 * R^24 - 37408170 * R^23 + 324376890 * R^22 - 1956427326 * R^21 + 10095294886 * R^20 - 55056211758 * R^19 + 164790591958 * R^18 + 197191713642 * R^17 - 2960705773170 * R^16 + 8776854061030 * R^15 - 10716416308094 * R^14 - 712684420250 * R^13 + 18359332842562 * R^12 - 21844606608122 * R^11 + 9568484150706 * R^10 + 288945357062 * R^9 - 1178555280686 * R^8 + 90819649900 * R^7 - 1064566340 * R^6 + 16210925312 * R^5 - 1860951408 * R^4 - 104596992 * R^3 - 3127008 * R^2 - 67200 * R) * w^2
  + (-86016 * R^26 + 675744 * R^25 - 24072984 * R^24 + 221924212 * R^23 - 2292901994 * R^22 + 13132650692 * R^21 - 98048684658 * R^20 + 379303950428 * R^19 - 1195769309402 * R^18 + 5287520559700 * R^17 - 17623734639450 * R^16 + 31010485943572 * R^15 - 19375472119734 * R^14 - 22206355012532 * R^13 + 51283833926282 * R^12 - 38852482551084 * R^11 + 11755132901218 * R^10 + 511003000124 * R^9 - 955071404582 * R^8 + 50608726376 * R^7 - 8261523592 * R^6 + 16023981888 * R^5 - 1727715840 * R^4 - 104770080 * R^3 - 2976608 * R^2 - 67200 * R) * w^1
  + (93312 * R^26 + 592800 * R^25 + 18784720 * R^24 - 21748896 * R^23 + 256396192 * R^22 + 6946598500 * R^21 - 17255125276 * R^20 + 711877706756 * R^19 - 6607936788700 * R^18 + 23228019332596 * R^17 - 37735794449324 * R^16 + 25835233051220 * R^15 - 4683527315660 * R^14 + 11020530667948 * R^13 - 22880804400276 * R^12 + 11410074923020 * R^11 + 527675736940 * R^10 - 812883712164 * R^9 + 50467089868 * R^8 - 19533923524 * R^7 + 11336149276 * R^6 - 1178750976 * R^5 - 13295936 * R^4 - 1068544 * R^3)

def bezoutDen (R w : ℚ) : ℚ :=
  (-13968 * R^26 + 303876 * R^25 - 5796500 * R^24 + 82032499 * R^23 - 851736593 * R^22 + 6592806668 * R^21 - 42426555408 * R^20 + 250986688356 * R^19 - 1236054215556 * R^18 + 4360119217344 * R^17 - 10033055021424 * R^16 + 13201530012050 * R^15 - 4081794870006 * R^14 - 17653067756448 * R^13 + 33476647675656 * R^12 - 26861793698220 * R^11 + 7761301525812 * R^10 + 3079554845756 * R^9 - 2621194378716 * R^8 + 250270634067 * R^7 + 152577359039 * R^6 - 4504078636 * R^5 - 3000811288 * R^4 - 2289355152 * R^3 + 369782952 * R^2 + 5067840 * R + 336000) * w^3
  + (45216 * R^26 + 258744 * R^25 + 5392504 * R^24 + 17331324 * R^23 - 333976242 * R^22 + 6907778892 * R^21 - 36567616968 * R^20 + 420646138536 * R^19 - 3775800240824 * R^18 + 17428378245280 * R^17 - 44833733421240 * R^16 + 62753889833944 * R^15 - 27309751291796 * R^14 - 59084418096984 * R^13 + 115821400027496 * R^12 - 84060998628784 * R^11 + 15364388126592 * R^10 + 14117661183400 * R^9 - 7068836992992 * R^8 - 116391508276 * R^7 + 363169634006 * R^6 + 14213379180 * R^5 + 1625049216 * R^4 - 6209818136 * R^3 + 729633032 * R^2 + 8862880 * R + 672000) * w^2
  + (56832 * R^26 + 170176 * R^25 + 3548416 * R^24 + 3738412 * R^23 - 359639416 * R^22 + 7249963059 * R^21 - 50057189075 * R^20 + 421198652907 * R^19 - 4303990704639 * R^18 + 23688500915659 * R^17 - 71053069650023 * R^16 + 121283256819303 * R^15 - 108352353527763 * R^14 + 21010579910109 * R^13 + 49450573154055 * R^12 - 40237260897007 * R^11 + 1313712630867 * R^10 + 10840522102057 * R^9 - 3911179228989 * R^8 - 358965169007 * R^7 + 207646652279 * R^6 + 13535028764 * R^5 + 5046835632 * R^4 - 3949676896 * R^3 + 360344000 * R^2 + 3795040 * R + 336000) * w^1
  + (358656 * R^26 - 2056512 * R^25 + 89003488 * R^24 - 839679880 * R^23 + 9035234976 * R^22 - 55186499844 * R^21 + 460670022208 * R^20 - 2280029969304 * R^19 + 8613453851008 * R^18 - 31826991157032 * R^17 + 82546461828992 * R^16 - 104163656204872 * R^15 + 598371479296 * R^14 + 150021859906640 * R^13 - 148235613471744 * R^12 + 33460370955448 * R^11 + 15435395951360 * R^10 - 3843734733144 * R^9 - 630475429856 * R^8 - 41585367568 * R^7 + 42690620640 * R^6 + 7295241844 * R^5 - 1592358848 * R^4 - 22031680 * R^3 - 1377280 * R^2)

def obstruction (R : ℚ) : ℚ :=
  64 * (R - 1) * (R)^5 * (2 * R + 1) * (4 * R - 1) * (36 * R^4 - 116 * R^3 + 102 * R^2 - 15 * R + 1) * (324 * R^6 - 1393 * R^5 + 1696 * R^4 - 230 * R^3 - 352 * R^2 - 97 * R + 4) * (R^7 + 2 * R^6 + 79 * R^5 - 716 * R^4 + 9167 * R^3 - 238 * R^2 + R - 104) * (R^7 + 22 * R^6 + 487 * R^5 + 3088 * R^4 + 20703 * R^3 - 48738 * R^2 - 39 * R - 100)

theorem bezout (R w : ℚ) :
    bezoutNum R w * num R w + bezoutDen R w * den R w = obstruction R := by
  unfold bezoutNum num bezoutDen den obstruction
  ring

def form (R n d : ℚ) : ℚ :=
  (n-2*d)^4*R^2-4*(n^4+4*n^3*d+22*n^2*d^2-8*n*d^3+8*d^4)*R + 16*d^2*(n^2+d^2)

theorem projection_identity (R w : ℚ) :
    form R (num R w) (den R w) = plane R w * multiplier R w := by
  unfold form num den plane multiplier
  ring

theorem fraction_chart {R w : ℚ} (hp : plane R w=0) (hd : den R w ≠ 0) :
    form R (num R w / den R w) 1=0 := by
  have h := projection_identity R w
  rw [hp,zero_mul] at h
  unfold form at *
  field_simp
  linear_combination h

theorem pole_chart {R w : ℚ} (hp : plane R w=0) (hd : den R w=0) (ho : obstruction R≠0) :
    R=0 ∨ R=4 := by
  have hn : num R w≠0 := by
    intro h; apply ho; rw [←bezout R w,h,hd]; ring
  have h := projection_identity R w
  rw [hp,zero_mul,hd] at h
  have h' : (num R w)^4*R*(R-4)=0 := by unfold form at h; linear_combination h
  rcases mul_eq_zero.mp h' with h'|h'
  · exact Or.inl ((mul_eq_zero.mp h').resolve_left (pow_ne_zero _ hn))
  · exact Or.inr (by linarith)

theorem primitive_seven (q : ℚ) : ¬ ((q.num : ZMod 7)=0 ∧ (q.den : ZMod 7)=0) := by
  rintro ⟨hn,hd⟩
  have a := (ZMod.intCast_zmod_eq_zero_iff_dvd q.num 7).mp hn
  have b := (ZMod.natCast_eq_zero_iff q.den 7).mp hd
  have ha : 7 ∣ q.num.natAbs := by simpa using (Int.natAbs_dvd_natAbs.mpr a)
  have h := Nat.dvd_gcd ha b
  rw [q.reduced.gcd_eq_one] at h
  omega

def guard1 {K : Type*} [CommRing K] (a b : K) : K := (1)*b^8 + (-15)*a^2*b^6 + (102)*a^4*b^4 + (-116)*a^6*b^2 + (36)*a^8

theorem guard1_nonzero (q : ℚ) : (1) + (-15)*q^2 + (102)*q^4 + (-116)*q^6 + (36)*q^8 ≠ 0 := by
  intro h
  have hd : (q.den:ℚ) ≠ 0 := by positivity
  conv at h => lhs; rw [← q.num_div_den]
  field_simp at h
  have hq : guard1 (q.num:ℚ) (q.den:ℚ)=0 := by unfold guard1; linear_combination h
  have hz : guard1 q.num (q.den:ℤ)=0 := by unfold guard1 at *; exact_mod_cast hq
  have h7 := congrArg (Int.castRingHom (ZMod 7)) hz
  have test : ∀ a b : ZMod 7, guard1 a b=0 → a=0 ∧ b=0 := by decide
  apply primitive_seven q (test _ _ ?_)
  simpa [guard1] using h7

def guard2 {K : Type*} [CommRing K] (a b : K) : K := (4)*b^12 + (-97)*a^2*b^10 + (-352)*a^4*b^8 + (-230)*a^6*b^6 + (1696)*a^8*b^4 + (-1393)*a^10*b^2 + (324)*a^12

theorem guard2_nonzero (q : ℚ) : (4) + (-97)*q^2 + (-352)*q^4 + (-230)*q^6 + (1696)*q^8 + (-1393)*q^10 + (324)*q^12 ≠ 0 := by
  intro h
  have hd : (q.den:ℚ) ≠ 0 := by positivity
  conv at h => lhs; rw [← q.num_div_den]
  field_simp at h
  have hq : guard2 (q.num:ℚ) (q.den:ℚ)=0 := by unfold guard2; linear_combination h
  have hz : guard2 q.num (q.den:ℤ)=0 := by unfold guard2 at *; exact_mod_cast hq
  have h7 := congrArg (Int.castRingHom (ZMod 7)) hz
  have test : ∀ a b : ZMod 7, guard2 a b=0 → a=0 ∧ b=0 := by decide
  apply primitive_seven q (test _ _ ?_)
  simpa [guard2] using h7

def guard3 {K : Type*} [CommRing K] (a b : K) : K := (-104)*b^14 + (1)*a^2*b^12 + (-238)*a^4*b^10 + (9167)*a^6*b^8 + (-716)*a^8*b^6 + (79)*a^10*b^4 + (2)*a^12*b^2 + (1)*a^14

theorem guard3_nonzero (q : ℚ) : (-104) + (1)*q^2 + (-238)*q^4 + (9167)*q^6 + (-716)*q^8 + (79)*q^10 + (2)*q^12 + (1)*q^14 ≠ 0 := by
  intro h
  have hd : (q.den:ℚ) ≠ 0 := by positivity
  conv at h => lhs; rw [← q.num_div_den]
  field_simp at h
  have hq : guard3 (q.num:ℚ) (q.den:ℚ)=0 := by unfold guard3; linear_combination h
  have hz : guard3 q.num (q.den:ℤ)=0 := by unfold guard3 at *; exact_mod_cast hq
  have h7 := congrArg (Int.castRingHom (ZMod 7)) hz
  have test : ∀ a b : ZMod 7, guard3 a b=0 → a=0 ∧ b=0 := by decide
  apply primitive_seven q (test _ _ ?_)
  simpa [guard3] using h7

def guard4 {K : Type*} [CommRing K] (a b : K) : K := (-100)*b^14 + (-39)*a^2*b^12 + (-48738)*a^4*b^10 + (20703)*a^6*b^8 + (3088)*a^8*b^6 + (487)*a^10*b^4 + (22)*a^12*b^2 + (1)*a^14

theorem guard4_nonzero (q : ℚ) : (-100) + (-39)*q^2 + (-48738)*q^4 + (20703)*q^6 + (3088)*q^8 + (487)*q^10 + (22)*q^12 + (1)*q^14 ≠ 0 := by
  intro h
  have hd : (q.den:ℚ) ≠ 0 := by positivity
  conv at h => lhs; rw [← q.num_div_den]
  field_simp at h
  have hq : guard4 (q.num:ℚ) (q.den:ℚ)=0 := by unfold guard4; linear_combination h
  have hz : guard4 q.num (q.den:ℤ)=0 := by unfold guard4 at *; exact_mod_cast hq
  have h7 := congrArg (Int.castRingHom (ZMod 7)) hz
  have test : ∀ a b : ZMod 7, guard4 a b=0 → a=0 ∧ b=0 := by decide
  apply primitive_seven q (test _ _ ?_)
  simpa [guard4] using h7

def guard5 {K : Type*} [CommRing K] (a b : K) : K := (2764800)*b^6 + (-662400)*a^1*b^5 + (2157195)*a^2*b^4 + (-120283)*a^3*b^3 + (321993)*a^4*b^2 + (6399)*a^5*b^1 + (11664)*a^6

theorem guard5_nonzero (q : ℚ) : (2764800) + (-662400)*q^1 + (2157195)*q^2 + (-120283)*q^3 + (321993)*q^4 + (6399)*q^5 + (11664)*q^6 ≠ 0 := by
  intro h
  have hd : (q.den:ℚ) ≠ 0 := by positivity
  conv at h => lhs; rw [← q.num_div_den]
  field_simp at h
  have hq : guard5 (q.num:ℚ) (q.den:ℚ)=0 := by unfold guard5; linear_combination h
  have hz : guard5 q.num (q.den:ℤ)=0 := by unfold guard5 at *; exact_mod_cast hq
  have h7 := congrArg (Int.castRingHom (ZMod 7)) hz
  have test : ∀ a b : ZMod 7, guard5 a b=0 → a=0 ∧ b=0 := by decide
  apply primitive_seven q (test _ _ ?_)
  simpa [guard5] using h7

theorem no_basepoint {r : ℚ} (hr : r≠0) (h1 : r^2≠1) (h4 : r^2≠1/4) :
    obstruction (r^2) ≠ 0 := by
  unfold obstruction
  repeat' apply mul_ne_zero
  · norm_num
  · exact sub_ne_zero.mpr h1
  · exact pow_ne_zero _ (pow_ne_zero _ hr)
  · positivity
  · intro h; apply h4; linarith
  · intro h; apply guard1_nonzero r; linear_combination h
  · intro h; apply guard2_nonzero r; linear_combination h
  · intro h; apply guard3_nonzero r; linear_combination h
  · intro h; apply guard4_nonzero r; linear_combination h

theorem square_four_fibre {w : ℚ} (hf : plane 4 w=0) : w=3 := by
  have h : (w-3)*guard5 w 1=0 := by unfold guard5 plane at *; linear_combination hf / (-16)
  have hn : guard5 w 1≠0 := by simpa [guard5] using guard5_nonzero w
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hn)

/-- The paired-divisor arithmetic supplies the sole external premise. -/
theorem no_ordinary_of_quartic
    (classify : ∀ r t : ℚ, form (r^2) t 1=0 → r^2=1 ∨ r^2=1/4)
    {r w : ℚ} (h : plane (r^2) w=0) (hr : r≠0) (h1 : r^2≠1) (h4 : r^2≠1/4) :
    w=r^2-1 := by
  by_cases hd : den (r^2) w=0
  · rcases pole_chart h hd (no_basepoint hr h1 h4) with h0|h2
    · exact (hr (sq_eq_zero_iff.mp h0)).elim
    · calc
        w = 3 := square_four_fibre (h2 ▸ h)
        _ = r^2-1 := by rw [h2]; norm_num
  · exact ((classify _ _ (fraction_chart h hd)).elim h1 h4).elim

end Plane596
