module

public import TruthMines.Results.RadoBoundedness.PairGcdHeight

/-!
# A height estimate for the product of pair gcds

In the real cusp both the total sum and the difference of the two large
coefficients are small. Singleton primes divide the total sum to high
order, while primes common to the large coefficients divide their difference.
Combining these two estimates controls the aspect ratio.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness.SharedCancellationHeight

def pairProduct (a b c : ℕ) := a.gcd b * a.gcd c * b.gcd c

private theorem singleton {p : ℕ} (hp : p.Prime) {a b c : ℤ} (hn : NonRadoThree a b c)
    (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs=1) (hno : ¬AvoidsThree a b c 11)
    (ha : vp p a=0) (hb : vp p b=0) (_hc : vp p c≠0) :
    2*vp p c ≤ 3*vp p (a+b+c)+(if p=3 then 5 else if p=5 then 2 else 0) := by
  by_cases small : vp p c ≤ vp p (a+b+c)
  · omega
  have low := min_le_vp_add hp hn.h₁₂ hn.h₃ hn.h₁₂₃
  have E := vp_add_eq_left hp hn.h₁₂ hn.h₃ (show vp p (a+b)<vp p c by omega)
  have F := vp_add_eq_left hp hn.h₁ hn.h₃ (show vp p a<vp p c by omega)
  have G := vp_add_eq_left hp hn.h₂ hn.h₃ (show vp p b<vp p c by omega)
  have H := SubsetSumDivisibility.terminal_exponent_budget hp hn hg hno (e := 0) (by decide) (Nat.zero_le _)
  simp only [F,G,E,ha,hb,Nat.zero_add,Nat.add_zero] at H ⊢
  split_ifs at * <;> omega

private theorem total_divisor {a b c : ℤ} (hn : NonRadoThree a b c)
    (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs=1) (hno : ¬AvoidsThree a b c 11) :
    (a.natAbs*b.natAbs*c.natAbs)^2 ∣
      (3^5*5^2)*(a+b+c).natAbs^3*(pairProduct a.natAbs b.natAbs c.natAbs)^4 := by
  have A := Int.natAbs_pos.mpr hn.h₁
  have B := Int.natAbs_pos.mpr hn.h₂
  have C := Int.natAbs_pos.mpr hn.h₃
  have T := Int.natAbs_pos.mpr hn.h₁₂₃
  have ab := Nat.gcd_pos_of_pos_left b.natAbs A
  have ac := Nat.gcd_pos_of_pos_left c.natAbs A
  have bc := Nat.gcd_pos_of_pos_left c.natAbs B
  unfold pairProduct
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  intro p
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have low := congrArg (fun k : ℕ => k.factorization p) hg
  simp (disch := positivity) [Nat.factorization_gcd,Finsupp.inf_apply] at low
  have X : vp p a=0 ∨ vp p b=0 ∨ vp p c=0 := low
  have val (q : ℕ) (hq : q.Prime) : q.factorization p = if p=q then 1 else 0 := by
    simp [hq.factorization,Finsupp.single_apply,eq_comm]
  simp (disch := positivity) only [Nat.factorization_gcd,Nat.factorization_mul,Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.inf_apply,Finsupp.smul_apply,smul_eq_mul,
    val 3 (by decide),val 5 (by decide)]
  change 2*(vp p a+vp p b+vp p c) ≤ _+3*vp p (a+b+c)+
    4*(min (vp p a) (vp p b)+min (vp p a) (vp p c)+min (vp p b) (vp p c))
  have singleA := singleton hp (nonRadoThree_swap₂₃ (nonRadoThree_swap₁₂ hn))
    (by simpa only [Nat.gcd_assoc,Nat.gcd_comm,Nat.gcd_left_comm] using hg)
    (fun h => hno (avoidsThree_swap₁₂ (avoidsThree_swap₂₃ h)))
  have singleB := singleton hp (nonRadoThree_swap₂₃ hn)
    (by simpa only [Nat.gcd_assoc,Nat.gcd_comm,Nat.gcd_left_comm] using hg)
    (fun h => hno (avoidsThree_swap₂₃ h))
  have singleC := singleton hp hn hg hno
  rw [show b+c+a=a+b+c by ring] at singleA
  rw [show a+c+b=a+b+c by ring] at singleB
  have AB := shared_valuation_bounds_of_not_avoids_11 hp hn hno
  have AC := shared_valuation_bounds_of_not_avoids_11 hp (nonRadoThree_swap₂₃ hn)
    (fun h => hno (avoidsThree_swap₂₃ h))
  have BC := shared_valuation_bounds_of_not_avoids_11 hp (nonRadoThree_swap₂₃ (nonRadoThree_swap₁₂ hn))
    (fun h => hno (avoidsThree_swap₁₂ (avoidsThree_swap₂₃ h)))
  by_cases x : vp p a=0 <;> by_cases y : vp p b=0 <;> by_cases z : vp p c=0
  · omega
  · specialize singleC x y z
    split_ifs at * <;> omega
  · specialize singleB x z y
    split_ifs at * <;> omega
  · obtain ⟨eq,_⟩ := BC y z x
    omega
  · specialize singleA y z x
    split_ifs at * <;> omega
  · obtain ⟨eq,_⟩ := AC x z y
    omega
  · obtain ⟨eq,_⟩ := AB x y z
    omega
  · omega

private theorem shared_divisor {a b c : ℤ} (hn : NonRadoThree a b c)
    (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs=1) (hno : ¬AvoidsThree a b c 11) :
    (b.natAbs.gcd c.natAbs)^8 ∣ (b+c).natAbs^3 := by
  have A := Int.natAbs_pos.mpr hn.h₁
  have B := Int.natAbs_pos.mpr hn.h₂
  have C := Int.natAbs_pos.mpr hn.h₃
  have G := Int.natAbs_pos.mpr hn.h₂₃
  have ab := Nat.gcd_pos_of_pos_left b.natAbs A
  have bc := Nat.gcd_pos_of_pos_left c.natAbs B
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  intro p
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have low := congrArg (fun k : ℕ => k.factorization p) hg
  simp (disch := positivity) [Nat.factorization_gcd,Finsupp.inf_apply] at low
  simp (disch := positivity) only [Nat.factorization_pow,Nat.factorization_gcd,Finsupp.inf_apply,
    Finsupp.smul_apply,smul_eq_mul]
  change 8*min (vp p b) (vp p c) ≤ 3*vp p (b+c)
  have X : vp p a=0 ∨ vp p b=0 ∨ vp p c=0 := low
  by_cases y : vp p b=0
  · simp [y]
  by_cases z : vp p c=0
  · simp [z]
  obtain ⟨_,hi⟩ := shared_valuation_bounds_of_not_avoids_11 hp
    (nonRadoThree_swap₂₃ (nonRadoThree_swap₁₂ hn)) (fun h => hno (avoidsThree_swap₁₂ (avoidsThree_swap₂₃ h)))
    y z (by omega)
  omega

private theorem windows {a b c : ℤ} (ha : 0<a) (hab : a≤b) (hc : 0<c)
    (hn : NonRadoThree a b (-c)) (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs=1)
    (hno : ¬AvoidsThree a b (-c) 11) :
    c.natAbs ≤ 2*b.natAbs ∧ a.natAbs ≤ c.natAbs ∧
    (b-c).natAbs^8 ≤ 2^8*a.natAbs^5*c.natAbs^3 ∧
    (a+b-c).natAbs^8 ≤ 2^8*a.natAbs^5*c.natAbs^3 := by
  have cp : (0:ℝ)<c := by exact_mod_cast hc
  have ap : (0:ℝ)<a := by exact_mod_cast ha
  have bp : (0:ℝ)<b := by exact_mod_cast ha.trans_le hab
  let x := (a:ℝ)/c
  let w := (b:ℝ)/c
  have ax : (a:ℝ) = c*x := (mul_div_cancel₀ _ cp.ne').symm
  have bw : (b:ℝ) = c*w := (mul_div_cancel₀ _ cp.ne').symm
  have asp := QuadraticAbc.aspect_ratio_of_not_avoids_11 ha hab hc hn hg hno
  have ar : 8*a ≤ c := by omega
  have small : x ≤ 1/8 := by
    apply (div_le_iff₀ cp).mpr
    have : (8:ℝ)*a ≤ c := by exact_mod_cast ar
    linarith
  obtain ⟨e,he,h8,wl,hd,ht⟩ := SingletonFifth.small (div_pos ap cp) (div_pos bp cp) small
    (SingletonFifth.ratio_chart ha hab hc hn hno ax bw)
  change e^8=x^5 at h8
  have scaled {y : ℝ} (hy : |y| ≤ 2*e) : |(c:ℝ)*y|^8 ≤ 2^8*(a:ℝ)^5*c^3 := calc
    _ = (c:ℝ)^8*|y|^8 := by rw [abs_mul,abs_of_pos cp,mul_pow]
    _ ≤ (c:ℝ)^8*(2*e)^8 := by gcongr
    _ = 2^8*((c:ℝ)*x)^5*c^3 := by rw [mul_pow (2:ℝ),h8]; ring
    _ = _ := by rw [←ax]
  have hd' := scaled hd
  have ht' := scaled ht
  rw [mul_sub,mul_one,←bw] at hd'
  rw [mul_sub,mul_one,mul_add,←ax,←bw] at ht'
  have cb : (c:ℝ) ≤ 2*b := by
    have := mul_le_mul_of_nonneg_left wl cp.le
    linarith only [bw,this,cp]
  refine ⟨?_,by omega,?_,?_⟩
  · apply (Nat.cast_le (α := ℝ)).mp
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_natAbs,Int.cast_abs,abs_of_pos bp,abs_of_pos cp] using cb
  · apply (Nat.cast_le (α := ℝ)).mp
    simpa only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_natAbs,Int.cast_abs,Int.cast_sub,
      abs_of_pos ap,abs_of_pos cp] using hd'
  · apply (Nat.cast_le (α := ℝ)).mp
    simpa only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_natAbs,Int.cast_abs,Int.cast_sub,
      Int.cast_add,abs_of_pos ap,abs_of_pos cp] using ht'

private theorem combine {a b c T Q U g : ℕ} (A : 0<a) (C : 0<c)
    (bc : c ≤ 2*b) (ac : a ≤ c)
    (tau : T^8 ≤ 2^8*a^5*c^3) (diff : Q^8 ≤ 2^8*a^5*c^3)
    (sing : (a*b*c)^2 ≤ 6075*T^3*U^4)
    (share : g^8 ≤ Q^3) (prod : U ≤ a*g) :
    c^7 ≤ 10^16*a^7*U^5 := by
  have lower : a^2*c^4 ≤ 4*6075*T^3*U^4 := calc
    _ = (a*c)^2*c^2 := by ring
    _ ≤ (a*c)^2*(2*b)^2 := by gcongr
    _ = 4*(a*b*c)^2 := by ring
    _ ≤ 4*(6075*T^3*U^4) := Nat.mul_le_mul_left _ sing
    _ = _ := by ring
  have lhs : a*c^23 ≤ (32*6075)^8*U^32 := by
    apply (Nat.mul_le_mul_right_iff (show 0<a^15*c^9 by positivity)).mp
    calc
      _ = (a^2*c^4)^8 := by ring
      _ ≤ (4*6075*T^3*U^4)^8 := Nat.pow_le_pow_left lower 8
      _ = (4*6075)^8*(T^8)^3*U^32 := by ring
      _ ≤ (4*6075)^8*(2^8*a^5*c^3)^3*U^32 := by gcongr
      _ = _ := by ring
  have rhs : U^64 ≤ 2^24*a^79*c^9 := calc
    _ ≤ (a*g)^64 := Nat.pow_le_pow_left prod 64
    _ = a^64*(g^8)^8 := by ring
    _ ≤ a^64*(Q^3)^8 := by gcongr
    _ = a^64*(Q^8)^3 := by ring
    _ ≤ a^64*(2^8*a^5*c^3)^3 := by gcongr
    _ = _ := by ring
  have mix : c^226 ≤ (32*6075)^88*2^72*a^226*U^160 := by
    apply (Nat.mul_le_mul_right_iff (show 0<a^11*c^27 by positivity)).mp
    calc
      _ = (a*c^23)^11 := by ring
      _ ≤ ((32*6075)^8*U^32)^11 := Nat.pow_le_pow_left lhs 11
      _ = (32*6075)^88*U^160*(U^64)^3 := by ring
      _ ≤ (32*6075)^88*U^160*(2^24*a^79*c^9)^3 := by gcongr
      _ = _ := by ring
  apply (Nat.pow_le_pow_iff_left (by decide : 32≠0)).mp
  apply (Nat.mul_le_mul_right_iff (show 0<a^2 by positivity)).mp
  calc
    (c^7)^32*a^2 ≤ (c^7)^32*c^2 := by gcongr
    _ = c^226 := by ring
    _ ≤ (32*6075)^88*2^72*a^226*U^160 := mix
    _ ≤ (10^16)^32*a^226*U^160 := by
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_right
      decide
    _ = _ := by ring

/-- The seventh power of the aspect ratio is controlled by the fifth
power of the product of all pair gcds in a primitive eleven-colour obstruction. -/
theorem height {a b c : ℤ} (ha : 0<a) (hab : a≤b) (hc : 0<c)
    (hn : NonRadoThree a b (-c)) (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs=1)
    (hno : ¬AvoidsThree a b (-c) 11) :
    c.natAbs^7 ≤ 10^16*a.natAbs^7*(pairProduct a.natAbs b.natAbs c.natAbs)^5 := by
  have A := Int.natAbs_pos.mpr ha.ne'
  have B := Int.natAbs_pos.mpr (ha.trans_le hab).ne'
  have C := Int.natAbs_pos.mpr hc.ne'
  have T := Int.natAbs_pos.mpr hn.h₁₂₃
  have Q := Int.natAbs_pos.mpr hn.h₂₃
  simp only [←sub_eq_add_neg] at T Q
  have upos := Nat.mul_pos (Nat.mul_pos (Nat.gcd_pos_of_pos_left b.natAbs A)
    (Nat.gcd_pos_of_pos_left c.natAbs A)) (Nat.gcd_pos_of_pos_left c.natAbs B)
  change 0<pairProduct a.natAbs b.natAbs c.natAbs at upos
  have total := total_divisor hn (by simpa using hg) hno
  have shared := shared_divisor hn (by simpa using hg) hno
  simp only [Int.natAbs_neg,←sub_eq_add_neg] at total shared
  obtain ⟨bc,ac,diff,tau⟩ := windows ha hab hc hn hg hno
  apply combine A C bc ac tau diff (Nat.le_of_dvd (by positivity) total)
    (Nat.le_of_dvd (by positivity) shared)
  have cop : (a.natAbs.gcd b.natAbs).Coprime (a.natAbs.gcd c.natAbs) := by
    apply Nat.dvd_one.mp
    rw [←hg]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left ..) ((Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_right ..))
  exact Nat.mul_le_mul_right _ (Nat.le_of_dvd A
    (cop.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..)))

end TruthMines.RadoBoundedness.SharedCancellationHeight
