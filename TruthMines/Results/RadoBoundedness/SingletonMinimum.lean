module

public import TruthMines.Results.RadoBoundedness.CoefficientHeight
public import TruthMines.Results.RadoBoundedness.SingletonPowers

/-!
# Minimum coefficient under the singleton divisibility constraint

For a primitive non-Rado triple with cubefree singleton prime powers, failure
of an eleven-colouring forces one coefficient to have magnitude at most six.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness

private theorem superadditive_monotone {a b c u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : a+b ≤ c) (hcu : c ≤ u)
    (hbound : ((a+b)*(u-a)*(u-b))^3*(u-a-b)*a^2 ≤ 48*(a*b*u)^4) :
    ((a+b)*(c-a)*(c-b))^3*(c-a-b)*a^2 ≤ 48*(a*b*c)^4 := by
  have hc0 : 0 < c := by linarith
  have hu : 0 < u := by linarith
  have h1 : u*(c-a) ≤ c*(u-a) := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hcu)]
  have h2 : c-b ≤ u-b := by linarith
  have h3 : u*(c-a-b) ≤ c*(u-a-b) := by
    nlinarith [mul_nonneg (add_nonneg ha.le hb.le) (sub_nonneg.mpr hcu)]
  have hcb : 0 ≤ c-b := by linarith
  have hua : 0 ≤ u-a := by linarith
  have hub : 0 ≤ u-b := by linarith
  have hprod := mul_le_mul (pow_le_pow_left₀
    (show 0 ≤ u*(c-a) by apply mul_nonneg hu.le; linarith) h1 3)
    (pow_le_pow_left₀ (show 0 ≤ c-b by linarith) h2 3)
    (by positivity : 0 ≤ (c-b)^3) (by positivity : 0 ≤ (c*(u-a))^3)
  have hprod' := mul_le_mul hprod h3
    (show 0 ≤ u*(c-a-b) by apply mul_nonneg hu.le; linarith)
    (by positivity : 0 ≤ (c*(u-a))^3*(u-b)^3)
  apply (mul_le_mul_iff_left₀ (pow_pos hu 4)).mp
  calc ((a+b)*(c-a)*(c-b))^3*(c-a-b)*a^2*u^4
      ≤ ((a+b)*(u-a)*(u-b))^3*(u-a-b)*a^2*c^4 := by
        convert mul_le_mul_of_nonneg_right hprod'
          (show 0 ≤ (a+b)^3*a^2 by positivity) using 1 <;>
          simp only [mul_pow, pow_succ u 3, pow_succ c 3, mul_assoc, mul_comm, mul_left_comm]
    _ ≤ 48*(a*b*u)^4*c^4 := by gcongr
    _ = _ := by simp only [mul_pow, mul_assoc, mul_comm, mul_left_comm]

private theorem superadditive_boundary {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    let a := x ^ 2
    let b := y ^ 2
    let u := (x+y)^2
    ((a+b)*(u-a)*(u-b))^3*(u-a-b)*a^2 ≤ 48*(a*b*u)^4 := by
  dsimp only
  have hy : 0 < y := hx.trans_le hxy
  have hxy1 : x^2 + y^2 ≤ y*(x+y) := by nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hxy)]
  have hxy2 : 4*((x+2*y)*(2*x+y)) ≤ 9*(x+y)^2 := by nlinarith [sq_nonneg (x-y)]
  have hbase : 2*(x^2+y^2)^3*((x+2*y)*(2*x+y))^3 ≤ 48*y^4*(x+y)^8 := by
    apply (mul_le_mul_iff_right₀ (show (0:ℝ)<64 by norm_num)).mp
    calc 64*(2*(x^2+y^2)^3*((x+2*y)*(2*x+y))^3) =
        2*(x^2+y^2)^3*(4*((x+2*y)*(2*x+y)))^3 := by ring
      _ ≤ 2*(y*(x+y))^3*(9*(x+y)^2)^3 := by gcongr
      _ = 1458*y^3*(x+y)^8*(x+y) := by ring
      _ ≤ 1458*y^3*(x+y)^8*(2*y) := by gcongr; linarith
      _ ≤ 64*(48*y^4*(x+y)^8) := by
        nlinarith [mul_nonneg (pow_nonneg hy.le 4) (pow_nonneg (by linarith : 0≤x+y) 8)]
  convert mul_le_mul_of_nonneg_right hbase (show 0 ≤ x^8*y^4 by positivity) using 1 <;> ring

private theorem superadditive_bound {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hc : a+b ≤ c) (hcap : c < Real.sqrt (a*c) + Real.sqrt (b*c)) :
    ((a+b)*(c-a)*(c-b))^3*(c-a-b)*a^2 ≤ 48*(a*b*c)^4 := by
  have hb : 0 < b := ha.trans_le hab
  have hc0 : 0 < c := by linarith
  let u := (Real.sqrt a + Real.sqrt b)^2
  have hcu : c ≤ u := by
    rw [Real.sqrt_mul ha.le, Real.sqrt_mul hb.le, ← add_mul] at hcap
    have hsc := Real.sq_sqrt hc0.le
    have hsc0 := Real.sqrt_pos.mpr hc0
    have hr : Real.sqrt c ≤ Real.sqrt a + Real.sqrt b := by
      apply (mul_le_mul_iff_left₀ hsc0).mp
      nlinarith
    calc c = (Real.sqrt c)^2 := hsc.symm
      _ ≤ u := pow_le_pow_left₀ hsc0.le hr 2
  have hbound := superadditive_boundary (Real.sqrt_pos.mpr ha) (Real.sqrt_le_sqrt hab)
  simp only [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le] at hbound
  change ((a+b)*(u-a)*(u-b))^3*(u-a-b)*a^2 ≤ 48*(a*b*u)^4 at hbound
  exact superadditive_monotone ha hb hc hcu hbound

private theorem alternating_bound {a b c : ℝ} (ha : 0 < a) (hac : a < c) (hcb : c < b)
    (hcap : c < Real.sqrt (a*c) + c^2/b) :
    ((a+b)*(c-a)*(b-c))^3*(a+b-c)*a^2 ≤ 48*(a*b*c)^4 := by
  have hc : 0 < c := ha.trans hac
  have hb : 0 < b := hc.trans hcb
  let R := Real.sqrt (a*c)
  have hr : 0 < R := Real.sqrt_pos.mpr (mul_pos ha hc)
  have hr2 : R^2 = a*c := Real.sq_sqrt (mul_nonneg ha.le hc.le)
  have hRge : a ≤ R := (Real.le_sqrt ha.le (by positivity)).mpr (by
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hac.le)])
  have ham : 2*R ≤ a+c := by
    rw [show R = Real.sqrt a * Real.sqrt c by exact Real.sqrt_mul ha.le c]
    nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt c), Real.sq_sqrt ha.le, Real.sq_sqrt hc.le]
  change c < R+c^2/b at hcap
  have hp := mul_lt_mul_of_pos_right hcap hb
  rw [add_mul, div_mul_cancel₀ _ hb.ne'] at hp
  have hD : (a+b)*(c-a) ≤ (5/2)*c^2 := by
    nlinarith [mul_le_mul_of_nonneg_right ham hb.le, sq_nonneg (2*a-c)]
  have hgap : (b-c)*c ≤ b*R := by linarith
  have hT : (a+b-c)*c ≤ 2*b*R := by
    nlinarith [mul_le_mul hRge hcb.le hc.le hr.le]
  have hd := mul_le_mul hD hgap (mul_nonneg (sub_nonneg.mpr hcb.le) hc.le) (by positivity)
  have hpos : 0 ≤ (a+b)*(c-a)*((b-c)*c) :=
    mul_nonneg (mul_nonneg (add_nonneg ha.le hb.le) (sub_nonneg.mpr hac.le))
      (mul_nonneg (sub_nonneg.mpr hcb.le) hc.le)
  have hh := mul_le_mul (pow_le_pow_left₀ hpos hd 3) hT
    (mul_nonneg (show 0 ≤ a+b-c by linarith) hc.le) (by positivity)
  apply (mul_le_mul_iff_left₀ (pow_pos hc 4)).mp
  calc ((a+b)*(c-a)*(b-c))^3*(a+b-c)*a^2*c^4
      ≤ ((5/2)*c^2*(b*R))^3*(2*b*R)*a^2 := by
        convert mul_le_mul_of_nonneg_right hh (sq_nonneg a) using 1; ring
    _ = (125/4)*(a*b*c)^4*c^4 := by
      calc _ = (125/4)*c^6*b^4*(R^2)^2*a^2 := by ring
        _ = _ := by rw [hr2]; ring
    _ ≤ _ := by gcongr; norm_num


private theorem arch_product_bound {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c)
    (hac : a ≠ c) (hbc : b ≠ c) (hcap : c < archWeightCap a c + archWeightCap b c) :
    ((a+b) * |a-c| * |b-c|)^3 * |a+b-c| * (min a c)^2 ≤ 48*(a*b*c)^4 := by
  have hb : 0 < b := ha.trans_le hab
  rcases lt_or_gt_of_ne hac with h | h
  · rw [min_eq_left h.le, abs_of_nonpos (sub_nonpos.mpr h.le), neg_sub]
    rcases lt_or_gt_of_ne hbc with hb' | hb'
    · rw [abs_of_nonpos (sub_nonpos.mpr hb'.le), neg_sub]
      simp only [archWeightCap, h, hb', ↓reduceIte] at hcap
      by_cases hsup : a+b ≤ c
      · rw [abs_of_nonpos (sub_nonpos.mpr hsup)]
        convert superadditive_bound ha hab hsup hcap using 1; ring
      · have hd : 0 ≤ c-b := sub_nonneg.mpr hb'.le
        have ht : 0 ≤ a+b-c := by linarith
        rw [abs_of_nonneg ht]
        calc ((a+b)*(c-a)*(c-b))^3*(a+b-c)*a^2
            ≤ ((2*b)*c*a)^3*a*a^2 := by
              gcongr <;> linarith
          _ = 8*(a*b*c)^3*(a^2*a) := by ring
          _ ≤ 8*(a*b*c)^3*(a*b*c) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            calc a^2*a = a*a*a := by ring
              _ ≤ a*b*c := by gcongr
          _ ≤ _ := by nlinarith [pow_nonneg (mul_nonneg (mul_nonneg ha.le hb.le) hc.le) 4]
    · rw [abs_of_nonneg (sub_nonneg.mpr hb'.le), abs_of_nonneg (by linarith)]
      simp only [archWeightCap, h, not_lt.mpr hb'.le, ↓reduceIte] at hcap
      exact alternating_bound ha h hb' hcap
  · have hcb := h.trans_le hab
    rw [min_eq_right h.le, abs_of_nonneg (sub_nonneg.mpr h.le),
      abs_of_nonneg (sub_nonneg.mpr hcb.le), abs_of_nonneg (by linarith)]
    simp only [archWeightCap, not_lt.mpr h.le, not_lt.mpr hcb.le, ↓reduceIte] at hcap
    field_simp at hcap
    have hd : (a-c)*b ≤ a*c := by
      apply (mul_le_mul_iff_left₀ hc).mp
      nlinarith
    have hD : (a+b)*(a-c)*(b-c) ≤ 2*(a*b*c) := calc
      _ ≤ (2*b)*(a-c)*b := by gcongr <;> linarith
      _ = (2*b)*((a-c)*b) := by ring
      _ ≤ (2*b)*(a*c) := by gcongr
      _ = _ := by ring
    have hT : a+b-c ≤ 2*b := by linarith
    calc ((a+b)*(a-c)*(b-c))^3*(a+b-c)*c^2 ≤ (2*(a*b*c))^3*(2*b)*c^2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg c)
          exact mul_le_mul (pow_le_pow_left₀
            (mul_nonneg (mul_nonneg (add_nonneg ha.le hb.le) (sub_nonneg.mpr h.le))
              (sub_nonneg.mpr hcb.le)) hD 3) hT (by linarith) (by positivity)
      _ = 16*(a*b*c)^3*(b*c*c) := by ring
      _ ≤ 16*(a*b*c)^3*(a*b*c) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [mul_comm a b]
        gcongr
      _ ≤ _ := by nlinarith [pow_nonneg (mul_nonneg (mul_nonneg ha.le hb.le) hc.le) 4]

private theorem minimum_sq_bound {a b c : ℤ} {E : ℕ}
    (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hNR : NonRadoThree a b (-c))
    (hno : ¬ AvoidsThree a b (-c) 11) (hE : 0 < E)
    (hd : (a.natAbs * b.natAbs * (-c).natAbs)^4 ∣
      ((a+b).natAbs * (a + -c).natAbs * (b + -c).natAbs)^3 * (a+b + -c).natAbs * E^4) :
    (min a c)^2 ≤ 48*(E:ℤ)^4 := by
  have hcap := arch_weight_cap_sum_of_not_avoids_11 ha (ha.trans_le hab) hc
    (by have := hNR.h₁₃; omega) (by have := hNR.h₂₃; omega) hno
  have hbound := arch_product_bound (Int.cast_pos.mpr ha) (by exact_mod_cast hab)
    (Int.cast_pos.mpr hc) (by exact_mod_cast (show a ≠ c by have := hNR.h₁₃; omega))
    (by exact_mod_cast (show b ≠ c by have := hNR.h₂₃; omega)) hcap
  have hab' := Int.natAbs_pos.mpr hNR.h₁₂
  have hac' := Int.natAbs_pos.mpr hNR.h₁₃
  have hbc' := Int.natAbs_pos.mpr hNR.h₂₃
  have ht := Int.natAbs_pos.mpr hNR.h₁₂₃
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast ha.trans_le hab
  have hc' : (0:ℝ) < c := by exact_mod_cast hc
  have hle := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_dvd (by positivity) hd)
  simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs, Int.cast_add,
    Int.cast_neg, abs_neg, abs_of_pos (Int.cast_pos.mpr ha),
    abs_of_pos (Int.cast_pos.mpr (ha.trans_le hab)), abs_of_pos (Int.cast_pos.mpr hc),
    abs_of_pos (add_pos ha' hb')] at hle
  have hE' : (0:ℝ) < E := by exact_mod_cast hE
  have hf := mul_le_mul_of_nonneg_right hle (sq_nonneg (min (a:ℝ) c))
  have hf' := mul_le_mul_of_nonneg_right hbound (show 0 ≤ (E:ℝ)^4 by positivity)
  simp only [sub_eq_add_neg] at hf'
  have hm : (min (a:ℝ) c)^2 ≤ 48*(E:ℝ)^4 := by
    apply (mul_le_mul_iff_right₀ (show 0 < ((a:ℝ)*b*c)^4 by positivity)).mp
    linarith
  exact_mod_cast hm

/-- If a primitive, non-Rado positive-coefficient equation `ax + by = cz`
has no avoiding eleven-colouring and all singleton prime powers are cubefree,
then one coefficient is at most six. -/
theorem minimum_le_six_of_cubefree_singletons {a b c : ℤ}
    (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hNR : NonRadoThree a b (-c))
    (hgcd : Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1)
    (hsmall : CubefreeSingletons a b (-c)) (hno : ¬ AvoidsThree a b (-c) 11) :
    min a c ≤ 6 := by
  have hd := cubefree_singleton_dvd_of_not_avoids_11 hNR (by simpa using hgcd) hsmall hno
  have hm := minimum_sq_bound (E := 1) ha hab hc hNR hno (by decide) (by simpa using hd)
  norm_num at hm
  by_contra! hn
  nlinarith [mul_nonneg (show 0 ≤ min a c - 7 by omega) (show 0 ≤ min a c + 7 by omega)]

/-- The reduced denominator of the product of the pair sums divided by
the coefficient product bounds the minimum of every eleven-colour obstruction. -/
theorem minimum_sq_le_denominator_of_not_avoids_11 {a b c : ℤ}
    (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hNR : NonRadoThree a b (-c))
    (hgcd : Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1)
    (hno : ¬ AvoidsThree a b (-c) 11) :
    let Z := a.natAbs * b.natAbs * c.natAbs
    let D := (a+b).natAbs * (a-c).natAbs * (b-c).natAbs
    (min a c)^2 ≤ 48*((Z / Nat.gcd Z D : ℕ):ℤ)^4 := by
  intro Z D
  let E := Z / Nat.gcd Z D
  have ha' := Int.natAbs_pos.mpr hNR.h₁
  have hb' := Int.natAbs_pos.mpr hNR.h₂
  have hc' := Int.natAbs_pos.mpr hc.ne'
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hfactor : Nat.gcd Z D * E = Z := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hE : 0 < E := Nat.pos_of_ne_zero fun he =>
    hZ.ne' (by simpa [he] using hfactor.symm)
  have hcover : Z ∣ D*E := by
    obtain ⟨k,hk⟩ := Nat.gcd_dvd_right Z D
    exact ⟨k, calc D*E = (Nat.gcd Z D * k)*E := congrArg (· * E) hk
              _ = (Nat.gcd Z D * E)*k := Nat.mul_right_comm _ _ _
              _ = Z*k := by rw [hfactor]⟩
  apply minimum_sq_bound ha hab hc hNR hno hE
  apply pair_sum_denominator_dvd_of_not_avoids_11 hNR (by simpa using hgcd) hE hno
  simpa [Z, D, sub_eq_add_neg] using hcover

end TruthMines.RadoBoundedness
