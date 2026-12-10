import TruthMines.RealGrothendieckConstant.DoublyPeriodicKernel

/-!
# Fourth-Order Unit-Circle Tail Bounds for the Doubly-Periodic Five-Variable Kernel

This module proves certified fourth-order unit-circle tail bounds for
`multiGaussianPolyCoeff doublyPeriodicShift pengPreprocessorPoly`, combining:

* `trigBall12`: 12-step integer fixed-point (`S = 2³⁰`) double-angle enclosure of `circleExp t`
  from `Real.cos_bound` and `Real.sin_bound`,
* `expNegHiS`: rational Padé-power upper bound on `Real.exp (-x)` from
  `Real.sum_le_exp_of_nonneg`,
* `integral_even_box_markov_gaussianReal_le`: 165-box + degree-24 Gaussian Markov moment enclosure
  certifying all eleven 1D Gaussian moments of `innerPeriodicWaveDeriv`,
* `auxPartTerms` and `outerSmoothedJet`: structural multi-coordinate `HasAuxDerivChain` and
  joint-`s` `w`-conditional Gaussian square-completion bounds across eight interior radii,
* 512-panel first-quadrant integration on `[0, π / 2]` via
  `odd_tail_le_of_near_one_radial_fourth_deriv_bound`.
-/

set_option autoImplicit false

namespace TruthMines.RealGrothendieckConstant

open MeasureTheory ProbabilityTheory Real Filter
open scoped Topology BigOperators ENNReal NNReal

noncomputable section

/-! ## Fixed-Point Scale `S = 2³⁰` and Elementary Arithmetic Enclosures -/

/-- Fixed-point scale `S = 2³⁰ = 1,073,741,824` used by integer interval verifiers. -/
def tailScale : ℕ := 1073741824

lemma tailScale_pos : 0 < tailScale := by decide

lemma tailScale_real_pos : (0 : ℝ) < (tailScale : ℝ) :=
  Nat.cast_pos.mpr tailScale_pos

def tailMulHi (a b : ℕ) : ℕ := (1073741823 + a * b) / tailScale

def tailMulLo (a b : ℕ) : ℕ := (a * b) / tailScale

def isqrtHi (n : ℕ) : ℕ := if n = 0 then 0 else Nat.sqrt n + 1

def sqrtSHi (aS : ℕ) : ℕ := isqrtHi (aS * tailScale)

lemma nat_div_le_real_div (a b : ℕ) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  by_cases hb : b = 0
  · subst hb; simp
  · have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)
    rw [le_div_iff₀ hb_pos]
    exact_mod_cast Nat.div_mul_le_self a b

lemma real_div_le_nat_ceil_div {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  have hb_real : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [div_le_iff₀ hb_real]
  have hnat : a ≤ ((a + b - 1) / b) * b := by
    have hdiv : b * ((a + b - 1) / b) + (a + b - 1) % b = a + b - 1 :=
      Nat.div_add_mod (a + b - 1) b
    have hmod : (a + b - 1) % b < b := Nat.mod_lt _ hb
    rw [Nat.mul_comm]
    omega
  exact_mod_cast hnat

lemma tailMulHi_sound {x y : ℝ} {a b : ℕ}
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ≤ (a : ℝ) / (tailScale : ℝ)) (hy : y ≤ (b : ℝ) / (tailScale : ℝ)) :
    x * y ≤ (tailMulHi a b : ℝ) / (tailScale : ℝ) := by
  have hS : (0 : ℝ) < (tailScale : ℝ) := tailScale_real_pos
  calc
    x * y ≤ ((a : ℝ) / (tailScale : ℝ)) * ((b : ℝ) / (tailScale : ℝ)) :=
      mul_le_mul hx hy hy0 (hx0.trans hx)
    _ = (((a * b : ℕ) : ℝ) / (tailScale : ℝ)) / (tailScale : ℝ) := by
      push_cast; ring
    _ ≤ (tailMulHi a b : ℝ) / (tailScale : ℝ) := by
      unfold tailMulHi
      have hcomm : 1073741823 + a * b = a * b + tailScale - 1 := by unfold tailScale; omega
      rw [hcomm]
      exact div_le_div_of_nonneg_right (real_div_le_nat_ceil_div tailScale_pos) (le_of_lt hS)

lemma tailMulLo_sound {x : ℝ} {a : ℕ}
    (hx : ((a : ℝ) / (tailScale : ℝ)) ≤ x) (ha_nn : 0 ≤ (a : ℝ) / (tailScale : ℝ)) :
    (tailMulLo a a : ℝ) / (tailScale : ℝ) ≤ x ^ 2 := by
  have hS : (0 : ℝ) < (tailScale : ℝ) := tailScale_real_pos
  calc
    (tailMulLo a a : ℝ) / (tailScale : ℝ)
        ≤ (((a * a : ℕ) : ℝ) / (tailScale : ℝ)) / (tailScale : ℝ) := by
          unfold tailMulLo
          exact div_le_div_of_nonneg_right (nat_div_le_real_div _ _) (le_of_lt hS)
    _ = ((a : ℝ) / (tailScale : ℝ)) ^ 2 := by push_cast; ring
    _ ≤ x ^ 2 := sq_le_sq' (by linarith) hx

lemma isqrtHi_sq_ge (n : ℕ) : n ≤ (isqrtHi n) ^ 2 := by
  unfold isqrtHi
  split_ifs with h
  · subst h; simp
  · rw [sq]; exact le_of_lt (Nat.lt_succ_sqrt n)

lemma sqrtSHi_sound {x : ℝ} {aS : ℕ} (hx : x ≤ (aS : ℝ) / (tailScale : ℝ)) :
    √x ≤ (sqrtSHi aS : ℝ) / (tailScale : ℝ) := by
  have hS : (0 : ℝ) < (tailScale : ℝ) := tailScale_real_pos
  by_cases hx0 : x ≤ 0
  · rw [Real.sqrt_eq_zero_of_nonpos hx0]
    positivity
  · push Not at hx0
    rw [Real.sqrt_le_left (by positivity)]
    calc
      x ≤ (aS : ℝ) / (tailScale : ℝ) := hx
      _ = ((aS * tailScale : ℕ) : ℝ) / ((tailScale : ℝ) ^ 2) := by
            push_cast; field_simp [ne_of_gt hS]
      _ ≤ (((sqrtSHi aS) ^ 2 : ℕ) : ℝ) / ((tailScale : ℝ) ^ 2) := by
            unfold sqrtSHi
            exact div_le_div_of_nonneg_right
              (Nat.cast_le.mpr (isqrtHi_sq_ge (aS * tailScale))) (by positivity)
      _ = ((sqrtSHi aS : ℝ) / (tailScale : ℝ)) ^ 2 := by push_cast; ring

/-- Integer upper bound on `tailScale * Real.exp (-xn / xd)` (`0 < xd`). -/
def expNegHiS (xn xd : ℕ) : ℕ :=
  let yd := 16 * xd
  let y2n := xn * xn
  let y2d := yd * yd
  let pLo :=
    tailScale +
    (tailScale * xn) / yd +
    (tailScale * y2n) / (2 * y2d) +
    (tailScale * xn * y2n) / (6 * yd * y2d) +
    (tailScale * y2n * y2n) / (24 * y2d * y2d)
  let c0 := (tailScale * tailScale + pLo - 1) / pLo
  let c1 := tailMulHi c0 c0
  let c2 := tailMulHi c1 c1
  let c3 := tailMulHi c2 c2
  tailMulHi c3 c3

theorem exp_neg_le_expNegHiS (xn xd : ℕ) (hxd : 0 < xd) :
    Real.exp (-(xn : ℝ) / (xd : ℝ)) ≤ (expNegHiS xn xd : ℝ) / (tailScale : ℝ) := by
  have hS : (0 : ℝ) < (tailScale : ℝ) := tailScale_real_pos
  let yd : ℕ := 16 * xd
  have hyd_pos : 0 < yd := by dsimp [yd]; omega
  have hyd_real : (0 : ℝ) < (yd : ℝ) := Nat.cast_pos.mpr hyd_pos
  let y : ℝ := (xn : ℝ) / (yd : ℝ)
  have hy_nn : 0 ≤ y := by positivity
  let pLo : ℕ :=
    tailScale +
    (tailScale * xn) / yd +
    (tailScale * (xn * xn)) / (2 * (yd * yd)) +
    (tailScale * xn * (xn * xn)) / (6 * yd * (yd * yd)) +
    (tailScale * (xn * xn) * (xn * xn)) / (24 * (yd * yd) * (yd * yd))
  have hpLo_pos : 0 < pLo := by
    have hle : tailScale ≤ pLo := by
      dsimp [pLo]; exact le_add_of_le_left (le_add_of_le_left (le_add_of_le_left (Nat.le_add_right _ _)))
    exact lt_of_lt_of_le tailScale_pos hle
  have hpLo_le_exp : (pLo : ℝ) / (tailScale : ℝ) ≤ Real.exp y := by
    have hsum := Real.sum_le_exp_of_nonneg hy_nn 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial] at hsum
    refine le_trans ?_ hsum
    have t1 : (((tailScale * xn) / yd : ℕ) : ℝ) / (tailScale : ℝ) ≤ y := by
      refine (div_le_div_of_nonneg_right (nat_div_le_real_div _ _) (le_of_lt hS)).trans ?_
      dsimp [y]; push_cast; field_simp [ne_of_gt hS]; rfl
    have t2 : (((tailScale * (xn * xn)) / (2 * (yd * yd)) : ℕ) : ℝ) / (tailScale : ℝ) ≤
        y ^ 2 / 2 := by
      refine (div_le_div_of_nonneg_right (nat_div_le_real_div _ _) (le_of_lt hS)).trans ?_
      dsimp [y]; push_cast; field_simp [ne_of_gt hS, ne_of_gt hyd_real]; ring_nf; rfl
    have t3 : (((tailScale * xn * (xn * xn)) / (6 * yd * (yd * yd)) : ℕ) : ℝ) / (tailScale : ℝ) ≤
        y ^ 3 / 6 := by
      refine (div_le_div_of_nonneg_right (nat_div_le_real_div _ _) (le_of_lt hS)).trans ?_
      dsimp [y]; push_cast; field_simp [ne_of_gt hS, ne_of_gt hyd_real]; ring_nf; rfl
    have t4 : (((tailScale * (xn * xn) * (xn * xn)) / (24 * (yd * yd) * (yd * yd)) : ℕ) : ℝ) /
        (tailScale : ℝ) ≤ y ^ 4 / 24 := by
      refine (div_le_div_of_nonneg_right (nat_div_le_real_div _ _) (le_of_lt hS)).trans ?_
      dsimp [y]; push_cast; field_simp [ne_of_gt hS, ne_of_gt hyd_real]; ring_nf; rfl
    have hsplit : (pLo : ℝ) / (tailScale : ℝ) =
        1 + (((tailScale * xn) / yd : ℕ) : ℝ) / (tailScale : ℝ) +
        (((tailScale * (xn * xn)) / (2 * (yd * yd)) : ℕ) : ℝ) / (tailScale : ℝ) +
        (((tailScale * xn * (xn * xn)) / (6 * yd * (yd * yd)) : ℕ) : ℝ) / (tailScale : ℝ) +
        (((tailScale * (xn * xn) * (xn * xn)) / (24 * (yd * yd) * (yd * yd)) : ℕ) : ℝ) /
          (tailScale : ℝ) := by
      dsimp [pLo]
      simp only [Nat.cast_add]
      field_simp [ne_of_gt hS]
    rw [hsplit]
    norm_num at *
    linarith
  let c0 : ℕ := (tailScale * tailScale + pLo - 1) / pLo
  have hexp_neg_y : Real.exp (-y) ≤ (c0 : ℝ) / (tailScale : ℝ) := by
    rw [Real.exp_neg]
    have hp_real : (0 : ℝ) < (pLo : ℝ) / (tailScale : ℝ) := by positivity
    calc
      (Real.exp y)⁻¹ ≤ ((pLo : ℝ) / (tailScale : ℝ))⁻¹ :=
        inv_anti₀ hp_real hpLo_le_exp
      _ = (((tailScale * tailScale : ℕ) : ℝ) / (pLo : ℝ)) / (tailScale : ℝ) := by
        push_cast; field_simp [ne_of_gt hS]
      _ ≤ (c0 : ℝ) / (tailScale : ℝ) :=
        div_le_div_of_nonneg_right (real_div_le_nat_ceil_div hpLo_pos) (le_of_lt hS)
  have h16 : Real.exp (-(xn : ℝ) / (xd : ℝ)) = (Real.exp (-y)) ^ 16 := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [y, yd]
    have hxd_ne : (xd : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hxd)
    push_cast
    field_simp [hxd_ne]
  rw [h16]
  let c1 := tailMulHi c0 c0
  let c2 := tailMulHi c1 c1
  let c3 := tailMulHi c2 c2
  have hc1 : (Real.exp (-y)) ^ 2 ≤ (c1 : ℝ) / (tailScale : ℝ) := by
    rw [sq]; exact tailMulHi_sound (Real.exp_nonneg _) (Real.exp_nonneg _) hexp_neg_y hexp_neg_y
  have hc2 : (Real.exp (-y)) ^ 4 ≤ (c2 : ℝ) / (tailScale : ℝ) := by
    have : (Real.exp (-y)) ^ 4 = (Real.exp (-y)) ^ 2 * (Real.exp (-y)) ^ 2 := by ring
    rw [this]; exact tailMulHi_sound (by positivity) (by positivity) hc1 hc1
  have hc3 : (Real.exp (-y)) ^ 8 ≤ (c3 : ℝ) / (tailScale : ℝ) := by
    have : (Real.exp (-y)) ^ 8 = (Real.exp (-y)) ^ 4 * (Real.exp (-y)) ^ 4 := by ring
    rw [this]; exact tailMulHi_sound (by positivity) (by positivity) hc2 hc2
  have hc4 : (Real.exp (-y)) ^ 16 ≤ (tailMulHi c3 c3 : ℝ) / (tailScale : ℝ) := by
    have : (Real.exp (-y)) ^ 16 = (Real.exp (-y)) ^ 8 * (Real.exp (-y)) ^ 8 := by ring
    rw [this]; exact tailMulHi_sound (by positivity) (by positivity) hc3 hc3
  exact hc4

/-! ## Complex Fixed-Point Ball Multiplication and `trigBall12` -/

/-- Fixed-point box enclosure `|S * z.re - c| ≤ r` and `|S * z.im - s| ≤ r`. -/
def ComplexBallS (z : ℂ) (b : ℤ × ℤ × ℕ) : Prop :=
  |(tailScale : ℝ) * z.re - (b.1 : ℝ)| ≤ (b.2.2 : ℝ) ∧
  |(tailScale : ℝ) * z.im - (b.2.1 : ℝ)| ≤ (b.2.2 : ℝ)

def cMulBall (b₁ b₂ : ℤ × ℤ × ℕ) : ℤ × ℤ × ℕ :=
  let c₁ := b₁.1; let s₁ := b₁.2.1; let r₁ := b₁.2.2
  let c₂ := b₂.1; let s₂ := b₂.2.1; let r₂ := b₂.2.2
  let S_int : ℤ := (tailScale : ℤ)
  let cn := (c₁ * c₂ - s₁ * s₂) / S_int
  let sn := (c₁ * s₂ + s₁ * c₂) / S_int
  let errNum : ℕ :=
    r₁ * (c₂.natAbs + s₂.natAbs + 2 * r₂) + r₂ * (c₁.natAbs + s₁.natAbs)
  let rn := (errNum + tailScale - 1) / tailScale + 1
  (cn, sn, rn)

private lemma int_ediv_approx (a : ℤ) :
    |(a : ℝ) / (tailScale : ℝ) - ((a / (tailScale : ℤ) : ℤ) : ℝ)| ≤ 1 := by
  let S_int : ℤ := (tailScale : ℤ)
  have hS_int : (0 : ℤ) < S_int := by decide
  have hS_real : (0 : ℝ) < (tailScale : ℝ) := tailScale_real_pos
  have hdiv : S_int * (a / S_int) + a % S_int = a := Int.mul_ediv_add_emod a S_int
  have hmod0 : 0 ≤ a % S_int := Int.emod_nonneg a (ne_of_gt hS_int)
  have hmod1 : a % S_int < S_int := Int.emod_lt_of_pos a hS_int
  have hdiff : (a : ℝ) / (tailScale : ℝ) - ((a / S_int : ℤ) : ℝ) =
      ((a % S_int : ℤ) : ℝ) / (tailScale : ℝ) := by
    have hcast : ((S_int : ℝ) * ((a / S_int : ℤ) : ℝ)) + ((a % S_int : ℤ) : ℝ) = (a : ℝ) := by
      exact_mod_cast hdiv
    have hS_eq : (S_int : ℝ) = (tailScale : ℝ) := by dsimp [S_int]; norm_cast
    rw [hS_eq] at hcast
    field_simp [ne_of_gt hS_real]
    linarith
  rw [hdiff, abs_of_nonneg (div_nonneg (by exact_mod_cast hmod0) (le_of_lt hS_real)),
    div_le_one hS_real]
  exact_mod_cast le_of_lt hmod1

private lemma prod_diff_abs_le {X₁ X₂ c₁ c₂ r₁ r₂ : ℝ}
    (h₁ : |X₁ - c₁| ≤ r₁) (h₂ : |X₂ - c₂| ≤ r₂) :
    |X₁ * X₂ - c₁ * c₂| ≤ r₁ * (|c₂| + r₂) + r₂ * |c₁| := by
  have hr₁ : 0 ≤ r₁ := (abs_nonneg _).trans h₁
  have hx₂ : |X₂| ≤ |c₂| + r₂ := by
    calc |X₂| = |(X₂ - c₂) + c₂| := by ring_nf
      _ ≤ |X₂ - c₂| + |c₂| := abs_add_le _ _
      _ ≤ |c₂| + r₂ := by linarith
  calc
    |X₁ * X₂ - c₁ * c₂| = |(X₁ - c₁) * X₂ + c₁ * (X₂ - c₂)| := by ring_nf
    _ ≤ |(X₁ - c₁) * X₂| + |c₁ * (X₂ - c₂)| := abs_add_le _ _
    _ = |X₁ - c₁| * |X₂| + |c₁| * |X₂ - c₂| := by rw [abs_mul, abs_mul]
    _ ≤ r₁ * (|c₂| + r₂) + |c₁| * r₂ :=
        add_le_add (mul_le_mul h₁ hx₂ (abs_nonneg _) hr₁)
          (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))
    _ = r₁ * (|c₂| + r₂) + r₂ * |c₁| := by ring

theorem cMulBall_sound {z₁ z₂ : ℂ} {b₁ b₂ : ℤ × ℤ × ℕ}
    (h₁ : ComplexBallS z₁ b₁) (h₂ : ComplexBallS z₂ b₂) :
    ComplexBallS (z₁ * z₂) (cMulBall b₁ b₂) := by
  rcases b₁ with ⟨c₁, s₁, r₁⟩
  rcases b₂ with ⟨c₂, s₂, r₂⟩
  rcases h₁ with ⟨hre₁, him₁⟩
  rcases h₂ with ⟨hre₂, him₂⟩
  dsimp [ComplexBallS] at hre₁ him₁ hre₂ him₂
  have hS : (0 : ℝ) < (tailScale : ℝ) := tailScale_real_pos
  let errNum : ℕ :=
    r₁ * (c₂.natAbs + s₂.natAbs + 2 * r₂) + r₂ * (c₁.natAbs + s₁.natAbs)
  have herr_eq : (errNum : ℝ) =
      (r₁ : ℝ) * (|(c₂ : ℝ)| + (r₂ : ℝ)) + (r₂ : ℝ) * |(c₁ : ℝ)| +
      ((r₁ : ℝ) * (|(s₂ : ℝ)| + (r₂ : ℝ)) + (r₂ : ℝ) * |(s₁ : ℝ)|) := by
    dsimp [errNum]
    have ha1 : ((c₁.natAbs : ℕ) : ℝ) = |(c₁ : ℝ)| := by
      rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
    have ha2 : ((s₁.natAbs : ℕ) : ℝ) = |(s₁ : ℝ)| := by
      rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
    have hb1 : ((c₂.natAbs : ℕ) : ℝ) = |(c₂ : ℝ)| := by
      rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
    have hb2 : ((s₂.natAbs : ℕ) : ℝ) = |(s₂ : ℝ)| := by
      rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
    push_cast
    rw [ha1, ha2, hb1, hb2]
    ring
  unfold ComplexBallS cMulBall
  dsimp only
  constructor
  · have hp1 := prod_diff_abs_le hre₁ hre₂
    have hp2 := prod_diff_abs_le him₁ him₂
    have hre_num :
        |(tailScale : ℝ) ^ 2 * (z₁ * z₂).re - ((c₁ * c₂ - s₁ * s₂ : ℤ) : ℝ)| ≤ (errNum : ℝ) := by
      have hrew : (tailScale : ℝ) ^ 2 * (z₁ * z₂).re - ((c₁ * c₂ - s₁ * s₂ : ℤ) : ℝ) =
          (((tailScale : ℝ) * z₁.re) * ((tailScale : ℝ) * z₂.re) - (c₁ : ℝ) * (c₂ : ℝ)) -
          (((tailScale : ℝ) * z₁.im) * ((tailScale : ℝ) * z₂.im) - (s₁ : ℝ) * (s₂ : ℝ)) := by
        simp [Complex.mul_re]; ring
      rw [hrew, herr_eq]
      exact (abs_sub _ _).trans (add_le_add hp1 hp2)
    have hdivS :
        |(tailScale : ℝ) * (z₁ * z₂).re - ((c₁ * c₂ - s₁ * s₂ : ℤ) : ℝ) / (tailScale : ℝ)| ≤
          (((errNum + tailScale - 1) / tailScale : ℕ) : ℝ) := by
      have h1 : |(tailScale : ℝ) * (z₁ * z₂).re - ((c₁ * c₂ - s₁ * s₂ : ℤ) : ℝ) / (tailScale : ℝ)| =
          |(tailScale : ℝ) ^ 2 * (z₁ * z₂).re - ((c₁ * c₂ - s₁ * s₂ : ℤ) : ℝ)| / (tailScale : ℝ) := by
        have hmul : (tailScale : ℝ) * (z₁ * z₂).re - ((c₁ * c₂ - s₁ * s₂ : ℤ) : ℝ) / (tailScale : ℝ) =
            ((tailScale : ℝ) ^ 2 * (z₁ * z₂).re - ((c₁ * c₂ - s₁ * s₂ : ℤ) : ℝ)) / (tailScale : ℝ) := by
          field_simp [ne_of_gt hS]
        rw [hmul, abs_div, abs_of_pos hS]
      rw [h1]
      exact (div_le_div_of_nonneg_right hre_num (le_of_lt hS)).trans
        (real_div_le_nat_ceil_div tailScale_pos)
    have hfl := int_ediv_approx (c₁ * c₂ - s₁ * s₂)
    calc
      |(tailScale : ℝ) * (z₁ * z₂).re - (((c₁ * c₂ - s₁ * s₂) / (tailScale : ℤ) : ℤ) : ℝ)|
          ≤ |(tailScale : ℝ) * (z₁ * z₂).re - ((c₁ * c₂ - s₁ * s₂ : ℤ) : ℝ) / (tailScale : ℝ)| +
            |((c₁ * c₂ - s₁ * s₂ : ℤ) : ℝ) / (tailScale : ℝ) -
              (((c₁ * c₂ - s₁ * s₂) / (tailScale : ℤ) : ℤ) : ℝ)| :=
            abs_sub_le _ _ _
      _ ≤ (((errNum + tailScale - 1) / tailScale : ℕ) : ℝ) + 1 := add_le_add hdivS hfl
      _ = ((((errNum + tailScale - 1) / tailScale + 1 : ℕ)) : ℝ) := by push_cast; ring
  · have hp1 := prod_diff_abs_le hre₁ him₂
    have hp2 := prod_diff_abs_le him₁ hre₂
    have him_num :
        |(tailScale : ℝ) ^ 2 * (z₁ * z₂).im - ((c₁ * s₂ + s₁ * c₂ : ℤ) : ℝ)| ≤ (errNum : ℝ) := by
      have hrew : (tailScale : ℝ) ^ 2 * (z₁ * z₂).im - ((c₁ * s₂ + s₁ * c₂ : ℤ) : ℝ) =
          (((tailScale : ℝ) * z₁.re) * ((tailScale : ℝ) * z₂.im) - (c₁ : ℝ) * (s₂ : ℝ)) +
          (((tailScale : ℝ) * z₁.im) * ((tailScale : ℝ) * z₂.re) - (s₁ : ℝ) * (c₂ : ℝ)) := by
        simp [Complex.mul_im]; ring
      rw [hrew, herr_eq]
      refine (abs_add_le _ _).trans ?_
      linarith
    have hdivS :
        |(tailScale : ℝ) * (z₁ * z₂).im - ((c₁ * s₂ + s₁ * c₂ : ℤ) : ℝ) / (tailScale : ℝ)| ≤
          (((errNum + tailScale - 1) / tailScale : ℕ) : ℝ) := by
      have h1 : |(tailScale : ℝ) * (z₁ * z₂).im - ((c₁ * s₂ + s₁ * c₂ : ℤ) : ℝ) / (tailScale : ℝ)| =
          |(tailScale : ℝ) ^ 2 * (z₁ * z₂).im - ((c₁ * s₂ + s₁ * c₂ : ℤ) : ℝ)| / (tailScale : ℝ) := by
        have hmul : (tailScale : ℝ) * (z₁ * z₂).im - ((c₁ * s₂ + s₁ * c₂ : ℤ) : ℝ) / (tailScale : ℝ) =
            ((tailScale : ℝ) ^ 2 * (z₁ * z₂).im - ((c₁ * s₂ + s₁ * c₂ : ℤ) : ℝ)) / (tailScale : ℝ) := by
          field_simp [ne_of_gt hS]
        rw [hmul, abs_div, abs_of_pos hS]
      rw [h1]
      exact (div_le_div_of_nonneg_right him_num (le_of_lt hS)).trans
        (real_div_le_nat_ceil_div tailScale_pos)
    have hfl := int_ediv_approx (c₁ * s₂ + s₁ * c₂)
    calc
      |(tailScale : ℝ) * (z₁ * z₂).im - (((c₁ * s₂ + s₁ * c₂) / (tailScale : ℤ) : ℤ) : ℝ)|
          ≤ |(tailScale : ℝ) * (z₁ * z₂).im - ((c₁ * s₂ + s₁ * c₂ : ℤ) : ℝ) / (tailScale : ℝ)| +
            |((c₁ * s₂ + s₁ * c₂ : ℤ) : ℝ) / (tailScale : ℝ) -
              (((c₁ * s₂ + s₁ * c₂) / (tailScale : ℤ) : ℤ) : ℝ)| :=
            abs_sub_le _ _ _
      _ ≤ (((errNum + tailScale - 1) / tailScale : ℕ) : ℝ) + 1 := add_le_add hdivS hfl
      _ = ((((errNum + tailScale - 1) / tailScale + 1 : ℕ)) : ℝ) := by push_cast; ring

def sqBallIter : ℕ → (ℤ × ℤ × ℕ) → (ℤ × ℤ × ℕ)
  | 0, b => b
  | k + 1, b => sqBallIter k (cMulBall b b)

lemma sqBallIter_sound : ∀ (k : ℕ) {z : ℂ} {b : ℤ × ℤ × ℕ},
    ComplexBallS z b → ComplexBallS (z ^ (2 ^ k)) (sqBallIter k b)
  | 0, z, b, hb => by simpa [sqBallIter] using hb
  | k + 1, z, b, hb => by
      have hsq : z ^ (2 ^ (k + 1)) = (z * z) ^ (2 ^ k) := by
        rw [pow_succ', pow_mul, sq]
      rw [hsq]
      exact sqBallIter_sound k (cMulBall_sound hb hb)

def trigBall12 (num den : ℕ) : ℤ × ℤ × ℕ :=
  let d12 : ℕ := 4096 * den
  let u2n : ℕ := num * num
  let u2d : ℕ := d12 * d12
  let c0 : ℤ := (tailScale : ℤ) - (((tailScale * u2n) / (2 * u2d) : ℕ) : ℤ)
  let s0 : ℤ := (((tailScale * num) / d12 : ℕ) : ℤ) -
      (((tailScale * num * u2n) / (6 * d12 * u2d) : ℕ) : ℤ)
  sqBallIter 12 (c0, s0, 2)

theorem trigBall12_sound {num den : ℕ} (hden : 0 < den) (hbd : num ≤ 4 * den) :
    ComplexBallS (circleExp ((num : ℝ) / (den : ℝ))) (trigBall12 num den) := by
  let d12 : ℕ := 4096 * den
  have hd12_pos : 0 < d12 := by dsimp [d12]; omega
  have hd12_real : (0 : ℝ) < (d12 : ℝ) := Nat.cast_pos.mpr hd12_pos
  let u : ℝ := (num : ℝ) / (d12 : ℝ)
  have hu_nn : 0 ≤ u := by positivity
  have hu_le : u ≤ 1 / 1024 := by
    dsimp [u, d12]
    rw [div_le_div_iff₀ hd12_real (by norm_num)]
    have h1 : (num : ℝ) ≤ 4 * (den : ℝ) := by exact_mod_cast hbd
    have h2 : ((4096 * den : ℕ) : ℝ) = 4096 * (den : ℝ) := by push_cast; ring
    rw [h2]; linarith
  have hu_abs1 : |u| ≤ 1 := by rw [abs_of_nonneg hu_nn]; linarith
  have hpow : circleExp ((num : ℝ) / (den : ℝ)) = (circleExp u) ^ (2 ^ 12) := by
    rw [circleExp_pow]
    unfold circleExp
    congr 2
    dsimp [u, d12]
    have hden_ne : (den : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hden)
    push_cast
    field_simp [hden_ne]
  rw [hpow]
  refine sqBallIter_sound 12 ?_
  have hre_ce : (circleExp u).re = Real.cos u := by
    unfold circleExp; exact Complex.exp_ofReal_mul_I_re u
  have him_ce : (circleExp u).im = Real.sin u := by
    unfold circleExp; exact Complex.exp_ofReal_mul_I_im u
  have hfl_le : ∀ a b : ℕ, 0 < b →
      0 ≤ (a : ℝ) / (b : ℝ) - ((a / b : ℕ) : ℝ) ∧
      (a : ℝ) / (b : ℝ) - ((a / b : ℕ) : ℝ) ≤ 1 := by
    intro a b hb
    constructor
    · linarith [nat_div_le_real_div a b]
    · have hb_r : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
      have hlt : a < (a / b + 1) * b := by
        have hdiv : b * (a / b) + a % b = a := Nat.div_add_mod a b
        have hmod : a % b < b := Nat.mod_lt a hb
        rw [Nat.add_one_mul, Nat.mul_comm]
        omega
      have h1 : (a : ℝ) ≤ (((a / b + 1 : ℕ)) : ℝ) * (b : ℝ) := by exact_mod_cast le_of_lt hlt
      rw [sub_le_iff_le_add, div_le_iff₀ hb_r]
      push_cast at h1
      linarith
  unfold ComplexBallS
  rw [hre_ce, him_ce]
  dsimp only
  constructor
  · have hcos := Real.cos_bound hu_abs1
    rw [abs_of_nonneg hu_nn] at hcos
    have hcos_err : (tailScale : ℝ) * |Real.cos u - (1 - u ^ 2 / 2)| ≤ 1 := by
      have hu4 : u ^ 4 ≤ (1 / 1024 : ℝ) ^ 4 := pow_le_pow_left₀ hu_nn hu_le 4
      have hS_val : (tailScale : ℝ) = 1073741824 := by unfold tailScale; norm_num
      calc
        (tailScale : ℝ) * |Real.cos u - (1 - u ^ 2 / 2)|
            ≤ 1073741824 * ((1 / 1024 : ℝ) ^ 4 * (5 / 96)) := by
              rw [hS_val]
              exact mul_le_mul_of_nonneg_left
                (hcos.trans (mul_le_mul_of_nonneg_right hu4 (by norm_num))) (by norm_num)
        _ ≤ 1 := by norm_num
    let A1 : ℕ := tailScale * (num * num)
    let B1 : ℕ := 2 * (d12 * d12)
    rcases hfl_le A1 B1 (by dsimp [B1]; positivity) with ⟨hf0, hf1⟩
    have hrew : (tailScale : ℝ) * (1 - u ^ 2 / 2) =
        (tailScale : ℝ) - (A1 : ℝ) / (B1 : ℝ) := by
      dsimp [u, A1, B1]; push_cast; field_simp [ne_of_gt hd12_real]
    have h1 : |(tailScale : ℝ) * Real.cos u - (tailScale : ℝ) * (1 - u ^ 2 / 2)| ≤ 1 := by
      rw [← mul_sub, abs_mul, abs_of_pos tailScale_real_pos]; exact hcos_err
    have hcast_c :
        (((tailScale : ℤ) - ((A1 / B1 : ℕ) : ℤ) : ℤ) : ℝ) =
          (tailScale : ℝ) - ((A1 / B1 : ℕ) : ℝ) := by
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    have h2 : |(tailScale : ℝ) * (1 - u ^ 2 / 2) -
        (((tailScale : ℤ) - ((A1 / B1 : ℕ) : ℤ) : ℤ) : ℝ)| ≤ 1 := by
      rw [hrew, hcast_c, abs_le]; constructor <;> linarith
    calc
      |(tailScale : ℝ) * Real.cos u - (((tailScale : ℤ) - ((A1 / B1 : ℕ) : ℤ) : ℤ) : ℝ)|
          ≤ 1 + 1 := (abs_sub_le _ ((tailScale : ℝ) * (1 - u ^ 2 / 2)) _).trans (add_le_add h1 h2)
      _ = ((2 : ℕ) : ℝ) := by norm_num
  · have hsin := Real.sin_bound hu_abs1
    rw [abs_of_nonneg hu_nn] at hsin
    have hsin_err : (tailScale : ℝ) * |Real.sin u - (u - u ^ 3 / 6)| ≤ 1 := by
      have hu5 : u ^ 5 ≤ (1 / 1024 : ℝ) ^ 5 := pow_le_pow_left₀ hu_nn hu_le 5
      have hS_val : (tailScale : ℝ) = 1073741824 := by unfold tailScale; norm_num
      calc
        (tailScale : ℝ) * |Real.sin u - (u - u ^ 3 / 6)|
            ≤ 1073741824 * ((1 / 1024 : ℝ) ^ 5 / 100) := by
              rw [hS_val]
              exact mul_le_mul_of_nonneg_left
                (hsin.trans (div_le_div_of_nonneg_right hu5 (by norm_num))) (by norm_num)
        _ ≤ 1 := by norm_num
    let A1 : ℕ := tailScale * num
    let A3 : ℕ := tailScale * num * (num * num)
    let B3 : ℕ := 6 * d12 * (d12 * d12)
    rcases hfl_le A1 d12 hd12_pos with ⟨ha0, ha1⟩
    rcases hfl_le A3 B3 (by dsimp [B3]; positivity) with ⟨hb0, hb1⟩
    have hrew : (tailScale : ℝ) * (u - u ^ 3 / 6) =
        (A1 : ℝ) / (d12 : ℝ) - (A3 : ℝ) / (B3 : ℝ) := by
      dsimp [u, A1, A3, B3]; push_cast; field_simp [ne_of_gt hd12_real]
    have h1 : |(tailScale : ℝ) * Real.sin u - (tailScale : ℝ) * (u - u ^ 3 / 6)| ≤ 1 := by
      rw [← mul_sub, abs_mul, abs_of_pos tailScale_real_pos]; exact hsin_err
    have hcast_s :
        ((((A1 / d12 : ℕ) : ℤ) - ((A3 / B3 : ℕ) : ℤ) : ℤ) : ℝ) =
          ((A1 / d12 : ℕ) : ℝ) - ((A3 / B3 : ℕ) : ℝ) := by
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    have h2 : |(tailScale : ℝ) * (u - u ^ 3 / 6) -
        ((((A1 / d12 : ℕ) : ℤ) - ((A3 / B3 : ℕ) : ℤ) : ℤ) : ℝ)| ≤ 1 := by
      rw [hrew, hcast_s, abs_le]; constructor <;> linarith
    calc
      |(tailScale : ℝ) * Real.sin u - ((((A1 / d12 : ℕ) : ℤ) - ((A3 / B3 : ℕ) : ℤ) : ℤ) : ℝ)|
          ≤ 1 + 1 := (abs_sub_le _ ((tailScale : ℝ) * (u - u ^ 3 / 6)) _).trans (add_le_add h1 h2)
      _ = ((2 : ℕ) : ℝ) := by norm_num

/-! ## Square-Root-Free `L²` Minkowski Inequality on Finite Measures -/

/-- Square-root-free `L²` triangle inequality on any finite measure space: if each bounded
measurable function `f i` (`i < k`) satisfies `∫ (f i)² dμ ≤ (b i)²` with `0 < b i`, then
`∫ (∑ i, f i)² dμ ≤ (∑ i, b i)²`. -/
theorem integral_sum_sq_le_sq_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {k : ℕ} (f : Fin k → Ω → ℝ) (b : Fin k → ℝ) {M : ℝ}
    (hmeas : ∀ i, Measurable (f i))
    (hbd : ∀ i ω, |f i ω| ≤ M)
    (hb : ∀ i, 0 < b i)
    (hsq : ∀ i, (∫ ω, (f i ω) ^ 2 ∂μ) ≤ (b i) ^ 2) :
    (∫ ω, (∑ i : Fin k, f i ω) ^ 2 ∂μ) ≤ (∑ i : Fin k, b i) ^ 2 := by
  have hint_prod : ∀ i j : Fin k, Integrable (fun ω => f i ω * f j ω) μ := by
    intro i j
    refine Integrable.of_bound ((hmeas i).mul (hmeas j)).aestronglyMeasurable (M * M)
      (Filter.Eventually.of_forall fun ω => ?_)
    have hM : 0 ≤ M := (abs_nonneg _).trans (hbd i ω)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hbd i ω) (hbd j ω) (abs_nonneg _) hM
  have hint_sq : ∀ i : Fin k, Integrable (fun ω => (f i ω) ^ 2) μ := by
    intro i
    simpa [sq] using hint_prod i i
  have hpair : ∀ i j : Fin k, (∫ ω, f i ω * f j ω ∂μ) ≤ b i * b j := by
    intro i j
    have hbi : 0 < b i := hb i
    have hbj : 0 < b j := hb j
    have hpt : ∀ ω, f i ω * f j ω ≤
        (b j / (2 * b i)) * (f i ω) ^ 2 + (b i / (2 * b j)) * (f j ω) ^ 2 := by
      intro ω
      have hdiff :
          (b j / (2 * b i)) * (f i ω) ^ 2 + (b i / (2 * b j)) * (f j ω) ^ 2 -
            f i ω * f j ω =
          (b j * f i ω - b i * f j ω) ^ 2 / (2 * b i * b j) := by
        field_simp [ne_of_gt hbi, ne_of_gt hbj]
        ring
      have hnn : 0 ≤ (b j * f i ω - b i * f j ω) ^ 2 / (2 * b i * b j) := by positivity
      linarith
    have hrhs_int : Integrable
        (fun ω => (b j / (2 * b i)) * (f i ω) ^ 2 + (b i / (2 * b j)) * (f j ω) ^ 2) μ :=
      ((hint_sq i).const_mul _).add ((hint_sq j).const_mul _)
    calc
      (∫ ω, f i ω * f j ω ∂μ)
          ≤ ∫ ω, ((b j / (2 * b i)) * (f i ω) ^ 2 + (b i / (2 * b j)) * (f j ω) ^ 2) ∂μ :=
            integral_mono (hint_prod i j) hrhs_int hpt
      _ = (b j / (2 * b i)) * (∫ ω, (f i ω) ^ 2 ∂μ) +
          (b i / (2 * b j)) * (∫ ω, (f j ω) ^ 2 ∂μ) := by
            rw [integral_add ((hint_sq i).const_mul _) ((hint_sq j).const_mul _),
              integral_const_mul, integral_const_mul]
      _ ≤ (b j / (2 * b i)) * (b i) ^ 2 + (b i / (2 * b j)) * (b j) ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left (hsq i) (by positivity))
              (mul_le_mul_of_nonneg_left (hsq j) (by positivity))
      _ = b i * b j := by
            field_simp [ne_of_gt hbi, ne_of_gt hbj]; ring
  have hexp_f : (fun ω => (∑ i : Fin k, f i ω) ^ 2) =
      fun ω => ∑ i : Fin k, ∑ j : Fin k, f i ω * f j ω := by
    ext ω; rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  have hexp_b : (∑ i : Fin k, b i) ^ 2 = ∑ i : Fin k, ∑ j : Fin k, b i * b j := by
    rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  rw [hexp_f, hexp_b, integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun j _ => hint_prod i j))]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hint_prod i j)]
  exact Finset.sum_le_sum fun j _ => hpair i j


/-! ## Certified 1D Gaussian Moments of `innerPeriodicWaveDeriv` (`165` Boxes + Degree-24 Markov) -/

/-- Even-function Gaussian moment bound via `165` uniform boxes `[i / 30, (i + 1) / 30]` on
`[0, 11 / 2]` plus a global degree-24 Gaussian Markov tail `oddDoubleFact 12 / (11 / 2)²⁴`. -/
theorem integral_even_box_markov_gaussianReal_le {f : ℝ → ℝ} {M_top : ℝ}
    (hf_meas : Measurable f)
    (hf_even : ∀ x, f (-x) = f x)
    (hf_nn : ∀ x, 0 ≤ f x)
    (hf_top : ∀ x, f x ≤ M_top)
    (B : ℕ → ℝ) (hB_nn : ∀ (i : ℕ), i < 165 → 0 ≤ B i)
    (hB : ∀ (i : ℕ), i < 165 → ∀ x ∈ Set.Icc ((i : ℝ) / 30) (((i + 1 : ℕ) : ℝ) / 30), f x ≤ B i) :
    (∫ x : ℝ, f x ∂(gaussianReal 0 1)) ≤
      (1 / 15 : ℝ) *
        (∑ i ∈ Finset.range 165,
          B i * ((√(2 * π))⁻¹ * Real.exp (-(((i : ℝ) / 30) ^ 2) / 2))) +
      M_top * ((oddDoubleFact 12 : ℝ) / ((11 / 2 : ℝ) ^ 24)) := by
  have hM_nn : 0 ≤ M_top := (hf_nn 0).trans (hf_top 0)
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  simp only [smul_eq_mul]
  let w : ℕ → ℝ := fun i => B i * ((√(2 * π))⁻¹ * Real.exp (-(((i : ℝ) / 30) ^ 2) / 2))
  have hw_nn : ∀ (i : ℕ), i < 165 → 0 ≤ w i := fun i hi =>
    mul_nonneg (hB_nn i hi) (by positivity)
  let posInd : ℕ → ℝ → ℝ := fun i =>
    Set.indicator (Set.Icc ((i : ℝ) / 30) (((i + 1 : ℕ) : ℝ) / 30)) (fun _ => w i)
  let negInd : ℕ → ℝ → ℝ := fun i =>
    Set.indicator (Set.Icc (-(((i + 1 : ℕ) : ℝ) / 30)) (-((i : ℝ) / 30))) (fun _ => w i)
  let markov : ℝ → ℝ := fun x =>
    (M_top / ((11 / 2 : ℝ) ^ 24)) * (gaussianPDFReal 0 1 x * x ^ 24)
  have hpdf_eq : ∀ x : ℝ, gaussianPDFReal 0 1 x = (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) := by
    intro x; simp [gaussianPDFReal]
  have hpos_int : ∀ i ∈ Finset.range 165, Integrable (posInd i) := by
    intro i _
    exact (integrableOn_const (by simp [Real.volume_Icc])).integrable_indicator measurableSet_Icc
  have hneg_int : ∀ i ∈ Finset.range 165, Integrable (negInd i) := by
    intro i _
    exact (integrableOn_const (by simp [Real.volume_Icc])).integrable_indicator measurableSet_Icc
  have hpow24_int : Integrable (fun x : ℝ => gaussianPDFReal 0 1 x * x ^ 24) := by
    have hmeas_pdf : Measurable (gaussianPDFReal 0 1) := by
      unfold gaussianPDFReal; fun_prop
    have hbd_x : ∃ C > 0, ∀ x : ℝ, |gaussianPDFReal 0 1 x * x ^ 24| ≤ C * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
      refine ⟨(√(2 * π))⁻¹ * ((37 * 12 / 100 : ℝ) ^ 12 * (4 : ℝ) ^ 12) + 1, by positivity, fun x => ?_⟩
      rw [hpdf_eq x, abs_mul, abs_of_pos (by positivity), abs_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ 24)]
      have hsplit : Real.exp (-x ^ 2 / 2) = Real.exp (-(x ^ 2 / 4)) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit]
      have hpm := pow_mul_exp_neg_le (x := x ^ 2 / 4) (by positivity) 12
      have hx24 : x ^ 24 * Real.exp (-(x ^ 2 / 4)) = (4 : ℝ) ^ 12 * ((x ^ 2 / 4) ^ 12 * Real.exp (-(x ^ 2 / 4))) := by
        ring
      calc
        (√(2 * π))⁻¹ * (Real.exp (-(x ^ 2 / 4)) * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) * x ^ 24
            = (√(2 * π))⁻¹ * (x ^ 24 * Real.exp (-(x ^ 2 / 4))) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by ring
        _ ≤ (√(2 * π))⁻¹ * ((4 : ℝ) ^ 12 * (37 * (12 : ℝ) / 100) ^ 12) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
              rw [hx24]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpm (by positivity)) (by positivity))
                (Real.exp_nonneg _)
        _ ≤ ((√(2 * π))⁻¹ * ((37 * 12 / 100 : ℝ) ^ 12 * (4 : ℝ) ^ 12) + 1) *
              Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
              linarith [Real.sqrt_nonneg (2 * π)]
    rcases hbd_x with ⟨C, _, hC⟩
    refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul C).mono'
      (hmeas_pdf.mul (measurable_id.pow_const 24)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)
  have hmarkov_int : Integrable markov := hpow24_int.const_mul _
  have hlhs_int : Integrable (fun x : ℝ => gaussianPDFReal 0 1 x * f x) := by
    have hmeas_pdf0 : Measurable (gaussianPDFReal 0 1) := by unfold gaussianPDFReal; fun_prop
    have hpdf_int : Integrable (fun x : ℝ => gaussianPDFReal 0 1 x) := by
      have h1 : (fun x : ℝ => gaussianPDFReal 0 1 x) =
          fun x : ℝ => (√(2 * π))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
        ext x; rw [hpdf_eq x]; congr 2; ring
      rw [h1]
      exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
    refine (hpdf_int.mul_const M_top).mono'
      (hmeas_pdf0.mul hf_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x),
      abs_of_nonneg (hf_nn x)]
    exact mul_le_mul_of_nonneg_left (hf_top x) (gaussianPDFReal_nonneg 0 1 x)
  have hrhs_int : Integrable (fun x : ℝ =>
      (∑ i ∈ Finset.range 165, posInd i x) +
      (∑ i ∈ Finset.range 165, negInd i x) + markov x) :=
    ((integrable_finsetSum _ hpos_int).add (integrable_finsetSum _ hneg_int)).add hmarkov_int
  have hpt : ∀ x : ℝ, gaussianPDFReal 0 1 x * f x ≤
      (∑ i ∈ Finset.range 165, posInd i x) +
      (∑ i ∈ Finset.range 165, negInd i x) + markov x := by
    intro x
    have hpos_nn : ∀ i ∈ Finset.range 165, 0 ≤ posInd i x := fun i hi =>
      Set.indicator_nonneg (fun _ _ => hw_nn i (Finset.mem_range.mp hi)) x
    have hneg_nn : ∀ i ∈ Finset.range 165, 0 ≤ negInd i x := fun i hi =>
      Set.indicator_nonneg (fun _ _ => hw_nn i (Finset.mem_range.mp hi)) x
    have hmk_nn : 0 ≤ markov x := by
      dsimp [markov]
      exact mul_nonneg (by positivity)
        (mul_nonneg (gaussianPDFReal_nonneg 0 1 x) (by positivity))
    by_cases hx_big : (11 / 2 : ℝ) ≤ |x|
    · have hx24 : (11 / 2 : ℝ) ^ 24 ≤ x ^ 24 := by
        have h1 : (11 / 2 : ℝ) ^ 24 ≤ |x| ^ 24 := pow_le_pow_left₀ (by norm_num) hx_big 24
        have h2 : |x| ^ 24 = x ^ 24 := by
          calc |x| ^ 24 = (|x| ^ 2) ^ 12 := by ring
            _ = (x ^ 2) ^ 12 := by rw [sq_abs]
            _ = x ^ 24 := by ring
        rwa [h2] at h1
      have h1 : gaussianPDFReal 0 1 x * f x ≤ markov x := by
        dsimp [markov]
        calc
          gaussianPDFReal 0 1 x * f x ≤ gaussianPDFReal 0 1 x * M_top :=
            mul_le_mul_of_nonneg_left (hf_top x) (gaussianPDFReal_nonneg 0 1 x)
          _ = (M_top / ((11 / 2 : ℝ) ^ 24)) * (gaussianPDFReal 0 1 x * (11 / 2 : ℝ) ^ 24) := by
            ring
          _ ≤ (M_top / ((11 / 2 : ℝ) ^ 24)) * (gaussianPDFReal 0 1 x * x ^ 24) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hx24 (gaussianPDFReal_nonneg 0 1 x)) (by positivity)
      linarith [Finset.sum_nonneg hpos_nn, Finset.sum_nonneg hneg_nn]
    · push Not at hx_big
      let i₀ : ℕ := Nat.floor (30 * |x|)
      have h50_lt : 30 * |x| < 165 := by linarith
      have hi₀_lt : i₀ < 165 := (Nat.floor_lt (by positivity)).mpr h50_lt
      have hi₀_mem : i₀ ∈ Finset.range 165 := Finset.mem_range.mpr hi₀_lt
      have hlo : (i₀ : ℝ) / 30 ≤ |x| := by
        have := Nat.floor_le (by positivity : 0 ≤ 30 * |x|)
        linarith
      have hhi : |x| ≤ ((i₀ + 1 : ℕ) : ℝ) / 30 := by
        have := le_of_lt (Nat.lt_floor_add_one (30 * |x|))
        push_cast; linarith
      have hexp_le : gaussianPDFReal 0 1 x ≤
          (√(2 * π))⁻¹ * Real.exp (-(((i₀ : ℝ) / 30) ^ 2) / 2) := by
        rw [hpdf_eq x]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hsq_le : ((i₀ : ℝ) / 30) ^ 2 ≤ x ^ 2 := by
          have : ((i₀ : ℝ) / 30) ^ 2 ≤ |x| ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
          rwa [sq_abs] at this
        linarith
      have hf_abs : f x ≤ B i₀ := by
        have habs_mem : |x| ∈ Set.Icc ((i₀ : ℝ) / 30) (((i₀ + 1 : ℕ) : ℝ) / 30) := ⟨hlo, hhi⟩
        by_cases hx0 : 0 ≤ x
        · rw [abs_of_nonneg hx0] at habs_mem
          exact hB i₀ hi₀_lt x habs_mem
        · push Not at hx0
          rw [abs_of_neg hx0] at habs_mem
          rw [← hf_even x]
          exact hB i₀ hi₀_lt (-x) habs_mem
      have hprod_le : gaussianPDFReal 0 1 x * f x ≤ w i₀ := by
        dsimp [w]
        calc
          gaussianPDFReal 0 1 x * f x
              ≤ ((√(2 * π))⁻¹ * Real.exp (-(((i₀ : ℝ) / 30) ^ 2) / 2)) * B i₀ :=
            mul_le_mul hexp_le hf_abs (hf_nn x) (by positivity)
          _ = B i₀ * ((√(2 * π))⁻¹ * Real.exp (-(((i₀ : ℝ) / 30) ^ 2) / 2)) := mul_comm _ _
      by_cases hx0 : 0 ≤ x
      · have hx_mem : x ∈ Set.Icc ((i₀ : ℝ) / 30) (((i₀ + 1 : ℕ) : ℝ) / 30) := by
          rw [abs_of_nonneg hx0] at hlo hhi; exact ⟨hlo, hhi⟩
        have hind_eq : posInd i₀ x = w i₀ := Set.indicator_of_mem hx_mem _
        have hsingle : w i₀ ≤ ∑ i ∈ Finset.range 165, posInd i x := by
          rw [← hind_eq]
          exact Finset.single_le_sum hpos_nn hi₀_mem
        linarith [Finset.sum_nonneg hneg_nn]
      · push Not at hx0
        have hx_mem : x ∈ Set.Icc (-(((i₀ + 1 : ℕ) : ℝ) / 30)) (-((i₀ : ℝ) / 30)) := by
          rw [abs_of_neg hx0] at hlo hhi
          exact ⟨by linarith, by linarith⟩
        have hind_eq : negInd i₀ x = w i₀ := Set.indicator_of_mem hx_mem _
        have hsingle : w i₀ ≤ ∑ i ∈ Finset.range 165, negInd i x := by
          rw [← hind_eq]
          exact Finset.single_le_sum hneg_nn hi₀_mem
        linarith [Finset.sum_nonneg hpos_nn]
  refine (integral_mono hlhs_int hrhs_int hpt).trans ?_
  have hint_pos_sum : Integrable (fun x : ℝ => ∑ i ∈ Finset.range 165, posInd i x) :=
    integrable_finsetSum _ hpos_int
  have hint_neg_sum : Integrable (fun x : ℝ => ∑ i ∈ Finset.range 165, negInd i x) :=
    integrable_finsetSum _ hneg_int
  have hrew_int :
      (∫ x : ℝ, (∑ i ∈ Finset.range 165, posInd i x) +
        (∑ i ∈ Finset.range 165, negInd i x) + markov x) =
      (∑ i ∈ Finset.range 165, ∫ x : ℝ, posInd i x) +
      (∑ i ∈ Finset.range 165, ∫ x : ℝ, negInd i x) +
      ∫ x : ℝ, markov x := by
    have h1 := integral_add (hint_pos_sum.add hint_neg_sum) hmarkov_int
    have h2 := integral_add hint_pos_sum hint_neg_sum
    dsimp only [Pi.add_apply] at h1 h2
    rw [h1, h2, integral_finsetSum _ hpos_int, integral_finsetSum _ hneg_int]
  rw [hrew_int]
  have hpos_eval : ∀ i ∈ Finset.range 165, (∫ x : ℝ, posInd i x) = (1 / 30 : ℝ) * w i := by
    intro i _
    dsimp [posInd]
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real_def, Real.volume_Icc]
    have hle : (i : ℝ) / 30 ≤ ((i + 1 : ℕ) : ℝ) / 30 := by push_cast; linarith
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hle), smul_eq_mul]
    push_cast; ring
  have hneg_eval : ∀ i ∈ Finset.range 165, (∫ x : ℝ, negInd i x) = (1 / 30 : ℝ) * w i := by
    intro i _
    dsimp [negInd]
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real_def, Real.volume_Icc]
    have hle : -(((i + 1 : ℕ) : ℝ) / 30) ≤ -((i : ℝ) / 30) := by push_cast; linarith
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hle), smul_eq_mul]
    push_cast; ring
  rw [Finset.sum_congr rfl hpos_eval, Finset.sum_congr rfl hneg_eval]
  have hmk_eval : (∫ x : ℝ, markov x) = M_top * ((oddDoubleFact 12 : ℝ) / ((11 / 2 : ℝ) ^ 24)) := by
    dsimp [markov]
    rw [integral_const_mul, integral_pow_two_mul_gaussianPDFReal 12]
    ring
  rw [hmk_eval, ← Finset.mul_sum]
  linarith


/-! ## General Fixed-Point Enclosure of `sinePolyDeriv` -/

def phaseBallVal (m : ℕ) (b : ℤ × ℤ × ℕ) : ℤ :=
  if m % 4 = 0 then b.2.1
  else if m % 4 = 1 then b.1
  else if m % 4 = 2 then -b.2.1
  else -b.1

lemma phaseBallVal_sound (m : ℕ) {θ : ℝ} {b : ℤ × ℤ × ℕ}
    (hb : ComplexBallS (circleExp θ) b) :
    |(tailScale : ℝ) * trigPhase (m % 4) θ - (phaseBallVal m b : ℝ)| ≤ (b.2.2 : ℝ) := by
  rcases hb with ⟨hre, him⟩
  have hce_re : (circleExp θ).re = Real.cos θ := Complex.exp_ofReal_mul_I_re θ
  have hce_im : (circleExp θ).im = Real.sin θ := Complex.exp_ofReal_mul_I_im θ
  rw [hce_re] at hre
  rw [hce_im] at him
  rcases Nat.mod_lt m (by decide : 0 < 4) with hlt
  unfold phaseBallVal
  interval_cases hm : m % 4 <;> norm_num <;> simp only [trigPhase]
  · exact him
  · exact hre
  · have hrew : (tailScale : ℝ) * (-Real.sin θ) + (b.2.1 : ℝ) =
        -((tailScale : ℝ) * Real.sin θ - (b.2.1 : ℝ)) := by ring
    rw [hrew, abs_neg]; exact him
  · have hrew : (tailScale : ℝ) * (-Real.cos θ) + (b.1 : ℝ) =
        -((tailScale : ℝ) * Real.cos θ - (b.1 : ℝ)) := by ring
    rw [hrew, abs_neg]; exact hre

def evalSinePolyBallAux (m : ℕ) : List (ℤ × (ℤ × ℤ × ℕ)) → (ℤ × ℕ)
  | [] => (0, 0)
  | (amp, b) :: rest =>
      let sub := evalSinePolyBallAux m rest
      let ph := phaseBallVal m b
      let r := b.2.2
      (amp * ph + sub.1, (amp.natAbs * r + ph.natAbs + r) + sub.2)

lemma sinePolyDeriv_list_sound (n : ℕ) (A ω : ℕ → ℝ) (m : ℕ) (t : ℝ)
    (ampFloor : ℕ → ℤ) (zb : ℕ → ℤ × ℤ × ℕ)
    (hamp : ∀ (i : ℕ), i < n → 0 ≤ (tailScale : ℝ) * (A i * (ω i) ^ m) - (ampFloor i : ℝ) ∧
      (tailScale : ℝ) * (A i * (ω i) ^ m) - (ampFloor i : ℝ) ≤ 1)
    (hzb : ∀ (i : ℕ), i < n → ComplexBallS (circleExp (ω i * t)) (zb i)) :
    let res := evalSinePolyBallAux m ((List.range n).map fun i => (ampFloor i, zb i))
    |(tailScale : ℝ) ^ 2 * sinePolyDeriv n A ω m t - (res.1 : ℝ)| ≤ (res.2 : ℝ) := by
  unfold sinePolyDeriv
  induction n with
  | zero =>
      simp [evalSinePolyBallAux]
  | succ k ih =>
      have hih := ih (fun i hi => hamp i (Nat.lt_succ_of_lt hi))
        (fun i hi => hzb i (Nat.lt_succ_of_lt hi))
      rw [List.range_succ, List.map_append, List.map_singleton]
      have hlist_split : ∀ (l : List (ℤ × (ℤ × ℤ × ℕ))) (p : ℤ × (ℤ × ℤ × ℕ)),
          evalSinePolyBallAux m (l ++ [p]) =
            let s1 := evalSinePolyBallAux m l
            let ph := phaseBallVal m p.2
            let r := p.2.2.2
            (s1.1 + p.1 * ph, s1.2 + (p.1.natAbs * r + ph.natAbs + r)) := by
        intro l p
        induction l with
        | nil =>
            simp [evalSinePolyBallAux]
        | cons hd tl ihl =>
            simp only [List.cons_append, evalSinePolyBallAux, ihl]
            ext <;> dsimp <;> omega
      dsimp only at hih ⊢
      rw [hlist_split, Finset.sum_range_succ, mul_add]
      let sub := evalSinePolyBallAux m (List.map (fun i => (ampFloor i, zb i)) (List.range k))
      let ph : ℤ := phaseBallVal m (zb k)
      let r : ℕ := (zb k).2.2
      rcases hamp k (Nat.lt_succ_self k) with ⟨ha0, ha1⟩
      have hamp_abs : |(tailScale : ℝ) * (A k * (ω k) ^ m) - (ampFloor k : ℝ)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      have hph_abs : |(tailScale : ℝ) * trigPhase (m % 4) (ω k * t) - (ph : ℝ)| ≤ (r : ℝ) :=
        phaseBallVal_sound m (hzb k (Nat.lt_succ_self k))
      have hterm := prod_diff_abs_le hamp_abs hph_abs
      have hterm_rew :
          (tailScale : ℝ) ^ 2 * (A k * (ω k) ^ m * trigPhase (m % 4) (ω k * t)) =
            ((tailScale : ℝ) * (A k * (ω k) ^ m)) *
              ((tailScale : ℝ) * trigPhase (m % 4) (ω k * t)) := by
        ring
      have herr_cast :
          1 * (|(ph : ℝ)| + (r : ℝ)) + (r : ℝ) * |(ampFloor k : ℝ)| =
            (((ampFloor k).natAbs * r + ph.natAbs + r : ℕ) : ℝ) := by
        have h1 : (((ampFloor k).natAbs : ℕ) : ℝ) = |(ampFloor k : ℝ)| := by
          rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
        have h2 : ((ph.natAbs : ℕ) : ℝ) = |(ph : ℝ)| := by
          rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
        push_cast; rw [h1, h2]; ring
      calc
        |(tailScale : ℝ) ^ 2 * (∑ x ∈ Finset.range k, A x * ω x ^ m * trigPhase (m % 4) (ω x * t)) +
            (tailScale : ℝ) ^ 2 * (A k * ω k ^ m * trigPhase (m % 4) (ω k * t)) -
            (((sub.1 + ampFloor k * ph : ℤ)) : ℝ)|
            = |((tailScale : ℝ) ^ 2 *
                  (∑ x ∈ Finset.range k, A x * ω x ^ m * trigPhase (m % 4) (ω x * t)) -
                  (sub.1 : ℝ)) +
                ((tailScale : ℝ) ^ 2 * (A k * ω k ^ m * trigPhase (m % 4) (ω k * t)) -
                  (ampFloor k : ℝ) * (ph : ℝ))| := by
              congr 1; push_cast; ring
        _ ≤ |(tailScale : ℝ) ^ 2 *
                (∑ x ∈ Finset.range k, A x * ω x ^ m * trigPhase (m % 4) (ω x * t)) -
                (sub.1 : ℝ)| +
              |(tailScale : ℝ) ^ 2 * (A k * ω k ^ m * trigPhase (m % 4) (ω k * t)) -
                (ampFloor k : ℝ) * (ph : ℝ)| := abs_add_le _ _
        _ ≤ (sub.2 : ℝ) + (((ampFloor k).natAbs * r + ph.natAbs + r : ℕ) : ℝ) := by
              rw [hterm_rew]
              refine add_le_add hih ?_
              rwa [herr_cast] at hterm
        _ = (((sub.2 + ((ampFloor k).natAbs * r + ph.natAbs + r) : ℕ)) : ℝ) := by
              push_cast; ring


/-! ## Pure-`Nat` Packed Complex Ball Evaluator and All Three Kernel Certificates -/

def csrOff : ℕ := 0x200000000
def csrOff2 : ℕ := 0x40000000000000000
def fourOffS : ℕ := 0x20000000000000000
def threeOff : ℕ := 0x600000000
def mask64 : ℕ := 0xffffffffffffffff

def fastSqrtSHi (aS : ℕ) : ℕ :=
  if aS == 0 then 0
  else
    let n := aS <<< 30
    let x0 : ℕ := 1 <<< 32
    let x1 := (x0 + n / x0) >>> 1
    let x2 := (x1 + n / x1) >>> 1
    let x3 := (x2 + n / x2) >>> 1
    let x4 := (x3 + n / x3) >>> 1
    let x5 := (x4 + n / x4) >>> 1
    let x6 := (x5 + n / x5) >>> 1
    let x7 := (x6 + n / x6) >>> 1
    let x8 := (x7 + n / x7) >>> 1
    x8 + 2

def fastIsqrtLo (n : ℕ) : ℕ :=
  if n == 0 then 0
  else
    let x0 : ℕ := 1 <<< 32
    let x1 := (x0 + n / x0) >>> 1
    let x2 := (x1 + n / x1) >>> 1
    let x3 := (x2 + n / x2) >>> 1
    let x4 := (x3 + n / x3) >>> 1
    let x5 := (x4 + n / x4) >>> 1
    let x6 := (x5 + n / x5) >>> 1
    let x7 := (x6 + n / x6) >>> 1
    let x8 := (x7 + n / x7) >>> 1
    x8 - 2

lemma fastSqrtSHi_sound {x : ℝ} {aS : ℕ}
    (hx : x ≤ (aS : ℝ) / (tailScale : ℝ))
    (hcert : aS * tailScale ≤ fastSqrtSHi aS * fastSqrtSHi aS) :
    √x ≤ (fastSqrtSHi aS : ℝ) / (tailScale : ℝ) := by
  have hS : (0 : ℝ) < (tailScale : ℝ) := tailScale_real_pos
  by_cases hx0 : x ≤ 0
  · rw [Real.sqrt_eq_zero_of_nonpos hx0]; positivity
  · push Not at hx0
    rw [Real.sqrt_le_left (by positivity)]
    calc
      x ≤ (aS : ℝ) / (tailScale : ℝ) := hx
      _ = ((aS * tailScale : ℕ) : ℝ) / ((tailScale : ℝ) ^ 2) := by
            push_cast; field_simp [ne_of_gt hS]
      _ ≤ (((fastSqrtSHi aS * fastSqrtSHi aS : ℕ)) : ℝ) / ((tailScale : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr hcert) (by positivity)
      _ = ((fastSqrtSHi aS : ℝ) / (tailScale : ℝ)) ^ 2 := by push_cast; ring

def packCSR (cOff sOff r : ℕ) : ℕ :=
  cOff + (sOff <<< 64) + (r <<< 128)

def unpackCSR (b : ℕ) : ℤ × ℤ × ℕ :=
  ((((b &&& mask64 : ℕ) : ℤ) - (csrOff : ℤ)),
   ((((b >>> 64) &&& mask64 : ℕ) : ℤ) - (csrOff : ℤ)),
   b >>> 128)

def validCSR (b : ℕ) : Bool :=
  let c := b &&& mask64
  let s := (b >>> 64) &&& mask64
  let r := b >>> 128
  (5 * tailScale ≤ c) && (c ≤ 11 * tailScale) &&
  (5 * tailScale ≤ s) && (s ≤ 11 * tailScale) &&
  (r ≤ tailScale)

def cMulNatCore (c1 s1 r1 c2 s2 r2 : ℕ) : ℕ :=
  let pRePos := c1 * c2 + csrOff2 + csrOff * (s1 + s2) + fourOffS
  let pReNeg := csrOff * (c1 + c2) + s1 * s2 + csrOff2
  let cnOff := ((pRePos - pReNeg) >>> 30) - threeOff
  let pImPos := c1 * s2 + s1 * c2 + 2 * csrOff2 + fourOffS
  let pImNeg := csrOff * (c1 + s2 + s1 + c2)
  let snOff := ((pImPos - pImNeg) >>> 30) - threeOff
  let ac1 := if c1 ≥ csrOff then c1 - csrOff else csrOff - c1
  let as1 := if s1 ≥ csrOff then s1 - csrOff else csrOff - s1
  let ac2 := if c2 ≥ csrOff then c2 - csrOff else csrOff - c2
  let as2 := if s2 ≥ csrOff then s2 - csrOff else csrOff - s2
  let err := r1 * (ac2 + as2 + 2 * r2) + r2 * (ac1 + as1)
  let rn := ((0x3fffffff + err) >>> 30) + 1
  packCSR cnOff snOff rn

def cMulNat (b1 b2 : ℕ) : ℕ :=
  let c1 := b1 &&& mask64
  let s1 := (b1 >>> 64) &&& mask64
  let r1 := b1 >>> 128
  let c2 := b2 &&& mask64
  let s2 := (b2 >>> 64) &&& mask64
  let r2 := b2 >>> 128
  if c1 + s1 + r1 + c2 + s2 + r2 == 0 then 0
  else cMulNatCore c1 s1 r1 c2 s2 r2

def sqIterNatValid : ℕ → ℕ → (Bool × ℕ)
  | 0, b => (validCSR b, b)
  | k + 1, b =>
      if !(validCSR b) then (false, 0)
      else
        let next := cMulNat b b
        if next == 0 then sqIterNatValid k 0 else sqIterNatValid k next

def trigNat12K (k num den : ℕ) : ℕ :=
  let d12 := 4096 * den
  let u2n := num * num
  let u2d := d12 * d12
  let c0Off := csrOff + tailScale - (tailScale * u2n) / (2 * u2d)
  let s0Off := csrOff + (tailScale * num) / d12 - (tailScale * num * u2n) / (6 * d12 * u2d)
  (sqIterNatValid k (packCSR c0Off s0Off 2)).2

def trigNat12ValidK (k num den : ℕ) : Bool :=
  let d12 := 4096 * den
  let u2n := num * num
  let u2d := d12 * d12
  let c0Off := csrOff + tailScale - (tailScale * u2n) / (2 * u2d)
  let s0Off := csrOff + (tailScale * num) / d12 - (tailScale * num * u2n) / (6 * d12 * u2d)
  (sqIterNatValid k (packCSR c0Off s0Off 2)).1

def trigNat12 (num den : ℕ) : ℕ := trigNat12K 12 num den

def trigNat12Valid (num den : ℕ) : Bool := trigNat12ValidK 12 num den

def withPhaseNat {α : Type} (m b : ℕ) (f : ℕ → ℕ → ℕ → α) : α :=
  let cOff := b &&& mask64
  let sOff := (b >>> 64) &&& mask64
  let r := b >>> 128
  let cSign := if cOff ≥ csrOff then 1 else 0
  let cMag := if cOff ≥ csrOff then cOff - csrOff else csrOff - cOff
  let sSign := if sOff ≥ csrOff then 1 else 0
  let sMag := if sOff ≥ csrOff then sOff - csrOff else csrOff - sOff
  let rem := m % 4
  if rem == 0 then f sSign sMag r
  else if rem == 1 then f cSign cMag r
  else if rem == 2 then f (1 - sSign) sMag r
  else f (1 - cSign) cMag r

def inAmpSign (m i : ℕ) : ℕ :=
  match m, i with
  | 1, 0 => 1
  | 1, 1 => 0
  | 1, 2 => 1
  | 1, 3 => 0
  | 1, 4 => 0
  | 1, 5 => 1
  | 1, 6 => 0
  | 1, 7 => 1
  | 1, 8 => 0
  | 1, 9 => 1
  | 2, 0 => 1
  | 2, 1 => 0
  | 2, 2 => 1
  | 2, 3 => 0
  | 2, 4 => 0
  | 2, 5 => 1
  | 2, 6 => 0
  | 2, 7 => 1
  | 2, 8 => 0
  | 2, 9 => 1
  | 3, 0 => 1
  | 3, 1 => 0
  | 3, 2 => 1
  | 3, 3 => 0
  | 3, 4 => 0
  | 3, 5 => 1
  | 3, 6 => 0
  | 3, 7 => 1
  | 3, 8 => 0
  | 3, 9 => 1
  | 4, 0 => 1
  | 4, 1 => 0
  | 4, 2 => 1
  | 4, 3 => 0
  | 4, 4 => 0
  | 4, 5 => 1
  | 4, 6 => 0
  | 4, 7 => 1
  | 4, 8 => 0
  | 4, 9 => 1
  | _, _ => 1

def inAmpMag (m i : ℕ) : ℕ :=
  match m, i with
  | 1, 0 => 1106901528
  | 1, 1 => 221380306
  | 1, 2 => 44276061
  | 1, 3 => 4517966
  | 1, 4 => 1477941481
  | 1, 5 => 677815928
  | 1, 6 => 364531835
  | 1, 7 => 182041248
  | 1, 8 => 76508793
  | 1, 9 => 20645597
  | 2, 0 => 138362691
  | 2, 1 => 83017615
  | 2, 2 => 27672538
  | 2, 3 => 3953220
  | 2, 4 => 1108456111
  | 2, 5 => 1016723892
  | 2, 6 => 820196627
  | 2, 7 => 546123745
  | 2, 8 => 286907971
  | 2, 9 => 92905188
  | 3, 0 => 17295336
  | 3, 1 => 31131606
  | 3, 2 => 17295336
  | 3, 3 => 3459068
  | 3, 4 => 831342083
  | 3, 5 => 1525085839
  | 3, 6 => 1845442411
  | 3, 7 => 1638371237
  | 3, 8 => 1075904889
  | 3, 9 => 418073348
  | 4, 0 => 2161917
  | 4, 1 => 11674353
  | 4, 2 => 10809585
  | 4, 3 => 3026684
  | 4, 4 => 623506563
  | 4, 5 => 2287628758
  | 4, 6 => 4152245424
  | 4, 7 => 4915113711
  | 4, 8 => 4034643332
  | 4, 9 => 1881330069
  | _, _ => 0

def outAmpSign (m i : ℕ) : ℕ :=
  match m, i with
  | 0, 0 => 1
  | 0, 1 => 0
  | 0, 2 => 1
  | 0, 3 => 0
  | 0, 4 => 0
  | 0, 5 => 1
  | 0, 6 => 0
  | 0, 7 => 1
  | 1, 0 => 1
  | 1, 1 => 0
  | 1, 2 => 1
  | 1, 3 => 0
  | 1, 4 => 0
  | 1, 5 => 1
  | 1, 6 => 0
  | 1, 7 => 1
  | 2, 0 => 1
  | 2, 1 => 0
  | 2, 2 => 1
  | 2, 3 => 0
  | 2, 4 => 0
  | 2, 5 => 1
  | 2, 6 => 0
  | 2, 7 => 1
  | 3, 0 => 1
  | 3, 1 => 0
  | 3, 2 => 1
  | 3, 3 => 0
  | 3, 4 => 0
  | 3, 5 => 1
  | 3, 6 => 0
  | 3, 7 => 1
  | 4, 0 => 1
  | 4, 1 => 0
  | 4, 2 => 1
  | 4, 3 => 0
  | 4, 4 => 0
  | 4, 5 => 1
  | 4, 6 => 0
  | 4, 7 => 1
  | _, _ => 1

def outAmpMag (m i : ℕ) : ℕ :=
  match m, i with
  | 0, 0 => 5138022400
  | 0, 1 => 342534827
  | 0, 2 => 41104179
  | 0, 3 => 2995932
  | 0, 4 => 146815896
  | 0, 5 => 90302129
  | 0, 6 => 45890140
  | 0, 7 => 16388452
  | 1, 0 => 1284505600
  | 1, 1 => 256901120
  | 1, 2 => 51380224
  | 1, 3 => 5242880
  | 1, 4 => 293631792
  | 1, 5 => 361208517
  | 1, 6 => 275340837
  | 1, 7 => 131107617
  | 2, 0 => 321126400
  | 2, 1 => 192675840
  | 2, 2 => 64225280
  | 2, 3 => 9175040
  | 2, 4 => 587263584
  | 2, 5 => 1444834069
  | 2, 6 => 1652045022
  | 2, 7 => 1048860943
  | 3, 0 => 80281600
  | 3, 1 => 144506880
  | 3, 2 => 80281600
  | 3, 3 => 16056320
  | 3, 4 => 1174527167
  | 3, 5 => 5779336279
  | 3, 6 => 9912270129
  | 3, 7 => 8390887544
  | 4, 0 => 20070400
  | 4, 1 => 108380160
  | 4, 2 => 100352000
  | 4, 3 => 28098560
  | 4, 4 => 2349054334
  | 4, 5 => 23117345117
  | 4, 6 => 59473620770
  | 4, 7 => 67127100357
  | _, _ => 0

def pengAmpSign : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | 4 => 0
  | 5 => 1
  | 6 => 0
  | 7 => 1
  | 8 => 1
  | 9 => 0
  | 10 => 0
  | 11 => 1
  | 12 => 1
  | 13 => 0
  | 14 => 0
  | 15 => 1
  | 16 => 1
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | 20 => 1
  | 21 => 1
  | 22 => 1
  | 23 => 0
  | 24 => 0
  | 25 => 0
  | 26 => 1
  | 27 => 1
  | 28 => 1
  | 29 => 0
  | 30 => 0
  | 31 => 0
  | 32 => 0
  | 33 => 1
  | 34 => 1
  | 35 => 1
  | 36 => 0
  | 37 => 0
  | 38 => 0
  | 39 => 0
  | 40 => 1
  | _ => 1

def pengAmpMag : ℕ → ℕ
  | 0 => 972367056
  | 1 => 101263196
  | 2 => 71
  | 3 => 8
  | 4 => 2
  | 5 => 35446
  | 6 => 41257
  | 7 => 2138
  | 8 => 5058
  | 9 => 6533
  | 10 => 1692
  | 11 => 3653
  | 12 => 837
  | 13 => 2339
  | 14 => 1068
  | 15 => 1367
  | 16 => 1409
  | 17 => 284
  | 18 => 1243
  | 19 => 607
  | 20 => 526
  | 21 => 877
  | 22 => 299
  | 23 => 437
  | 24 => 620
  | 25 => 204
  | 26 => 330
  | 27 => 515
  | 28 => 263
  | 29 => 155
  | 30 => 396
  | 31 => 311
  | 32 => 8
  | 33 => 275
  | 34 => 351
  | 35 => 196
  | 36 => 63
  | 37 => 255
  | 38 => 276
  | 39 => 132
  | 40 => 75
  | _ => 0

def accumSineNat (m : ℕ) (aSignFn aMagFn : ℕ → ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ × ℕ)
  | [], _, posS, negS, errS =>
      let absVal := if posS ≥ negS then posS - negS else negS - posS
      (absVal, errS)
  | b :: bs, idx, posS, negS, errS =>
      withPhaseNat m b fun pSign pMag r =>
        let aSign := aSignFn idx
        let aMag := aMagFn idx
        let prod := aMag * pMag
        let nPos := if aSign == pSign then posS + prod else posS
        let nNeg := if aSign == pSign then negS else negS + prod
        let nErr := errS + aMag * r + pMag + r
        if nPos + nNeg + nErr == 0 then accumSineNat m aSignFn aMagFn bs (idx + 1) 0 0 0
        else accumSineNat m aSignFn aMagFn bs (idx + 1) nPos nNeg nErr

def evalAbsErrNat (m : ℕ) (aSignFn aMagFn : ℕ → ℕ) (zbs : List ℕ) : ℕ × ℕ :=
  accumSineNat m aSignFn aMagFn zbs 0 0 0 0

def evalUbNat (m mvtHi : ℕ) (aSignFn aMagFn : ℕ → ℕ) (zbs : List ℕ) : ℕ :=
  let res := evalAbsErrNat m aSignFn aMagFn zbs
  (((0x3fffffff + (res.1 + res.2)) >>> 30) + 1) + mvtHi

def innerDerivBoundS : ℕ → ℕ
  | 0 => 12197707121
  | 1 => 4176640947
  | 2 => 4124457095
  | 3 => 7403557251
  | 4 => 17922254282
  | 5 => 51597052740
  | _ => 0

def outerDerivBoundS : ℕ → ℕ
  | 0 => 5841155523
  | 1 => 2135031465
  | 2 => 5320207129
  | 3 => 25578151598
  | 4 => 152324129004
  | 5 => 991287041852
  | _ => 0

def innerWaveMomCapS : ℕ → ℕ
  | 0 => 56018596
  | 1 => 68197537
  | 2 => 433531760
  | 3 => 3876386738
  | 4 => 140312487
  | 5 => 128961832
  | 6 => 375834412
  | 7 => 1912040975
  | 8 => 77726404
  | 9 => 307083438
  | 10 => 172098157
  | _ => 0

def innerWaveSqrtMomCapS : ℕ → ℕ
  | 0 => 245253971
  | 1 => 270604044
  | 2 => 682276472
  | 3 => 2040156507
  | 4 => 388148666
  | 5 => 372117876
  | 6 => 635255168
  | 7 => 1432842758
  | 8 => 288891142
  | 9 => 574219760
  | 10 => 429870900
  | _ => 0

def invSqrtTwoPiHiS : ℕ := 428361014
def twoDivPiHiS : ℕ := 683565279
def piDivTwoHiS : ℕ := 1686629719

def invSqrt1mr2HiS : ℕ → ℕ
  | 164 => 1875978793
  | 174 => 2177746837
  | _ => 0

def outerPsiCapS : ℕ → ℕ → ℕ → ℕ
  | 164, 0, 0 => 1073741824
  | 164, 0, 1 => 1346565937
  | 164, 0, 2 => 6751129751
  | 164, 0, 3 => 58820830797
  | 164, 0, 4 => 691591949113
  | 164, 1, 0 => 1132410700
  | 164, 1, 1 => 2364450443
  | 164, 1, 2 => 16349319585
  | 164, 1, 3 => 173068482126
  | 164, 2, 0 => 1791987588
  | 164, 2, 1 => 6658597596
  | 164, 2, 2 => 57487763509
  | 164, 3, 0 => 5293600061
  | 164, 3, 1 => 24825933666
  | 164, 4, 0 => 19746167048
  | 174, 0, 0 => 1073741824
  | 174, 0, 1 => 1469721587
  | 174, 0, 2 => 8080849472
  | 174, 0, 3 => 77706401775
  | 174, 0, 4 => 998336305983
  | 174, 1, 0 => 1220095141
  | 174, 1, 1 => 2986225416
  | 174, 1, 2 => 23581986945
  | 174, 1, 3 => 277974863205
  | 174, 2, 0 => 2308456800
  | 174, 2, 1 => 9988071873
  | 174, 2, 2 => 98845007099
  | 174, 3, 0 => 7957948533
  | 174, 3, 1 => 43777668328
  | 174, 4, 0 => 34940960168
  | _, _, _ => 0

def innerFdb4CapS : ℕ → ℕ
  | 164 => 15190738999525900
  | 174 => 31071766469219328
  | _ => 0

def innerMomTermS (idx u1 u2 u3 u4 : ℕ) : ℕ :=
  let u1_2 := tailMulHi u1 u1
  let u1_4 := tailMulHi u1_2 u1_2
  let u1_6 := tailMulHi u1_4 u1_2
  let u1_8 := tailMulHi u1_4 u1_4
  let u2_2 := tailMulHi u2 u2
  let u2_4 := tailMulHi u2_2 u2_2
  let u3_2 := tailMulHi u3 u3
  let u4_2 := tailMulHi u4 u4
  match idx with
  | 0 => u1_2 | 1 => u1_4 | 2 => u1_6 | 3 => u1_8
  | 4 => u2_2 | 5 => u2_4 | 6 => u3_2 | 7 => u4_2
  | 8 => tailMulHi u1_2 u2_2
  | 9 => tailMulHi u1_4 u2_2
  | 10 => tailMulHi u1_2 u3_2
  | _ => 0

def addList11 : List ℕ → List ℕ → List ℕ
  | a :: as_, b :: bs =>
      let s := a + b
      if s == 0 then 0 :: addList11 as_ bs else s :: addList11 as_ bs
  | _, _ => []

def runInner165 : ℕ → ℕ → ℕ → List ℕ → (Bool × List ℕ)
  | 0, _, _, acc => (true, acc)
  | rem + 1, zCur, zStep, acc =>
      let b := 165 - (rem + 1)
      let okInit := if b % 8 == 0 then trigNat12Valid (2 * b + 1) 480 else true
      let z1 := if b % 8 == 0 then trigNat12 (2 * b + 1) 480 else zCur
      if !okInit || !(validCSR z1) then (false, []) else
      let z2 := cMulNat z1 z1; if !(validCSR z2) then (false, []) else
      let z3 := cMulNat z2 z1; if !(validCSR z3) then (false, []) else
      let z5 := cMulNat z3 z2; if !(validCSR z5) then (false, []) else
      let z6 := cMulNat z3 z3; if !(validCSR z6) then (false, []) else
      let z7 := cMulNat z5 z2; if !(validCSR z7) then (false, []) else
      let z12 := cMulNat z6 z6; if !(validCSR z12) then (false, []) else
      let z18 := cMulNat z12 z6; if !(validCSR z18) then (false, []) else
      let z24 := cMulNat z12 z12; if !(validCSR z24) then (false, []) else
      let z30 := cMulNat z24 z6; if !(validCSR z30) then (false, []) else
      let z36 := cMulNat z18 z18; if !(validCSR z36) then (false, []) else
      let zbs := [z1, z3, z5, z7, z6, z12, z18, z24, z30, z36]
      let u1 := evalUbNat 1 ((innerDerivBoundS 2 + 59) / 60) (inAmpSign 1) (inAmpMag 1) zbs
      let u2 := evalUbNat 2 ((innerDerivBoundS 3 + 59) / 60) (inAmpSign 2) (inAmpMag 2) zbs
      let u3 := evalUbNat 3 ((innerDerivBoundS 4 + 59) / 60) (inAmpSign 3) (inAmpMag 3) zbs
      let u4 := evalUbNat 4 ((innerDerivBoundS 5 + 59) / 60) (inAmpSign 4) (inAmpMag 4) zbs
      let ehi := expNegHiS (b * b) 1800
      let wt := (tailMulHi invSqrtTwoPiHiS ehi + 14) / 15
      let row := (List.range 11).map fun idx => tailMulHi wt (innerMomTermS idx u1 u2 u3 u4)
      let zNext := cMulNat z1 zStep
      if !(validCSR zNext) then (false, [])
      else runInner165 rem zNext zStep (addList11 acc row)

def checkInner165 : Bool :=
  if !(trigNat12Valid 2 480) then false else
  let zStep := trigNat12 2 480
  if !(validCSR zStep) then false else
  let res := runInner165 165 zStep zStep (List.replicate 11 0)
  if !res.1 then false else
  let top (idx : ℕ) :=
    innerMomTermS idx (innerDerivBoundS 1) (innerDerivBoundS 2)
      (innerDerivBoundS 3) (innerDerivBoundS 4)
  (List.range 11).all fun idx =>
    res.2.getD idx 0 + tailMulHi 580 (top idx) ≤ innerWaveMomCapS idx &&
    innerWaveMomCapS idx * tailScale ≤ innerWaveSqrtMomCapS idx * innerWaveSqrtMomCapS idx &&
    0 < innerWaveSqrtMomCapS idx

def checkOneRadiusAtBox (rn lLo lHi u1 u2 u3 u4 : ℕ) : Bool :=
  let inv1mr2 := (40000 * tailScale + (40000 - rn * rn) - 1) / (40000 - rn * rn)
  let p1 := tailMulHi twoDivPiHiS (invSqrt1mr2HiS rn)
  let p2 := tailMulHi p1 inv1mr2
  let p3 := tailMulHi p2 inv1mr2
  let p4 := tailMulHi p3 inv1mr2
  let q2_0 := (rn * tailScale + 199) / 200
  let q2_1 := ((200 - rn) * tailScale + 199) / 200
  let q3_0 := ((2 * rn * rn + 40000) * tailScale + 39999) / 40000
  let q3_1 := ((2 * (200 - rn) * (2 * rn - 200)) * tailScale + 39999) / 40000
  let q3_2 := (((200 - rn) * (200 - rn)) * tailScale + 39999) / 40000
  let d3 := 8000000
  let q4_0 := ((3 * rn * (2 * rn * rn + 120000)) * tailScale + d3 - 1) / d3
  let q4_1 := ((9 * (200 - rn) * (2 * rn * rn + 40000 - 400 * rn)) * tailScale + d3 - 1) / d3
  let q4_2 := ((3 * ((200 - rn) * (200 - rn)) * (3 * rn - 400)) * tailScale + d3 - 1) / d3
  let q4_3 := (((200 - rn) * (200 - rn) * (200 - rn)) * tailScale + d3 - 1) / d3
  let ehi := expNegHiS (tailMulLo lLo lLo * 200) (tailScale * (200 + rn))
  let xHi := (tailMulHi lHi lHi * 200 + (200 + rn) - 1) / (200 + rn)
  let x2Hi := tailMulHi xHi xHi
  let x3Hi := tailMulHi x2Hi xHi
  let ew1 := tailMulHi p1 ehi
  let ew2 := tailMulHi (tailMulHi p2 ehi) (q2_0 + tailMulHi q2_1 xHi)
  let ew3 := tailMulHi (tailMulHi p3 ehi)
    (q3_0 + tailMulHi q3_1 xHi + tailMulHi q3_2 x2Hi)
  let ew4 := tailMulHi (tailMulHi p4 ehi)
    (q4_0 + tailMulHi q4_1 xHi + tailMulHi q4_2 x2Hi + tailMulHi q4_3 x3Hi)
  let s1 := fastSqrtSHi ew1
  let s2 := fastSqrtSHi ew2
  let s3 := fastSqrtSHi ew3
  let s4 := fastSqrtSHi ew4
  let u1_2 := tailMulHi u1 u1
  let u1_3 := tailMulHi u1_2 u1
  let u1_4 := tailMulHi u1_2 u1_2
  ew1 * tailScale ≤ s1 * s1 &&
  ew2 * tailScale ≤ s2 * s2 &&
  ew3 * tailScale ≤ s3 * s3 &&
  ew4 * tailScale ≤ s4 * s4 &&
  s1 ≤ outerPsiCapS rn 1 0 &&
  s2 ≤ outerPsiCapS rn 2 0 &&
  s3 ≤ outerPsiCapS rn 3 0 &&
  s4 ≤ outerPsiCapS rn 4 0 &&
  tailMulHi s1 u1 ≤ outerPsiCapS rn 0 1 &&
  tailMulHi s2 u1 ≤ outerPsiCapS rn 1 1 &&
  tailMulHi s3 u1 ≤ outerPsiCapS rn 2 1 &&
  tailMulHi s4 u1 ≤ outerPsiCapS rn 3 1 &&
  tailMulHi s2 u1_2 + tailMulHi s1 u2 ≤ outerPsiCapS rn 0 2 &&
  tailMulHi s3 u1_2 + tailMulHi s2 u2 ≤ outerPsiCapS rn 1 2 &&
  tailMulHi s4 u1_2 + tailMulHi s3 u2 ≤ outerPsiCapS rn 2 2 &&
  tailMulHi s3 u1_3 + 3 * tailMulHi s2 (tailMulHi u1 u2) + tailMulHi s1 u3 ≤
    outerPsiCapS rn 0 3 &&
  tailMulHi s4 u1_3 + 3 * tailMulHi s3 (tailMulHi u1 u2) + tailMulHi s2 u3 ≤
    outerPsiCapS rn 1 3 &&
  tailMulHi s4 u1_4 + 6 * tailMulHi s3 (tailMulHi u1_2 u2) +
    tailMulHi s2 (3 * tailMulHi u2 u2 + 4 * tailMulHi u1 u3) +
    tailMulHi s1 u4 ≤ outerPsiCapS rn 0 4

def runOuter512 : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | rem + 1, zCur, zStep =>
      let b := 512 - (rem + 1)
      let okInit := if b % 16 == 0 then trigNat12Valid ((2 * b + 1) * 1257) 409600 else true
      let z1 := if b % 16 == 0 then trigNat12 ((2 * b + 1) * 1257) 409600 else zCur
      if !okInit || !(validCSR z1) then false else
      let z2 := cMulNat z1 z1; if !(validCSR z2) then false else
      let z3 := cMulNat z2 z1; if !(validCSR z3) then false else
      let z5 := cMulNat z3 z2; if !(validCSR z5) then false else
      let z7 := cMulNat z5 z2; if !(validCSR z7) then false else
      let z8 := cMulNat z7 z1; if !(validCSR z8) then false else
      let z16 := cMulNat z8 z8; if !(validCSR z16) then false else
      let z24 := cMulNat z16 z8; if !(validCSR z24) then false else
      let z32 := cMulNat z16 z16; if !(validCSR z32) then false else
      let zbs := [z1, z3, z5, z7, z8, z16, z24, z32]
      let res0 := evalAbsErrNat 0 (outAmpSign 0) (outAmpMag 0) zbs
      let rad0 := ((0x3fffffff + res0.2) >>> 30) + 1 +
        (102399 + outerDerivBoundS 1 * 1257) / 102400
      let lLo := (res0.1 >>> 30) - rad0
      let lHi := ((0x3fffffff + res0.1) >>> 30) + rad0
      let u1 := evalUbNat 1 ((102399 + outerDerivBoundS 2 * 1257) / 102400)
        (outAmpSign 1) (outAmpMag 1) zbs
      let u2 := evalUbNat 2 ((102399 + outerDerivBoundS 3 * 1257) / 102400)
        (outAmpSign 2) (outAmpMag 2) zbs
      let u3 := evalUbNat 3 ((102399 + outerDerivBoundS 4 * 1257) / 102400)
        (outAmpSign 3) (outAmpMag 3) zbs
      let u4 := evalUbNat 4 ((102399 + outerDerivBoundS 5 * 1257) / 102400)
        (outAmpSign 4) (outAmpMag 4) zbs
      let zNext := cMulNat z1 zStep
      if !(validCSR zNext) then false else
      if checkOneRadiusAtBox 164 lLo lHi u1 u2 u3 u4 &&
         checkOneRadiusAtBox 174 lLo lHi u1 u2 u3 u4 then
        runOuter512 rem zNext zStep
      else false

def checkOuter512 : Bool :=
  if !(trigNat12Valid 2514 409600) then false else
  let zStep := trigNat12 2514 409600
  if !(validCSR zStep) then false else
  runOuter512 512 zStep zStep

def evalPengPolyLoop (bases : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (Bool × ℕ × ℕ × ℕ × ℕ × ℕ)
  | 0, _, _, rp, rn, ip, in_, err => (true, rp, rn, ip, in_, err)
  | rem + 1, zcIn, z2, rp, rn, ip, in_, err =>
      let d := 41 - (rem + 1)
      let zcB := if d % 8 == 0 then bases (d / 8) else zcIn
      if !(validCSR zcB) then (false, 0, 0, 0, 0, 0) else
      let cOff := zcB &&& mask64
      let sOff := (zcB >>> 64) &&& mask64
      let zr := zcB >>> 128
      let zcSign := if cOff ≥ csrOff then 1 else 0
      let zcMag := if cOff ≥ csrOff then cOff - csrOff else csrOff - cOff
      let zsSign := if sOff ≥ csrOff then 1 else 0
      let zsMag := if sOff ≥ csrOff then sOff - csrOff else csrOff - sOff
      let pSign := pengAmpSign d
      let pMag := pengAmpMag d
      let pr := pMag * zcMag
      let pi := pMag * zsMag
      let nrp := if pSign == zcSign then rp + pr else rp
      let nrn := if pSign == zcSign then rn else rn + pr
      let nip := if pSign == zsSign then ip + pi else ip
      let nin := if pSign == zsSign then in_ else in_ + pi
      let nerr := err + pMag * zr + zcMag + zsMag + 2 * zr
      let zNext := if rem == 0 || (d + 1) % 8 == 0 then zcB else cMulNat zcB z2
      if nrp + nrn + nip + nin + nerr + zNext == 0 then
        evalPengPolyLoop bases rem 0 z2 0 0 0 0 0
      else
        evalPengPolyLoop bases rem zNext z2 nrp nrn nip nin nerr

def evalPengPolyK (pLen : ℕ) (bases : ℕ → ℕ) (z1 z2 : ℕ) :
    Bool × ℕ × ℕ × ℕ × ℕ × ℕ :=
  evalPengPolyLoop bases pLen z1 z2 0 0 0 0 0

def evalPengPoly41 (bases : ℕ → ℕ) (z1 z2 : ℕ) :
    Bool × ℕ × ℕ × ℕ × ℕ × ℕ :=
  evalPengPolyK 41 bases z1 z2

def eulerA1S : ℕ := 1278182268
def eulerA2S : ℕ := 1932305787
def eulerA3S : ℕ := 5563378513
def eulerA4S : ℕ := 104676083945

def fdb4Nat (m10 m01 m20 m11 m02 m30 m21 m12 m03 m40 m31 m22 m13 m04 : ℕ) : ℕ :=
  let c20 := 4 * tailMulHi eulerA1S eulerA3S + 3 * tailMulHi eulerA2S eulerA2S
  let c11 := 4 * eulerA3S + 6 * eulerA2S + 4 * eulerA1S
  let a1_2 := tailMulHi eulerA1S eulerA1S
  let a1_3 := tailMulHi a1_2 eulerA1S
  let a1_4 := tailMulHi a1_2 a1_2
  let c30 := 6 * tailMulHi a1_2 eulerA2S
  let c21 := 12 * tailMulHi eulerA1S eulerA2S + 6 * a1_2
  let c12 := 6 * eulerA2S + 12 * eulerA1S
  tailMulHi eulerA4S m10 + m01 +
  tailMulHi c20 m20 + tailMulHi c11 m11 + 7 * m02 +
  tailMulHi c30 m30 + tailMulHi c21 m21 + tailMulHi c12 m12 + 6 * m03 +
  tailMulHi a1_4 m40 + 4 * tailMulHi a1_3 m31 + 6 * tailMulHi a1_2 m22 +
  4 * tailMulHi eulerA1S m13 + m04

def g1dOuterNat (k wc wsAbs wr : ℕ) : (Bool × ℕ) :=
  if wc ≤ wr + 100000 then (false, 0) else
  let reLo := wc - wr
  let ayLo := if wsAbs ≥ wr then wsAbs - wr else 0
  let n2Lo := reLo * reLo + ayLo * ayLo
  let normLo := fastIsqrtLo n2Lo
  if normLo ≤ 100000 || !(normLo * normLo ≤ n2Lo) then (false, 0) else
  let n2HiS := (0x3fffffff + ((wc + wr) * (wc + wr) + (wsAbs + wr) * (wsAbs + wr))) >>> 30
  let normHi := fastSqrtSHi n2HiS
  if !(n2HiS * tailScale ≤ normHi * normHi) then (false, 0) else
  let ratioHi := (normHi * tailScale + reLo - 1) / reLo
  let sqRatio := fastSqrtSHi ratioHi
  if !(ratioHi * tailScale ≤ sqRatio * sqRatio) then (false, 0) else
  let invSum := (0x1000000000000000 + normLo - 1) / normLo +
    (0x1000000000000000 + reLo - 1) / reLo
  let pw :=
    match k with
    | 0 => tailScale
    | 1 => invSum
    | 2 => tailMulHi invSum invSum
    | 3 => tailMulHi (tailMulHi invSum invSum) invSum
    | _ => tailMulHi (tailMulHi invSum invSum) (tailMulHi invSum invSum)
  let odf := match k with | 0 => 1 | 1 => 1 | 2 => 3 | 3 => 15 | _ => 105
  (true, ((odf * tailMulHi sqRatio pw) + ((1 <<< k) - 1)) >>> k)

def runPanels192 : ℕ → ℕ → ℕ → ℕ → (Bool × ℕ)
  | 0, _, _, intSq => (true, intSq)
  | rem + 1, zCur, zStep, intSq =>
      let idx := 192 - (rem + 1)
      let dTh : ℕ := 1920000000
      let step : ℕ := 15707960
      let tLoN := idx * step
      let tHiN := if idx == 191 then 192 * 15707964 else (idx + 1) * step
      let dthN := tHiN - tLoN
      let okInit :=
        if idx == 191 then trigNat12Valid (tLoN + tHiN) (2 * dTh)
        else if idx % 4 == 0 then trigNat12Valid ((2 * idx + 1) * step) (2 * dTh)
        else true
      let z1 :=
        if idx == 191 then trigNat12 (tLoN + tHiN) (2 * dTh)
        else if idx % 4 == 0 then trigNat12 ((2 * idx + 1) * step) (2 * dTh)
        else zCur
      if !okInit || !(validCSR z1) then (false, 0) else
      let z2 := cMulNat z1 z1; if !(validCSR z2) then (false, 0) else
      let z4 := cMulNat z2 z2; if !(validCSR z4) then (false, 0) else
      let z8 := cMulNat z4 z4; if !(validCSR z8) then (false, 0) else
      let z16 := cMulNat z8 z8; if !(validCSR z16) then (false, 0) else
      let z17 := cMulNat z16 z1; if !(validCSR z17) then (false, 0) else
      let z33 := cMulNat z16 z17; if !(validCSR z33) then (false, 0) else
      let z49 := cMulNat z16 z33; if !(validCSR z49) then (false, 0) else
      let z65 := cMulNat z16 z49; if !(validCSR z65) then (false, 0) else
      let z81 := cMulNat z16 z65; if !(validCSR z81) then (false, 0) else
      let bases : ℕ → ℕ := fun q =>
        match q with | 0 => z1 | 1 => z17 | 2 => z33 | 3 => z49 | 4 => z65 | _ => z81
      let (okP, rp, rn, ip, in_, aErr) := evalPengPoly41 bases z1 z2
      if !okP then (false, 0) else
      let acSign := if rp ≥ rn then 1 else 0
      let acMag := (if rp ≥ rn then rp - rn else rn - rp) >>> 30
      let asMag := (if ip ≥ in_ then ip - in_ else in_ - ip) >>> 30
      let radA := 2003 + ((0x3fffffff + aErr) >>> 30) +
        ((2 * dTh - 1) + eulerA1S * dthN) / (2 * dTh)
      let c1Off := z1 &&& mask64
      let s1Off := (z1 >>> 64) &&& mask64
      let r1 := z1 >>> 128
      let radB := 2000 + r1 + ((2 * dTh - 1) + tailScale * dthN) / (2 * dTh)
      let zNext := if idx < 191 && (idx + 1) % 4 != 0 then cMulNat z1 zStep else z1
      if !(validCSR zNext) then (false, 0) else
      if idx < 65 then
        let rnTarget := if idx < 15 then 164 else 174
        let na2S := (0x3fffffff + ((acMag + radA) * (acMag + radA) + (asMag + radA) * (asMag + radA))) >>> 30
        let normAHi := fastSqrtSHi na2S
        if !(na2S * tailScale ≤ normAHi * normAHi) || !(normAHi * 200 ≤ rnTarget * tailScale) then
          (false, 0)
        else
          let bp := innerFdb4CapS rnTarget
          let dthS := ((dTh - 1) + dthN * tailScale) / dTh
          let nextSq := intSq + dthS * ((0x3fffffff + bp * bp) >>> 30)
          if nextSq == 0 then runPanels192 rem zNext zStep 0
          else runPanels192 rem zNext zStep nextSq
      else
        if acMag ≥ tailScale then (false, 0) else
        let wcAp := if acSign == 1 then tailScale + acMag else tailScale - acMag
        let wcAm := if acSign == 1 then tailScale - acMag else tailScale + acMag
        -- Note b = -z1: Re(1 + b) = S - c1 = S + csrOff - c1Off; Re(1 - b) = S + c1 = S + c1Off - csrOff!
        let wcBp := (tailScale + csrOff) - c1Off
        let wcBm := (tailScale + c1Off) - csrOff
        let bsMag := if s1Off ≥ csrOff then s1Off - csrOff else csrOff - s1Off
        let (ok0, gp0) := g1dOuterNat 0 wcAp asMag radA
        let (ok1, gp1) := g1dOuterNat 1 wcAp asMag radA
        let (ok2, gp2) := g1dOuterNat 2 wcAp asMag radA
        let (ok3, gp3) := g1dOuterNat 3 wcAp asMag radA
        let (ok4, gp4) := g1dOuterNat 4 wcAp asMag radA
        let (ok5, gm0) := g1dOuterNat 0 wcAm asMag radA
        let (ok6, gm1) := g1dOuterNat 1 wcAm asMag radA
        let (ok7, gm2) := g1dOuterNat 2 wcAm asMag radA
        let (ok8, gm3) := g1dOuterNat 3 wcAm asMag radA
        let (ok9, gm4) := g1dOuterNat 4 wcAm asMag radA
        let (ok10, hp0) := g1dOuterNat 0 wcBp bsMag radB
        let (ok11, hp1) := g1dOuterNat 1 wcBp bsMag radB
        let (ok12, hp2) := g1dOuterNat 2 wcBp bsMag radB
        let (ok13, hp3) := g1dOuterNat 3 wcBp bsMag radB
        let (ok14, hp4) := g1dOuterNat 4 wcBp bsMag radB
        let (ok15, hm0) := g1dOuterNat 0 wcBm bsMag radB
        let (ok16, hm1) := g1dOuterNat 1 wcBm bsMag radB
        let (ok17, hm2) := g1dOuterNat 2 wcBm bsMag radB
        let (ok18, hm3) := g1dOuterNat 3 wcBm bsMag radB
        let (ok19, hm4) := g1dOuterNat 4 wcBm bsMag radB
        if !(ok0 && ok1 && ok2 && ok3 && ok4 && ok5 && ok6 && ok7 && ok8 && ok9 &&
             ok10 && ok11 && ok12 && ok13 && ok14 && ok15 && ok16 && ok17 && ok18 && ok19) then
          (false, 0)
        else
          let pa0 := tailMulHi gp0 gm0
          let pa1 := tailMulHi gp0 gm1 + tailMulHi gp1 gm0
          let pa2 := tailMulHi gp0 gm2 + 2 * tailMulHi gp1 gm1 + tailMulHi gp2 gm0
          let pa3 := tailMulHi gp0 gm3 + 3 * tailMulHi gp1 gm2 + 3 * tailMulHi gp2 gm1 + tailMulHi gp3 gm0
          let pa4 := tailMulHi gp0 gm4 + 4 * tailMulHi gp1 gm3 + 6 * tailMulHi gp2 gm2 +
            4 * tailMulHi gp3 gm1 + tailMulHi gp4 gm0
          let d0 := tailMulHi hp0 hm0
          let d1 := tailMulHi hp0 hm1 + tailMulHi hp1 hm0
          let d2 := tailMulHi hp0 hm2 + 2 * tailMulHi hp1 hm1 + tailMulHi hp2 hm0
          let d3_ := tailMulHi hp0 hm3 + 3 * tailMulHi hp1 hm2 + 3 * tailMulHi hp2 hm1 + tailMulHi hp3 hm0
          let d4 := tailMulHi hp0 hm4 + 4 * tailMulHi hp1 hm3 + 6 * tailMulHi hp2 hm2 +
            4 * tailMulHi hp3 hm1 + tailMulHi hp4 hm0
          let d0_2 := tailMulHi d0 d0; let d0_3 := tailMulHi d0_2 d0; let d0_4 := tailMulHi d0_2 d0_2
          let d1_2 := tailMulHi d1 d1; let d1_3 := tailMulHi d1_2 d1; let d1_4 := tailMulHi d1_2 d1_2
          let d2_2 := tailMulHi d2 d2
          let aux0 := d0_4
          let aux1 := 4 * tailMulHi d1 d0_3
          let aux2 := 4 * tailMulHi d2 d0_3 + 12 * tailMulHi d1_2 d0_2
          let aux3 := 4 * tailMulHi d3_ d0_3 + 36 * tailMulHi (tailMulHi d2 d1) d0_2 + 24 * tailMulHi d1_3 d0
          let aux4 := 4 * tailMulHi d4 d0_3 + 48 * tailMulHi (tailMulHi d3_ d1) d0_2 +
            36 * tailMulHi d2_2 d0_2 + 144 * tailMulHi (tailMulHi d2 d1_2) d0 + 24 * d1_4
          let mOut (paV auxV : ℕ) := tailMulHi piDivTwoHiS (tailMulHi paV auxV)
          let bp := fdb4Nat
            (mOut pa1 aux0) (mOut pa0 aux1)
            (mOut pa2 aux0) (mOut pa1 aux1) (mOut pa0 aux2)
            (mOut pa3 aux0) (mOut pa2 aux1) (mOut pa1 aux2) (mOut pa0 aux3)
            (mOut pa4 aux0) (mOut pa3 aux1) (mOut pa2 aux2) (mOut pa1 aux3) (mOut pa0 aux4)
          let dthS := ((dTh - 1) + dthN * tailScale) / dTh
          let nextSq := intSq + dthS * ((0x3fffffff + bp * bp) >>> 30)
          if nextSq == 0 then runPanels192 rem zNext zStep 0
          else runPanels192 rem zNext zStep nextSq

def certifiedC4Cap : ℕ := 20390003

def checkPanels192 : Bool :=
  let dTh : ℕ := 1920000000
  let step : ℕ := 15707960
  if !(trigNat12Valid (2 * step) (2 * dTh)) then false else
  let zStep := trigNat12 (2 * step) (2 * dTh)
  if !(validCSR zStep) then false else
  let res := runPanels192 192 zStep zStep 0
  if !res.1 then false else
  let c4SqS := tailMulHi twoDivPiHiS ((0x3fffffff + res.2) >>> 30)
  c4SqS ≤ certifiedC4Cap * certifiedC4Cap * tailScale

set_option maxRecDepth 20000 in
theorem all_three_tail_certificates_true :
    checkInner165 = true ∧
    checkOuter512 = true ∧
    checkPanels192 = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

end

end TruthMines.RealGrothendieckConstant
