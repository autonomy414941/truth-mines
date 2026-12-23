module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalTateCorrection

/-!
# Rational local correction on a minimal Weierstrass equation

The actual Silverman formula yields bounded denominators on all reduction
types, with no exception at residue two or three. The depth-three cusp
is treated separately: its correction has denominator two.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open WeierstrassCurve IsUltrametricDist IsLocalRing
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open LocalReduction
open scoped Classical

set_option autoImplicit false

section Cusp

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private theorem sub_bound {a b : K} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ‖a - b‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact (norm_add_le_max _ _).trans (max_le ha (by simpa only [norm_neg] using hb))

private theorem add_bound {a b : K} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ‖a + b‖ ≤ r := (norm_add_le_max _ _).trans (max_le ha hb)

private theorem disc_bound (W : WeierstrassCurve K) {R : ℝ}
    (h₁ : ‖W.b₂‖ ^ 2 * ‖W.b₈‖ ≤ R)
    (h₂ : ‖W.b₄‖ ^ 3 ≤ R)
    (h₃ : ‖W.b₆‖ ^ 2 ≤ R)
    (h₄ : ‖W.b₂‖ * ‖W.b₄‖ * ‖W.b₆‖ ≤ R) :
    ‖W.Δ‖ ≤ R := by
  unfold WeierstrassCurve.Δ
  apply add_bound (sub_bound (sub_bound ?_ ?_) ?_) ?_
  · simpa only [norm_mul, norm_neg, norm_pow] using h₁
  · rw [norm_mul, norm_pow]
    have h8 : ‖(8 : K)‖ ≤ 1 := by simpa using norm_natCast_le_one K 8
    exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) 3) h8).trans h₂
  · rw [norm_mul, norm_pow]
    have h27 : ‖(27 : K)‖ ≤ 1 := by simpa using norm_natCast_le_one K 27
    exact (mul_le_of_le_one_left (sq_nonneg _) h27).trans h₃
  · simp only [norm_mul]
    calc
      ‖(9 : K)‖ * ‖W.b₂‖ * ‖W.b₄‖ * ‖W.b₆‖ =
          ‖(9 : K)‖ * (‖W.b₂‖ * ‖W.b₄‖ * ‖W.b₆‖) := by ring
      _ ≤ ‖W.b₂‖ * ‖W.b₄‖ * ‖W.b₆‖ :=
        mul_le_of_le_one_left (by positivity) (norm_natCast_le_one K 9)
      _ ≤ R := h₄

private theorem cusp_norm_invariants (W : WeierstrassCurve K) (h₆ : W.a₆ = 0)
    (h₁ : ‖W.a₁‖ ≤ 1) (h₂ : ‖W.a₂‖ ≤ 1) :
    ‖W.b₂‖ ≤ 1 ∧ ‖W.b₄‖ ≤ max ‖W.a₃‖ ‖W.a₄‖ ∧ ‖W.b₆‖ = ‖W.a₃‖ ^ 2 := by
  refine ⟨?_, ?_, by rw [WeierstrassCurve.b₆, h₆, mul_zero, add_zero, norm_pow]⟩
  · unfold WeierstrassCurve.b₂
    apply add_bound
    · rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) h₁
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one K 4)).trans h₂
  · unfold WeierstrassCurve.b₄
    apply add_bound
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one K 2)).trans (le_max_right _ _)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) h₁).trans (le_max_left _ _)

private theorem cusp_b8_norm_of_a3_lt_a4 (W : WeierstrassCurve K) (h₆ : W.a₆ = 0)
    (h₁ : ‖W.a₁‖ ≤ 1) (h₂ : ‖W.a₂‖ ≤ 1) (h : ‖W.a₃‖ < ‖W.a₄‖) :
    ‖W.b₈‖ = ‖W.a₄‖ ^ 2 := by
  have ht : 0 < ‖W.a₄‖ := (norm_nonneg _).trans_lt h
  have hL : ‖-(W.a₁ * W.a₃ * W.a₄)‖ < ‖W.a₄‖ ^ 2 := by
    simp only [norm_neg, norm_mul]
    have hL' := mul_le_of_le_one_left (norm_nonneg W.a₃) h₁
    exact ((mul_le_mul_of_nonneg_right hL' ht.le).trans_lt
      (mul_lt_mul_of_pos_right h ht)).trans_le (by rw [sq])
  have hR : ‖W.a₂ * W.a₃ ^ 2‖ < ‖W.a₄‖ ^ 2 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) h₂).trans_lt
      (pow_lt_pow_left₀ h (norm_nonneg _) (by decide))
  have hsum : ‖-(W.a₁ * W.a₃ * W.a₄) + W.a₂ * W.a₃ ^ 2‖ < ‖-(W.a₄ ^ 2)‖ := by
    rw [norm_neg, norm_pow]
    exact (norm_add_le_max _ _).trans_lt (max_lt hL hR)
  simp only [WeierstrassCurve.b₈, h₆, mul_zero, add_zero, zero_sub]
  rw [sub_eq_add_neg, norm_add_eq_max_of_norm_ne_norm hsum.ne, max_eq_right hsum.le, norm_neg,
    norm_pow]

/-- Direct b-quantity bounds for the two actual Silverman cusp branches. -/
private theorem centered_additive_mu_bounds (W : WeierstrassCurve K)
    (h₆ : W.a₆ = 0) (h₁ : ‖W.a₁‖ ≤ 1) (h₂ : ‖W.a₂‖ ≤ 1)
    (h₃ : ‖W.a₃‖ ≤ 1) (h₄ : ‖W.a₄‖ ≤ 1) :
    (‖W.b₈‖ ≤ ‖W.a₃‖ ^ 3 → ‖W.Δ‖ ≤ ‖W.a₃‖ ^ 3) ∧
    (‖W.a₃‖ ^ 3 < ‖W.b₈‖ → ‖W.Δ‖ ≤ ‖W.b₈‖) := by
  obtain ⟨hb₂,hb₄,hb₆⟩ := cusp_norm_invariants W h₆ h₁ h₂
  have hdisc_small (h₄' : ‖W.a₄‖ ≤ ‖W.a₃‖) :
      ‖W.Δ‖ ≤ max ‖W.b₈‖ (‖W.a₃‖ ^ 3) := by
    have hb₄' := hb₄.trans_eq (max_eq_left h₄')
    refine disc_bound W ?_ ?_ ?_ ?_
    · exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hb₂)).trans
        (le_max_left _ _)
    · exact (pow_le_pow_left₀ (norm_nonneg _) hb₄' 3).trans (le_max_right _ _)
    · rw [hb₆, ← pow_mul]
      exact (show ‖W.a₃‖ ^ 4 ≤ ‖W.a₃‖ ^ 3 by
        rw [pow_succ]
        exact mul_le_of_le_one_right (by positivity) h₃).trans (le_max_right _ _)
    · calc
        ‖W.b₂‖ * ‖W.b₄‖ * ‖W.b₆‖ ≤ ‖W.a₃‖ * (‖W.a₃‖ ^ 2) := by
          rw [hb₆]
          exact mul_le_mul_of_nonneg_right
            ((mul_le_of_le_one_left (norm_nonneg _) hb₂).trans hb₄') (sq_nonneg _)
        _ = ‖W.a₃‖ ^ 3 := by ring
        _ ≤ _ := le_max_right _ _
  constructor
  · intro h
    have hh : ‖W.a₄‖ ≤ ‖W.a₃‖ := by
      by_contra hn
      have hlt := lt_of_not_ge hn
      rw [cusp_b8_norm_of_a3_lt_a4 W h₆ h₁ h₂ hlt] at h
      have hsq := pow_lt_pow_left₀ hlt (norm_nonneg _) (by decide : 2 ≠ 0)
      have he : ‖W.a₃‖ ^ 3 ≤ ‖W.a₃‖ ^ 2 := by
        rw [pow_succ]
        exact mul_le_of_le_one_right (sq_nonneg _) h₃
      exact hsq.not_ge (h.trans he)
    exact (hdisc_small hh).trans_eq (max_eq_right h)
  · intro h
    by_cases hh : ‖W.a₄‖ ≤ ‖W.a₃‖
    · exact (hdisc_small hh).trans_eq (max_eq_left h.le)
    · have hlt := lt_of_not_ge hh
      have hb₄' := hb₄.trans_eq (max_eq_right hlt.le)
      rw [cusp_b8_norm_of_a3_lt_a4 W h₆ h₁ h₂ hlt]
      apply disc_bound W
      · rw [cusp_b8_norm_of_a3_lt_a4 W h₆ h₁ h₂ hlt]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hb₂)
      · exact (pow_le_pow_left₀ (norm_nonneg _) hb₄' 3).trans (by
          rw [pow_succ]
          exact mul_le_of_le_one_right (sq_nonneg _) h₄)
      · rw [hb₆, ← pow_mul]
        calc
          ‖W.a₃‖ ^ 4 ≤ ‖W.a₄‖ ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hlt.le 4
          _ ≤ ‖W.a₄‖ ^ 2 := by
            rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq]
            exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) h₄)
      · rw [hb₆]
        calc
          ‖W.b₂‖ * ‖W.b₄‖ * ‖W.a₃‖ ^ 2 ≤ ‖W.a₄‖ * ‖W.a₄‖ ^ 2 := by
            exact mul_le_mul
              ((mul_le_of_le_one_left (norm_nonneg _) hb₂).trans hb₄')
              (pow_le_pow_left₀ (norm_nonneg _) hlt.le 2) (sq_nonneg _) (norm_nonneg _)
          _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) h₄

/-- Additive singular reduction forces depth at least three. At depth
three the second division-polynomial branch has correction 1/2. -/
private theorem small_centered_discriminant (W : WeierstrassCurve K) (h₆ : W.a₆ = 0)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (h₁ : ‖W.a₁‖ ≤ ρ) (h₂ : ‖W.a₂‖ ≤ ρ) (h₃ : ‖W.a₃‖ ≤ ρ) (h₄ : ‖W.a₄‖ ≤ ρ) :
    ‖W.Δ‖ ≤ ρ^3 ∧ (‖W.Δ‖ = ρ^3 → ‖W.b₈‖ = ρ^2 ∧ ‖W.a₃‖^3 < ‖W.b₈‖) := by
  have hρ₂ : ρ^2 < ρ := by nlinarith only [mul_lt_mul_of_pos_left hρ₁ hρ]
  have hρ₃ : ρ^3 < ρ^2 := by
    nlinarith only [mul_lt_mul_of_pos_left hρ₁ (by positivity : 0 < ρ^2)]
  have hρ₄ : ρ^4 < ρ^3 := by
    nlinarith only [mul_lt_mul_of_pos_left hρ₁ (by positivity : 0 < ρ^3)]
  obtain ⟨_, hb₄, hb₆⟩ := cusp_norm_invariants W h₆ (h₁.trans hρ₁.le) (h₂.trans hρ₁.le)
  have hb₂ : ‖W.b₂‖ ≤ ρ := by
    unfold WeierstrassCurve.b₂
    apply add_bound
    · rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans hρ₂.le
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one K 4)).trans h₂
  have hb₆' : ‖W.b₆‖ ≤ ρ^2 := hb₆.trans_le (pow_le_pow_left₀ (norm_nonneg _) h₃ 2)
  have hBform : W.b₈ = -(W.a₁ * W.a₃ * W.a₄) + W.a₂ * W.a₃^2 - W.a₄^2 := by
    simp only [WeierstrassCurve.b₈, h₆, mul_zero, add_zero, zero_sub]
  have hL : ‖-(W.a₁ * W.a₃ * W.a₄) + W.a₂ * W.a₃^2‖ ≤ ρ^3 := by
    apply add_bound
    · simp only [norm_neg, norm_mul]
      calc
        ‖W.a₁‖ * ‖W.a₃‖ * ‖W.a₄‖ ≤ ρ * ρ * ρ := by gcongr
        _ = ρ^3 := by ring
    · rw [norm_mul, norm_pow]
      calc
        ‖W.a₂‖ * ‖W.a₃‖ ^ 2 ≤ ρ * ρ^2 := by gcongr
        _ = ρ^3 := by ring
  have hb₈ : ‖W.b₈‖ ≤ ρ^2 := by
    rw [hBform]
    exact sub_bound (hL.trans hρ₃.le) (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h₄ 2)
  have hΔ (R : ℝ) (hR : ρ^4 ≤ R) (h4R : ‖W.b₄‖^3 ≤ R) : ‖W.Δ‖ ≤ R := by
    refine disc_bound W ?_ h4R ?_ ?_
    · calc
        ‖W.b₂‖^2 * ‖W.b₈‖ ≤ ρ^2 * ρ^2 := by gcongr
        _ = ρ^4 := by ring
        _ ≤ R := hR
    · exact (pow_le_pow_left₀ (norm_nonneg _) hb₆' 2).trans
        (by simpa only [← pow_mul, Nat.reduceMul] using hR)
    · calc
        ‖W.b₂‖ * ‖W.b₄‖ * ‖W.b₆‖ ≤ ρ * ρ * ρ^2 := by
          gcongr
          exact hb₄.trans (max_le h₃ h₄)
        _ = ρ^4 := by ring
        _ ≤ R := hR
  refine ⟨hΔ _ hρ₄.le (pow_le_pow_left₀ (norm_nonneg _) (hb₄.trans (max_le h₃ h₄)) 3),
    fun hd ↦ ?_⟩
  have ha₄ : ‖W.a₄‖ = ρ := le_antisymm h₄ (by
    by_contra hn
    have hb : ‖W.b₄‖ < ρ := by
      unfold WeierstrassCurve.b₄
      refine (norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one K 2)).trans_lt
          (lt_of_not_ge hn)
      · rw [norm_mul]
        exact (show ‖W.a₁‖ * ‖W.a₃‖ ≤ ρ^2 by rw [sq]; gcongr).trans_lt hρ₂
    have hlt := pow_lt_pow_left₀ hb (norm_nonneg _) (by decide : 3 ≠ 0)
    exact (max_lt hρ₄ hlt).not_ge (hd ▸ hΔ _ (le_max_left _ _) (le_max_right _ _)))
  have hR : ‖-(W.a₄^2)‖ = ρ^2 := by rw [norm_neg, norm_pow, ha₄]
  have hlt : ‖-(W.a₁ * W.a₃ * W.a₄) + W.a₂ * W.a₃^2‖ < ‖-(W.a₄^2)‖ := by
    rw [hR]
    exact hL.trans_lt hρ₃
  have hb₈exact : ‖W.b₈‖ = ρ^2 := by
    rw [hBform, sub_eq_add_neg, norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le, hR]
  exact ⟨hb₈exact, (pow_le_pow_left₀ (norm_nonneg _) h₃ 3).trans_lt (hb₈exact ▸ hρ₃)⟩

end Cusp

variable {A : Type*} [Field A] [NumberField A]

/-- The nonnegative discriminant depth used in finite-place reconstruction. -/
noncomputable def tateDiscriminantDepth (v : FinPlace A)
    (W : WeierstrassCurve v.place.Completion) : ℕ :=
  (completionOrder v W.Δ).toNat

/-- Relate the natural algorithm parameter to the actual order. -/
theorem tateDiscriminantDepth_eq_order (v : FinPlace A)
    (W : WeierstrassCurve v.place.Completion) [W.IsElliptic]
    [W.IsIntegral (integers v.place.Completion)] :
    (tateDiscriminantDepth v W : ℤ) = completionOrder v W.Δ :=
  Int.toNat_of_nonneg ((discreteDuplicationLoss_bounds v W 0).1.trans
    (discreteDuplicationLoss_bounds v W 0).2)

private theorem norm_le_inverse_step (v : FinPlace A) {z : v.place.Completion}
    (h : ‖z‖ < 1) : ‖z‖ ≤ v.step ^ (-1 : ℤ) := by
  by_cases hz : z = 0
  · rw [hz,norm_zero]
    exact zpow_nonneg v.step_pos.le _
  obtain ⟨n,hn⟩ := v.norm_eq_step hz
  rw [hn, ← zpow_zero v.step, zpow_lt_zpow_iff_right₀ v.one_lt_step] at h
  rw [hn, zpow_le_zpow_iff_right₀ v.one_lt_step]
  omega

private theorem completionPoleOrder_zero_of_norm_le_one (v : FinPlace A)
    {x : v.place.Completion} (hx : ‖x‖ ≤ 1) : completionPoleOrder v x = 0 := by
  have h := log_max_one_norm_eq_poleOrder v x
  rw [max_eq_left hx, Real.log_one] at h
  have h0 := (mul_eq_zero.mp h.symm).resolve_right (Real.log_pos v.one_lt_step).ne'
  exact_mod_cast h0

private theorem finiteTateCorrection_eq_of_height_value (v : FinPlace A)
    (W : WeierstrassCurve v.place.Completion) [W.IsElliptic]
    {x y : v.place.Completion} (h : W.toAffine.Nonsingular x y) (q : ℝ)
    (hq : localNeronHeight (NormedField.toAbsoluteValue _) W ⟨Affine.Point.some x y h,by simp⟩ =
      (completionPoleOrder v x - q) * Real.log v.step / 2 +
        (completionOrder v W.Δ : ℝ) * Real.log v.step / 12) :
    finiteTateCorrection v W (Affine.Point.some x y h) = q := by
  have hh := (localNeronHeight_eq_of_finiteTateCorrection v W h).symm.trans hq
  apply mul_right_cancel₀ (Real.log_pos v.one_lt_step).ne'
  linarith only [hh]

section FiniteReduction

variable {p : ℕ} [Fact p.Prime] (v : PPlace A p)
local notation "K" => v.place.Completion
local notation "O" => integers K

set_option backward.isDefEq.respectTransparency false in
private theorem finiteTateCorrection_singularAdditive (W : WeierstrassCurve K)
    [hEll : W.IsElliptic] [W.HasAdditiveReduction O] {x y : K} (h : W.toAffine.Nonsingular x y)
    (hs : Affine.Point.some x y h ∉ placeNativeSmoothReductionSubgroup v W) :
    let d := tateDiscriminantDepth v.val W
    let μ := finiteTateCorrection v.val W (Affine.Point.some x y h)
    μ ≤ (d : ℝ)/4 ∧ ∃ a : ℤ, ∃ b : ℕ, 0 < b ∧ b ≤ max 1 d ∧ μ = (a : ℝ)/b := by
  let w := v.val
  let W' : WeierstrassCurve w.place.Completion := W
  let : W'.IsElliptic := hEll
  let : W'.IsIntegral (integers w.place.Completion) := (inferInstance : W.IsIntegral O)
  let d := tateDiscriminantDepth w W
  let L := Real.log w.step
  let u := w.step ^ (-1 : ℤ)
  let μ := finiteTateCorrection w W (Affine.Point.some x y h)
  change μ ≤ (d : ℝ)/4 ∧ ∃ a : ℤ, ∃ b : ℕ, 0 < b ∧ b ≤ max 1 d ∧ μ = (a : ℝ)/b
  have hL : 0 < L := Real.log_pos w.one_lt_step
  have hd : completionOrder w W.Δ = (d : ℤ) := (tateDiscriminantDepth_eq_order w W).symm
  have hu : 0 < u := zpow_pos w.step_pos _
  have hu₁ : u < 1 := by
    change w.step ^ (-1 : ℤ) < 1
    rw [zpow_neg_one]
    exact inv_lt_one_of_one_lt₀ w.one_lt_step
  obtain ⟨V,h₆,h₁,h₂,h₃,h₄,hΔ,_,_,hx,hHeight⟩ :=
    finitePlace_localNeronHeight_singularAdditive_centered v W h hs
  change localNeronHeight (NormedField.toAbsoluteValue w.place.Completion) W
    ⟨Affine.Point.some x y h,by simp⟩ = _ at hHeight
  have hx₀ := completionPoleOrder_zero_of_norm_le_one w hx
  have hV₀ : 0 < ‖V.Δ‖ := by rw [hΔ]; exact norm_pos_iff.mpr W.isUnit_Δ.ne_zero
  have hVLog : Real.log ‖V.Δ‖ = -(d : ℝ)*L := by
    rw [hΔ]
    have hlog := log_norm_eq_negative_completionOrder w (x := W.Δ) W.isUnit_Δ.ne_zero
    rw [hd,Int.cast_natCast] at hlog
    exact hlog
  have hVOrd : ‖V.Δ‖ = w.step ^ (-(d : ℤ)) := by
    rw [hΔ]
    have hn := norm_eq_step_neg_order w (x := W.Δ) W.isUnit_Δ.ne_zero
    rw [hd] at hn
    exact hn
  have h₁' := norm_le_inverse_step w h₁
  have h₂' := norm_le_inverse_step w h₂
  have h₃' := norm_le_inverse_step w h₃
  have h₄' := norm_le_inverse_step w h₄
  obtain ⟨hDepth,hDepth3⟩ := small_centered_discriminant V h₆ hu hu₁ h₁' h₂' h₃' h₄'
  have hu3 : u^3 = w.step ^ (-3 : ℤ) := by
    dsimp [u]
    rw [← zpow_natCast, ← zpow_mul]
    norm_num
  have hd3 : 3 ≤ d := by
    rw [hVOrd,hu3,zpow_le_zpow_iff_right₀ w.one_lt_step,neg_le_neg_iff] at hDepth
    exact_mod_cast hDepth
  obtain ⟨hMain₁,hMain₂⟩ := centered_additive_mu_bounds V h₆ h₁.le h₂.le h₃.le h₄.le
  by_cases hb : ‖V.b₈‖ ≤ ‖V.a₃‖^3
  · have hz : V.a₃ ≠ 0 := by
      intro hz
      simpa [hz] using hV₀.trans_le (hMain₁ hb)
    let k := completionOrder w V.a₃
    have hkLog : Real.log ‖V.a₃‖ = -(k : ℝ)*L :=
      log_norm_eq_negative_completionOrder w hz
    have hMu : μ = 2 * (k : ℝ) / 3 := by
      apply finiteTateCorrection_eq_of_height_value w W h
      rw [hHeight,ite_eq_left hb,hVLog,hkLog,hx₀,Nat.cast_zero,hd,Int.cast_natCast]
      change _ = (0 - 2 * (k : ℝ) / 3) * L / 2 + (d : ℝ) * L / 12
      ring
    have hLog := Real.log_le_log hV₀ (hMain₁ hb)
    rw [Real.log_pow,hVLog,hkLog] at hLog
    norm_num at hLog
    have hOrd : 3*(k : ℝ) ≤ d := le_of_mul_le_mul_right (by linarith only [hLog]) hL
    refine ⟨?_,2*k,3,by decide,le_trans hd3 (le_max_right _ _),?_⟩
    · rw [hMu]
      linarith only [hOrd,Nat.cast_nonneg (α := ℝ) d]
    · rw [hMu]
      push_cast
      ring
  · have hlt := lt_of_not_ge hb
    have hz : V.b₈ ≠ 0 := norm_pos_iff.mp ((pow_nonneg (norm_nonneg V.a₃) 3).trans_lt hlt)
    let k := completionOrder w V.b₈
    have hkLog : Real.log ‖V.b₈‖ = -(k : ℝ)*L := log_norm_eq_negative_completionOrder w hz
    have hMu : μ = (k : ℝ) / 4 := by
      apply finiteTateCorrection_eq_of_height_value w W h
      rw [hHeight,ite_eq_right hb,hVLog,hkLog,hx₀,Nat.cast_zero,hd,Int.cast_natCast]
      change _ = (0 - (k : ℝ) / 4) * L / 2 + (d : ℝ) * L / 12
      ring
    have hLog := Real.log_le_log hV₀ (hMain₂ hlt)
    rw [hVLog,hkLog] at hLog
    have hOrd : (k : ℝ) ≤ d := le_of_mul_le_mul_right (by linarith only [hLog]) hL
    refine ⟨by rw [hMu]; linarith only [hOrd], ?_⟩
    by_cases hd4 : 4 ≤ d
    · exact ⟨k,4,by decide,le_trans hd4 (le_max_right _ _),by simpa using hMu⟩
    · have hd_eq : d = 3 := by omega
      have hV3 : ‖V.Δ‖ = u^3 := by rw [hVOrd,hu3,hd_eq]; rfl
      have hk : k = 2 := by
        apply completionOrder_eq_of_norm_eq_step w
        calc
          ‖(V.b₈ : w.place.Completion)‖ = u^2 := (hDepth3 hV3).1
          _ = w.step ^ (-2 : ℤ) := by
            dsimp [u]
            rw [← zpow_natCast, ← zpow_mul]
            norm_num
      exact ⟨1,2,by decide,le_trans (by omega : 2 ≤ d) (le_max_right _ _),
        by rw [hMu,hk]; norm_num⟩

set_option backward.isDefEq.respectTransparency false in
private theorem finiteTateCorrection_singularMultiplicative (W : WeierstrassCurve K)
    [hEll : W.IsElliptic] [W.HasMultiplicativeReduction O] {x y : K} (h : W.toAffine.Nonsingular x y)
    (hs : Affine.Point.some x y h ∉ placeNativeSmoothReductionSubgroup v W) :
    let d := tateDiscriminantDepth v.val W
    let μ := finiteTateCorrection v.val W (Affine.Point.some x y h)
    μ ≤ (d : ℝ)/4 ∧ ∃ a : ℤ, ∃ b : ℕ, 0 < b ∧ b ≤ max 1 d ∧ μ = (a : ℝ)/b := by
  let w := v.val
  let W' : WeierstrassCurve w.place.Completion := W
  let : W'.IsElliptic := hEll
  let : W'.IsIntegral (integers w.place.Completion) := (inferInstance : W.IsIntegral O)
  let d := tateDiscriminantDepth w W
  let L := Real.log w.step
  let μ := finiteTateCorrection w W (Affine.Point.some x y h)
  change μ ≤ (d : ℝ)/4 ∧ ∃ a : ℤ, ∃ b : ℕ, 0 < b ∧ b ≤ max 1 d ∧ μ = (a : ℝ)/b
  have hL : 0 < L := Real.log_pos w.one_lt_step
  have hd : completionOrder w W.Δ = (d : ℤ) := (tateDiscriminantDepth_eq_order w W).symm
  obtain ⟨hHeight,hx,hΔ₁,z,hz⟩ := finitePlace_localNeronHeight_singularMultiplicative_with_norm v W h hs
  change localNeronHeight (NormedField.toAbsoluteValue w.place.Completion) W
    ⟨Affine.Point.some x y h,by simp⟩ = _ at hHeight
  have hΔ₀ : 0 < ‖W.Δ‖ := norm_pos_iff.mpr W.isUnit_Δ.ne_zero
  have hz₀ : z ≠ 0 := norm_pos_iff.mp
    ((Real.sqrt_pos_of_pos hΔ₀).trans_le ((le_max_right _ _).trans_eq hz.symm))
  let k := completionOrder w z
  have hkLog : Real.log ‖z‖ = -(k : ℝ)*L := log_norm_eq_negative_completionOrder w hz₀
  have hx₀ := completionPoleOrder_zero_of_norm_le_one w hx
  have hΔLog : Real.log ‖W.Δ‖ = -(d : ℝ)*L := by
    have hlog := log_norm_eq_negative_completionOrder w (x := W.Δ) W.isUnit_Δ.ne_zero
    rw [hd,Int.cast_natCast] at hlog
    exact hlog
  have hdPos : 0 < (d : ℝ) := by
    have hLog := Real.log_neg hΔ₀ hΔ₁
    rw [hΔLog] at hLog
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn hL.le)) (by linarith only [hLog])
  have hMu : μ = (k : ℝ)*((d : ℝ)-k)/d := by
    apply finiteTateCorrection_eq_of_height_value w W h
    rw [hHeight, ← hz, hkLog, hΔLog,hx₀,Nat.cast_zero,hd,Int.cast_natCast]
    change _ = (0 - (k : ℝ)*((d : ℝ)-k)/d) * L / 2 + (d : ℝ)*L/12
    field_simp [hdPos.ne',hL.ne']
    ring
  refine ⟨?_,k*((d : ℤ)-k),d,by exact_mod_cast hdPos,le_max_right _ _,?_⟩
  · rw [hMu, div_le_iff₀ hdPos]
    nlinarith only [sq_nonneg (2*(k : ℝ)-(d : ℝ))]
  · rw [hMu]
    push_cast
    rfl

end FiniteReduction

set_option backward.isDefEq.respectTransparency false in
/-- The minimal-model case of the boundedness and denominator assertions of
Müller–Stoll, Lemma 4.3. The denominator bound is `max 1 d` to account for
good reduction, where the correction vanishes. -/
theorem finiteTateCorrection_bounds_and_rational_of_isMinimal (w : FinPlace A)
    (W : WeierstrassCurve w.place.Completion) [hEll : W.IsElliptic]
    [hMin : W.IsMinimal (integers w.place.Completion)] (P : W.toAffine.Point) :
    let d := tateDiscriminantDepth w W
    let μ := finiteTateCorrection w W P
    μ ≤ (d : ℝ)/4 ∧ ∃ a : ℤ, ∃ b : ℕ, 0 < b ∧ b ≤ max 1 d ∧ μ = (a : ℝ)/b := by
  let : Fact w.resPrime.val.Prime := ⟨w.resPrime.property⟩
  let v : PPlace A w.resPrime.val := ⟨w,rfl⟩
  let O := integers w.place.Completion
  let V : WeierstrassCurve v.place.Completion := W
  let : V.IsElliptic := hEll
  let : V.IsMinimal (integers v.place.Completion) := hMin
  cases P with
  | zero =>
    dsimp only
    have hzero : finiteTateCorrection w W (Affine.Point.zero : W.toAffine.Point) = 0 :=
      finiteTateCorrection_zero w W
    rw [hzero]
    exact ⟨by positivity,0,1,by decide,le_max_left _ _,by norm_num⟩
  | some x y h =>
    by_cases hs : Affine.Point.some x y h ∈ placeNativeSmoothReductionSubgroup v V
    · have hμ : finiteTateCorrection w W (Affine.Point.some x y h) = 0 := by
        apply finiteTateCorrection_eq_of_height_value w W h
        have hEq := finitePlace_localNeronHeight_eq_of_smooth v V h hs
        have hEq' : localNeronHeight (NormedField.toAbsoluteValue w.place.Completion) W
            ⟨Affine.Point.some x y h,by simp⟩ =
            (1/2 : ℝ)*Real.log (max 1 ‖x‖) - Real.log ‖W.Δ‖ / 12 := hEq
        rw [hEq', log_max_one_norm_eq_poleOrder,
          log_norm_eq_negative_completionOrder w W.isUnit_Δ.ne_zero]
        ring
      exact ⟨hμ ▸ by positivity,0,1,by decide,le_max_left _ _,by simpa using hμ⟩
    · rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction
        (R := integers v.place.Completion) (W := V) with hG | hM | hA
      · exact (hs (some_mem_placeNativeSmoothReductionSubgroup_of_goodReduction v V hG h)).elim
      · let := hM
        exact finiteTateCorrection_singularMultiplicative v V h hs
      · let := hA
        exact finiteTateCorrection_singularAdditive v V h hs

end TruthMines.Core.NumberTheory.EllipticArithmetic

end
