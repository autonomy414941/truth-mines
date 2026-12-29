module

public import TruthMines.Results.LebesgueUniversalCovering.SegmentBounds

/-!
# Rational Half-Angle Rotation Interpolation and Bracket Placement Soundness

This module proves the exact algebraic chord-interpolation bound for rational half-angle rotations
`(c(τ), s(τ)) = ((1 - τ^2)/(1 + τ^2), 2τ/(1 + τ^2))`:
for every `τ = (1 - λ) a + λ b` with `λ ∈ [0, 1]`,
`((1 - λ) c(a) + λ c(b) - c(τ))^2 + ((1 - λ) s(a) + λ s(b) - s(τ))^2 ≤ ((b - a)^2 / 2)^2`,
together with the inscribed regular-hexagon circumradius bound `‖p‖ ≤ 1 / √3` (`|p_0|, |p_1| ≤ 1`)
and the resulting convex/concave support-function interpolation bounds used by rotation-bracket
certificates.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.LebesgueUniversalCovering

open Set
open scoped RealInnerProductSpace

/-! ## Circumradius Bound for Sets Inscribed in the Regular Hexagon of Width `1` -/

lemma norm_le_inv_sqrt_three_of_inHexagon {K : Set Plane}
    (hcomp : IsCompact K)
    (hhex : ∀ m : Fin 6, supportFun K (hexNorm m) ≤ 1 / 2)
    {p : Plane} (hp : p ∈ K) :
    ‖p‖ ≤ 1 / Real.sqrt 3 ∧ (|p 0| ≤ 1 ∧ |p 1| ≤ 1) := by
  have hle : ∀ m : Fin 6, ⟪p, hexNorm m⟫ ≤ 1 / 2 :=
    fun m => le_trans (le_supportFun hcomp hp (hexNorm m)) (hhex m)
  have h0 := hle 0; have h1 := hle 1; have h2 := hle 2
  have h3 := hle 3; have h4 := hle 4; have h5 := hle 5
  rw [inner_eq_coords] at h0 h1 h2 h3 h4 h5
  change p 0 * 1 + p 1 * 0 ≤ 1 / 2 at h0
  change p 0 * (1 / 2) + p 1 * (Real.sqrt 3 / 2) ≤ 1 / 2 at h1
  change p 0 * (-1 / 2) + p 1 * (Real.sqrt 3 / 2) ≤ 1 / 2 at h2
  change p 0 * (-1) + p 1 * 0 ≤ 1 / 2 at h3
  change p 0 * (-1 / 2) + p 1 * (-Real.sqrt 3 / 2) ≤ 1 / 2 at h4
  change p 0 * (1 / 2) + p 1 * (-Real.sqrt 3 / 2) ≤ 1 / 2 at h5
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := sq_sqrt_three
  have hx_abs : |p 0| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsum_abs : |p 0| + Real.sqrt 3 * |p 1| ≤ 1 := by
    rcases le_or_gt 0 (p 0) with hx | hx <;> rcases le_or_gt 0 (p 1) with hy | hy
    · rw [abs_of_nonneg hx, abs_of_nonneg hy]; linarith
    · rw [abs_of_nonneg hx, abs_of_neg hy]; linarith
    · rw [abs_of_neg hx, abs_of_nonneg hy]; linarith
    · rw [abs_of_neg hx, abs_of_neg hy]; linarith
  have h3norm : 3 * ‖p‖ ^ 2 ≤ 1 := by
    rw [norm_sq_eq_coords]
    have hx2 : p 0 ^ 2 = |p 0| ^ 2 := (sq_abs (p 0)).symm
    have hy2 : 3 * p 1 ^ 2 = (Real.sqrt 3 * |p 1|) ^ 2 := by
      rw [mul_pow, hs3_sq, sq_abs]
    have h1_le : Real.sqrt 3 * |p 1| ≤ 1 - |p 0| := by linarith
    have h0_nn : 0 ≤ Real.sqrt 3 * |p 1| := mul_nonneg hs3_pos.le (abs_nonneg _)
    have hsq_y : (Real.sqrt 3 * |p 1|) ^ 2 ≤ (1 - |p 0|) ^ 2 :=
      sq_le_sq₀ h0_nn (by linarith [abs_nonneg (p 0)]) |>.mpr h1_le
    have hquad : 3 * |p 0| ^ 2 + (1 - |p 0|) ^ 2 ≤ 1 := by
      have hprod : 0 ≤ 2 * |p 0| * (1 - 2 * |p 0|) :=
        mul_nonneg (by positivity) (by linarith)
      linarith [show 3 * |p 0| ^ 2 + (1 - |p 0|) ^ 2 = 1 - 2 * |p 0| * (1 - 2 * |p 0|) by ring]
    linarith
  have hnorm_le : ‖p‖ ≤ 1 / Real.sqrt 3 := by
    have hrhs_nn : 0 ≤ 1 / Real.sqrt 3 := by positivity
    rw [← sq_le_sq₀ (norm_nonneg p) hrhs_nn, div_pow, one_pow, hs3_sq]
    linarith
  have hy_abs : |p 1| ≤ 1 := by
    have : Real.sqrt 3 * |p 1| ≤ 1 := by linarith [abs_nonneg (p 0)]
    have hs3_ge1 : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith [abs_nonneg (p 1)]
  exact ⟨hnorm_le, ⟨by linarith, hy_abs⟩⟩

/-! ## Exact Algebraic Chord-Interpolation Bound for Rational Half-Angle Rotations -/

/-- Rational half-angle parameterization of the unit circle `(1 - τ^2)/(1 + τ^2), 2τ/(1 + τ^2)`. -/
noncomputable def turnCos (τ : ℝ) : ℝ := (1 - τ ^ 2) / (1 + τ ^ 2)
noncomputable def turnSin (τ : ℝ) : ℝ := (2 * τ) / (1 + τ ^ 2)

lemma turnCos_sq_add_turnSin_sq (τ : ℝ) : turnCos τ ^ 2 + turnSin τ ^ 2 = 1 :=
  slantCos_sq_add_slantSin_sq τ

/-- Exact algebraic chord-interpolation error bound on the rational unit circle:
for `τ = (1 - λ) a + λ b` with `λ ∈ [0, 1]`, the Euclidean distance between the chord point
`((1 - λ) c(a) + λ c(b), (1 - λ) s(a) + λ s(b))` and `(c(τ), s(τ))` is at most `(b - a)^2 / 2`. -/
theorem turn_chord_interp_sq_le {a b lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    let τ := (1 - lam) * a + lam * b
    ((1 - lam) * turnCos a + lam * turnCos b - turnCos τ) ^ 2 +
    ((1 - lam) * turnSin a + lam * turnSin b - turnSin τ) ^ 2 ≤
      ((b - a) ^ 2 / 2) ^ 2 := by
  intro τ
  have ha : 0 < 1 + a ^ 2 := by positivity
  have hb : 0 < 1 + b ^ 2 := by positivity
  have hτ : 0 < 1 + τ ^ 2 := by positivity
  have hD : 0 < (1 + a ^ 2) * (1 + b ^ 2) * (1 + τ ^ 2) := by positivity
  have hD_ge1 : 1 ≤ (1 + a ^ 2) * (1 + b ^ 2) * (1 + τ ^ 2) := by
    have h1 : 1 ≤ 1 + a ^ 2 := by linarith [sq_nonneg a]
    have h2 : 1 ≤ 1 + b ^ 2 := by linarith [sq_nonneg b]
    have h3 : 1 ≤ 1 + τ ^ 2 := by linarith [sq_nonneg τ]
    have h12 : 1 ≤ (1 + a ^ 2) * (1 + b ^ 2) := by nlinarith
    nlinarith
  have hid : ((1 - lam) * turnCos a + lam * turnCos b - turnCos τ) ^ 2 +
      ((1 - lam) * turnSin a + lam * turnSin b - turnSin τ) ^ 2 =
      (2 * lam * (1 - lam) * (b - a) ^ 2) ^ 2 /
        ((1 + a ^ 2) * (1 + b ^ 2) * (1 + τ ^ 2)) := by
    unfold turnCos turnSin
    have hna : 1 + a ^ 2 ≠ 0 := ne_of_gt ha
    have hnb : 1 + b ^ 2 ≠ 0 := ne_of_gt hb
    have hnτ : 1 + τ ^ 2 ≠ 0 := ne_of_gt hτ
    field_simp [hna, hnb, hnτ]
    dsimp [τ]
    ring
  rw [hid]
  have h2lam : 2 * lam * (1 - lam) ≤ 1 / 2 := by
    have : 0 ≤ 2 * (lam - 1 / 2) ^ 2 := by positivity
    linarith
  have hnum_nn : 0 ≤ 2 * lam * (1 - lam) * (b - a) ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  have hnum_le : 2 * lam * (1 - lam) * (b - a) ^ 2 ≤ (b - a) ^ 2 / 2 := by
    have := mul_le_mul_of_nonneg_right h2lam (sq_nonneg (b - a))
    linarith
  have hsq_le : (2 * lam * (1 - lam) * (b - a) ^ 2) ^ 2 ≤ ((b - a) ^ 2 / 2) ^ 2 :=
    sq_le_sq₀ hnum_nn (by positivity) |>.mpr hnum_le
  calc (2 * lam * (1 - lam) * (b - a) ^ 2) ^ 2 / ((1 + a ^ 2) * (1 + b ^ 2) * (1 + τ ^ 2))
    _ ≤ (2 * lam * (1 - lam) * (b - a) ^ 2) ^ 2 / 1 :=
      div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_one hD_ge1
    _ = (2 * lam * (1 - lam) * (b - a) ^ 2) ^ 2 := div_one _
    _ ≤ ((b - a) ^ 2 / 2) ^ 2 := hsq_le

/-- Adjoint rotated direction `adjointDir (turnCos τ) (turnSin τ) false v`. -/
noncomputable def rotTurnDir (τ : ℝ) (v : Plane) : Plane :=
  adjointDir (turnCos τ) (turnSin τ) false v

lemma norm_rotTurnDir_interp_le {a b lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {v : Plane} (hv : ‖v‖ = 1) :
    let τ := (1 - lam) * a + lam * b
    ‖((1 - lam) • rotTurnDir a v + lam • rotTurnDir b v) - rotTurnDir τ v‖ ≤
      (b - a) ^ 2 / 2 := by
  intro τ
  have hv2 : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have := norm_sq_eq_coords v; rw [hv] at this; linarith
  have hrhs_nn : 0 ≤ (b - a) ^ 2 / 2 := by positivity
  rw [← sq_le_sq₀ (norm_nonneg _) hrhs_nn, norm_sq_eq_coords]
  set dc := (1 - lam) * turnCos a + lam * turnCos b - turnCos τ
  set ds := (1 - lam) * turnSin a + lam * turnSin b - turnSin τ
  have hcoord0 : (((1 - lam) • rotTurnDir a v + lam • rotTurnDir b v) - rotTurnDir τ v) 0 =
      dc * v 0 + ds * v 1 := by
    change (1 - lam) * (rotTurnDir a v 0) + lam * (rotTurnDir b v 0) - (rotTurnDir τ v 0) = dc * v 0 + ds * v 1
    dsimp [dc, ds, rotTurnDir, adjointDir]; ring
  have hcoord1 : (((1 - lam) • rotTurnDir a v + lam • rotTurnDir b v) - rotTurnDir τ v) 1 =
      -ds * v 0 + dc * v 1 := by
    change (1 - lam) * (rotTurnDir a v 1) + lam * (rotTurnDir b v 1) - (rotTurnDir τ v 1) = -ds * v 0 + dc * v 1
    dsimp [dc, ds, rotTurnDir, adjointDir]; ring
  rw [hcoord0, hcoord1]
  have hid : (dc * v 0 + ds * v 1) ^ 2 + (-ds * v 0 + dc * v 1) ^ 2 =
      (dc ^ 2 + ds ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by ring
  rw [hid, hv2, mul_one]
  exact turn_chord_interp_sq_le hlam0 hlam1

/-- Convex and concave chord-interpolation bounds on `supportFun K (rotTurnDir τ v)` for any
constant-width-`1` body `K` contained in the closed ball of radius `R` around the origin. -/
theorem supportFun_rotTurnDir_interp {K : Set Plane} (hK : IsConstantWidthOne K)
    {R : ℝ} (hR0 : 0 ≤ R) (hK_ball : ∀ p ∈ K, ‖p‖ ≤ R)
    {a b lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {v : Plane} (hv : ‖v‖ = 1) :
    let τ := (1 - lam) * a + lam * b
    (1 - lam) * supportFun K (rotTurnDir a v) + lam * supportFun K (rotTurnDir b v) -
        R * ((b - a) ^ 2 / 2) ≤ supportFun K (rotTurnDir τ v) ∧
    supportFun K (rotTurnDir τ v) ≤
      (1 - lam) * supportFun K (rotTurnDir a v) + lam * supportFun K (rotTurnDir b v) +
        R * ((b - a) ^ 2 / 2) := by
  intro τ
  have hlip : ∀ u₁ u₂ : Plane, supportFun K u₁ - supportFun K u₂ ≤ R * ‖u₁ - u₂‖ := by
    intro u₁ u₂
    rw [sub_le_iff_le_add, supportFun_le_iff hK.nonempty hK.isCompact]
    intro p hp
    have hin : ⟪p, u₁⟫ = ⟪p, u₂⟫ + ⟪p, u₁ - u₂⟫ := by rw [← inner_add_right, add_sub_cancel]
    have hcs : ⟪p, u₁ - u₂⟫ ≤ ‖p‖ * ‖u₁ - u₂‖ := real_inner_le_norm p (u₁ - u₂)
    have hR := mul_le_mul_of_nonneg_right (hK_ball p hp) (norm_nonneg (u₁ - u₂))
    have hsup := le_supportFun hK.isCompact hp u₂
    linarith
  have herr := norm_rotTurnDir_interp_le (a := a) (b := b) hlam0 hlam1 hv
  -- Upper bound by convexity of `supportFun K`:
  have hupper : supportFun K (rotTurnDir τ v) ≤
      (1 - lam) * supportFun K (rotTurnDir a v) + lam * supportFun K (rotTurnDir b v) +
        R * ((b - a) ^ 2 / 2) := by
    let u_ch := (1 - lam) • rotTurnDir a v + lam • rotTurnDir b v
    have hconv : supportFun K u_ch ≤
        (1 - lam) * supportFun K (rotTurnDir a v) + lam * supportFun K (rotTurnDir b v) := by
      calc supportFun K u_ch
        _ ≤ supportFun K ((1 - lam) • rotTurnDir a v) + supportFun K (lam • rotTurnDir b v) :=
          supportFun_add_le hK.nonempty hK.isCompact _ _
        _ = (1 - lam) * supportFun K (rotTurnDir a v) + lam * supportFun K (rotTurnDir b v) := by
          rw [supportFun_smul hK.nonempty hK.isCompact (by linarith),
              supportFun_smul hK.nonempty hK.isCompact hlam0]
    have hdiff := hlip (rotTurnDir τ v) u_ch
    rw [norm_sub_rev] at hdiff
    have hRerr := mul_le_mul_of_nonneg_left herr hR0
    linarith
  -- Lower bound by applying the upper bound to `-v` via constant width `1`:
  have hnv : ‖-v‖ = 1 := by rw [norm_neg, hv]
  have herr_neg := norm_rotTurnDir_interp_le (a := a) (b := b) hlam0 hlam1 hnv
  have hrot_neg : ∀ t : ℝ, rotTurnDir t (-v) = -rotTurnDir t v := by
    intro t; apply mkPt_ext <;> dsimp [rotTurnDir, adjointDir] <;> simp <;> ring
  have hw_t : ∀ t : ℝ, supportFun K (rotTurnDir t (-v)) = 1 - supportFun K (rotTurnDir t v) := by
    intro t
    rw [hrot_neg t]
    have hnorm_t : ‖rotTurnDir t v‖ = 1 := by
      dsimp [rotTurnDir]; rw [norm_adjointDir _ _ (turnCos_sq_add_turnSin_sq t) false v, hv]
    linarith [hK.width_one (rotTurnDir t v) hnorm_t]
  have hupper_neg : supportFun K (rotTurnDir τ (-v)) ≤
      (1 - lam) * supportFun K (rotTurnDir a (-v)) + lam * supportFun K (rotTurnDir b (-v)) +
        R * ((b - a) ^ 2 / 2) := by
    let u_ch := (1 - lam) • rotTurnDir a (-v) + lam • rotTurnDir b (-v)
    have hconv : supportFun K u_ch ≤
        (1 - lam) * supportFun K (rotTurnDir a (-v)) + lam * supportFun K (rotTurnDir b (-v)) := by
      calc supportFun K u_ch
        _ ≤ supportFun K ((1 - lam) • rotTurnDir a (-v)) + supportFun K (lam • rotTurnDir b (-v)) :=
          supportFun_add_le hK.nonempty hK.isCompact _ _
        _ = (1 - lam) * supportFun K (rotTurnDir a (-v)) + lam * supportFun K (rotTurnDir b (-v)) := by
          rw [supportFun_smul hK.nonempty hK.isCompact (by linarith),
              supportFun_smul hK.nonempty hK.isCompact hlam0]
    have hdiff := hlip (rotTurnDir τ (-v)) u_ch
    rw [norm_sub_rev] at hdiff
    have hRerr := mul_le_mul_of_nonneg_left herr_neg hR0
    linarith
  rw [hw_t τ, hw_t a, hw_t b] at hupper_neg
  exact ⟨by linarith, hupper⟩

end TruthMines.LebesgueUniversalCovering
