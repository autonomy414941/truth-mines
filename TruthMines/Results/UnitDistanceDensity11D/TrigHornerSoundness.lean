module

public import TruthMines.Core.Verification.TrigHornerSoundness
public import TruthMines.Results.UnitDistanceDensity11D.SphericalProfiles
public import TruthMines.Results.UnitDistanceDensity11D.IntervalChecker

/-!
# Soundness of Fixed-Point `(sin, cos)`, `(omega5, omega7)`, and `(omega9, omega11)` Evaluators for `ℝ¹¹`

Re-exports the shared `SInt`, `minNat`, Taylor remainder, and range-reduced trigonometric Horner
soundness engine from `TruthMines.Core.Verification.TrigHornerSoundness`, specializes `evalSinCosNat_sound` to
the 11D dyadic grid `T_GRID = 1024`, and proves degree-10 and degree-16 polynomial enclosures and
uniform `2^31`-scale error bounds for `evalOm5Om7Nat` (`≤ 7` / `≤ 25`) and `evalOm9Om11Nat`
(`≤ 16` / `≤ 20`) across both small and large arguments.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity11D

export TruthMines.Core.Verification.KernelFixedPoint (
  nat_add_def nat_sub_def nat_mul_def nat_div_def nat_mod_def bool_beq_def nat_beq_def
  minNat_le_left minNat_le_right
  cast_sInt_toInt
  sZero_toReal sOfNat_toReal sSigned_toReal sNeg_toReal abs_sInt_toReal
  sAdd_toReal sMul_toReal sMulNat_toReal
  sEq_sound sGeNat_sound
  nat_div_sub_le_one div_le_cdivNat abs_sTdivNat_sub_div_le
  taylorRem hasDerivAt_taylorRem taylorRem_zero abs_taylorRem_le_nonneg abs_taylorRem_le
  sinSeq sinSeq_mod_four sinSeq_mod_four_succ hasDerivAt_sinSeq abs_sinSeq_le_one
  sin_add_nat_mul_pi_div_two
  cosPoly10 sinPoly11 cosPoly16
  abs_cos_sub_cosPoly10_all abs_sin_sub_sinPoly11_le abs_cos_sub_cosPoly16_all
  pi_half_hi_bounds
  horner_step_bound horner_stage_bounds
  evalFromU_quad_sound
)

namespace SInt
export TruthMines.Core.Verification.KernelFixedPoint.SInt (toReal toInt)
end SInt

noncomputable section

/-- **Certified Soundness of `evalSinCosNat` at `T_GRID = 1024`**:
Whenever `(evalSinCosNat rHi t0Num).ok = true`, `t0Num ≤ T_TAIL_MAX_NUM` (`2048 * 1024`), and
`rHi ≤ 2^48 * r ≤ rHi + 1`, the returned fixed-point `(sin, cos)` pair approximates
`(2^31 * sin(r * t0Num / 1024), 2^31 * cos(r * t0Num / 1024))` within `5`. -/
theorem evalSinCosNat_sound {rHi t0Num : Nat} {r : ℝ}
    (hr_lo : (rHi : ℝ) ≤ (B_HI : ℝ) * r)
    (hr_hi : (B_HI : ℝ) * r ≤ (rHi : ℝ) + 1)
    (ht0 : t0Num ≤ T_TAIL_MAX_NUM)
    (hok : (evalSinCosNat rHi t0Num).ok = true) :
    let sc := evalSinCosNat rHi t0Num
    let θ : ℝ := r * ((t0Num : ℝ) / 1024)
    sc.sinMag ≤ B_LO ∧
    sc.cosMag ≤ B_LO ∧
    |(sSigned (!sc.sinNeg) sc.sinMag).toReal - (B_LO : ℝ) * Real.sin θ| ≤ 5 ∧
    |(sSigned (!sc.cosNeg) sc.cosMag).toReal - (B_LO : ℝ) * Real.cos θ| ≤ 5 := by
  have hgrid : 1 ≤ T_GRID := by unfold T_GRID; decide
  have ht0' : t0Num ≤ 26213 * T_GRID := by
    unfold T_TAIL_MAX_NUM at ht0
    unfold T_GRID
    omega
  have h := TruthMines.Core.Verification.KernelFixedPoint.evalSinCosNat_sound hgrid hr_lo hr_hi ht0' hok
  have hT : (T_GRID : ℝ) = 1024 := by unfold T_GRID; norm_num
  dsimp only at h ⊢
  rw [hT] at h
  exact h

/-! ### Degree-10 Polynomial Enclosures and `evalOm5Om7Nat_sound` -/

def omega5Poly10 (y : ℝ) : ℝ :=
  1 - y ^ 2 / 10 + y ^ 4 / 280 - y ^ 6 / 15120 + y ^ 8 / 1330560 - y ^ 10 / 172972800

def omega7Poly10 (y : ℝ) : ℝ :=
  1 - y ^ 2 / 14 + y ^ 4 / 504 - y ^ 6 / 33264 + y ^ 8 / 3459456 - y ^ 10 / 518918400

private theorem hasDerivAt_poly_odd7 (c1 c3 c5 c7 c9 c11 c13 u : ℝ) :
    HasDerivAt
      (fun x : ℝ => c1 * x + c3 * x ^ 3 + c5 * x ^ 5 + c7 * x ^ 7 +
        c9 * x ^ 9 + c11 * x ^ 11 + c13 * x ^ 13)
      (c1 + 3 * c3 * u ^ 2 + 5 * c5 * u ^ 4 + 7 * c7 * u ^ 6 +
        9 * c9 * u ^ 8 + 11 * c11 * u ^ 10 + 13 * c13 * u ^ 12) u := by
  have h1 := (hasDerivAt_id' u).const_mul c1
  have h3 := (hasDerivAt_pow 3 u).const_mul c3
  have h5 := (hasDerivAt_pow 5 u).const_mul c5
  have h7 := (hasDerivAt_pow 7 u).const_mul c7
  have h9 := (hasDerivAt_pow 9 u).const_mul c9
  have h11 := (hasDerivAt_pow 11 u).const_mul c11
  have h13 := (hasDerivAt_pow 13 u).const_mul c13
  convert (((((h1.add h3).add h5).add h7).add h9).add h11).add h13 using 1
  push_cast; ring

private theorem hasDerivAt_poly_odd8 (c1 c3 c5 c7 c9 c11 c13 c15 u : ℝ) :
    HasDerivAt
      (fun x : ℝ => c1 * x + c3 * x ^ 3 + c5 * x ^ 5 + c7 * x ^ 7 +
        c9 * x ^ 9 + c11 * x ^ 11 + c13 * x ^ 13 + c15 * x ^ 15)
      (c1 + 3 * c3 * u ^ 2 + 5 * c5 * u ^ 4 + 7 * c7 * u ^ 6 +
        9 * c9 * u ^ 8 + 11 * c11 * u ^ 10 + 13 * c13 * u ^ 12 + 15 * c15 * u ^ 14) u := by
  have h7 := hasDerivAt_poly_odd7 c1 c3 c5 c7 c9 c11 c13 u
  have h15 := (hasDerivAt_pow 15 u).const_mul c15
  convert h7.add h15 using 1
  push_cast; ring

theorem abs_omega5_sub_omega5Poly10_le (y : ℝ) :
    |omega5 y - omega5Poly10 y| ≤ y ^ 12 / 31135104000 := by
  have hpoly_int :
      (3 / 4 : ℝ) * (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) * cosPoly10 (y * u)) = omega5Poly10 y := by
    let F : ℝ → ℝ := fun u =>
      1 * u +
      (-(1 + y ^ 2 / 2) / 3) * u ^ 3 +
      ((y ^ 2 / 2 + y ^ 4 / 24) / 5) * u ^ 5 +
      (-(y ^ 4 / 24 + y ^ 6 / 720) / 7) * u ^ 7 +
      ((y ^ 6 / 720 + y ^ 8 / 40320) / 9) * u ^ 9 +
      (-(y ^ 8 / 40320 + y ^ 10 / 3628800) / 11) * u ^ 11 +
      ((y ^ 10 / 3628800) / 13) * u ^ 13
    have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F ((1 - u ^ 2) * cosPoly10 (y * u)) u := by
      intro u _
      convert hasDerivAt_poly_odd7 1 (-(1 + y ^ 2 / 2) / 3) ((y ^ 2 / 2 + y ^ 4 / 24) / 5)
        (-(y ^ 4 / 24 + y ^ 6 / 720) / 7) ((y ^ 6 / 720 + y ^ 8 / 40320) / 9)
        (-(y ^ 8 / 40320 + y ^ 10 / 3628800) / 11) ((y ^ 10 / 3628800) / 13) u using 1
      unfold cosPoly10; ring
    have hc : Continuous (fun u : ℝ => (1 - u ^ 2) * cosPoly10 (y * u)) := by
      unfold cosPoly10; continuity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    dsimp only [F]; unfold omega5Poly10; ring
  have hrem_int :
      (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) * ((y * u) ^ 12 / 479001600)) =
        (4 / 3 : ℝ) * (y ^ 12 / 31135104000) := by
    let G : ℝ → ℝ := fun u =>
      (y ^ 12 / 479001600) * (u ^ 13 / 13 - u ^ 15 / 15)
    have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt G ((1 - u ^ 2) * ((y * u) ^ 12 / 479001600)) u := by
      intro u _
      have h13 := (hasDerivAt_pow 13 u).div_const (13 : ℝ)
      have h15 := (hasDerivAt_pow 15 u).div_const (15 : ℝ)
      convert (h13.sub h15).const_mul (y ^ 12 / 479001600) using 1
      push_cast; ring
    have hc : Continuous (fun u : ℝ => (1 - u ^ 2) * ((y * u) ^ 12 / 479001600)) := by continuity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    dsimp only [G]; ring
  rw [omega5_eq_integral y, ← hpoly_int, ← mul_sub]
  have hc1 : Continuous (fun u : ℝ => (1 - u ^ 2) * Real.cos (y * u)) := by continuity
  have hc2 : Continuous (fun u : ℝ => (1 - u ^ 2) * cosPoly10 (y * u)) := by
    unfold cosPoly10; continuity
  have hc3 : Continuous (fun u : ℝ => (1 - u ^ 2) * ((y * u) ^ 12 / 479001600)) := by continuity
  rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le
    (E := ℝ) (μ := MeasureTheory.volume)
    (f := fun u : ℝ => (1 - u ^ 2) * Real.cos (y * u) - (1 - u ^ 2) * cosPoly10 (y * u))
    (g := fun u : ℝ => (1 - u ^ 2) * ((y * u) ^ 12 / 479001600))
    (a := -1) (b := 1) (by norm_num) ?_ (hc3.intervalIntegrable _ _)
  · rw [Real.norm_eq_abs, hrem_int] at hnorm
    linarith only [hnorm]
  · refine Filter.Eventually.of_forall fun u hu => ?_
    have hu1 : -1 ≤ u ∧ u ≤ 1 := ⟨hu.1.le, hu.2⟩
    have hw_nn : 0 ≤ 1 - u ^ 2 := by nlinarith
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hw_nn]
    exact mul_le_mul_of_nonneg_left (abs_cos_sub_cosPoly10_all (y * u)) hw_nn

theorem abs_omega7_sub_omega7Poly10_le (y : ℝ) :
    |omega7 y - omega7Poly10 y| ≤ y ^ 12 / 105859353600 := by
  have hpoly_int :
      (15 / 16 : ℝ) * (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 2 * cosPoly10 (y * u)) = omega7Poly10 y := by
    let a0 : ℝ := 1
    let a2 : ℝ := -y ^ 2 / 2
    let a4 : ℝ := y ^ 4 / 24
    let a6 : ℝ := -y ^ 6 / 720
    let a8 : ℝ := y ^ 8 / 40320
    let a10 : ℝ := -y ^ 10 / 3628800
    let F : ℝ → ℝ := fun u =>
      a0 * u +
      ((a2 - 2 * a0) / 3) * u ^ 3 +
      ((a4 - 2 * a2 + a0) / 5) * u ^ 5 +
      ((a6 - 2 * a4 + a2) / 7) * u ^ 7 +
      ((a8 - 2 * a6 + a4) / 9) * u ^ 9 +
      ((a10 - 2 * a8 + a6) / 11) * u ^ 11 +
      ((-2 * a10 + a8) / 13) * u ^ 13 +
      (a10 / 15) * u ^ 15
    have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F ((1 - u ^ 2) ^ 2 * cosPoly10 (y * u)) u := by
      intro u _
      convert hasDerivAt_poly_odd8 a0 ((a2 - 2 * a0) / 3) ((a4 - 2 * a2 + a0) / 5)
        ((a6 - 2 * a4 + a2) / 7) ((a8 - 2 * a6 + a4) / 9) ((a10 - 2 * a8 + a6) / 11)
        ((-2 * a10 + a8) / 13) (a10 / 15) u using 1
      dsimp only [a0, a2, a4, a6, a8, a10]; unfold cosPoly10; ring
    have hc : Continuous (fun u : ℝ => (1 - u ^ 2) ^ 2 * cosPoly10 (y * u)) := by
      unfold cosPoly10; continuity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    dsimp only [F, a0, a2, a4, a6, a8, a10]; unfold omega7Poly10; ring
  have hrem_int :
      (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 2 * ((y * u) ^ 12 / 479001600)) =
        (16 / 15 : ℝ) * (y ^ 12 / 105859353600) := by
    let G : ℝ → ℝ := fun u =>
      (y ^ 12 / 479001600) * (u ^ 13 / 13 - 2 * u ^ 15 / 15 + u ^ 17 / 17)
    have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt G ((1 - u ^ 2) ^ 2 * ((y * u) ^ 12 / 479001600)) u := by
      intro u _
      have h13 := (hasDerivAt_pow 13 u).div_const (13 : ℝ)
      have h15 := ((hasDerivAt_pow 15 u).const_mul 2).div_const (15 : ℝ)
      have h17 := (hasDerivAt_pow 17 u).div_const (17 : ℝ)
      convert ((h13.sub h15).add h17).const_mul (y ^ 12 / 479001600) using 1
      push_cast; ring
    have hc : Continuous (fun u : ℝ => (1 - u ^ 2) ^ 2 * ((y * u) ^ 12 / 479001600)) := by continuity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    dsimp only [G]; ring
  rw [omega7_eq_integral y, ← hpoly_int, ← mul_sub]
  have hc1 : Continuous (fun u : ℝ => (1 - u ^ 2) ^ 2 * Real.cos (y * u)) := by continuity
  have hc2 : Continuous (fun u : ℝ => (1 - u ^ 2) ^ 2 * cosPoly10 (y * u)) := by
    unfold cosPoly10; continuity
  have hc3 : Continuous (fun u : ℝ => (1 - u ^ 2) ^ 2 * ((y * u) ^ 12 / 479001600)) := by continuity
  rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 15 / 16)]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le
    (E := ℝ) (μ := MeasureTheory.volume)
    (f := fun u : ℝ => (1 - u ^ 2) ^ 2 * Real.cos (y * u) - (1 - u ^ 2) ^ 2 * cosPoly10 (y * u))
    (g := fun u : ℝ => (1 - u ^ 2) ^ 2 * ((y * u) ^ 12 / 479001600))
    (a := -1) (b := 1) (by norm_num) ?_ (hc3.intervalIntegrable _ _)
  · rw [Real.norm_eq_abs, hrem_int] at hnorm
    linarith only [hnorm]
  · refine Filter.Eventually.of_forall fun u _ => ?_
    have hw_nn : 0 ≤ (1 - u ^ 2) ^ 2 := sq_nonneg _
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hw_nn]
    exact mul_le_mul_of_nonneg_left (abs_cos_sub_cosPoly10_all (y * u)) hw_nn

private theorem real_om5_horner_chain (y : ℝ) :
    ∃ (P4 P3 P2 P1 P0 : ℝ),
      (B_LO : ℝ) - ((B_LO : ℝ) * y ^ 2) / 130 = P4 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * P4) / ((88 : ℝ) * (B_LO : ℝ)) = P3 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * P3) / ((54 : ℝ) * (B_LO : ℝ)) = P2 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * P2) / ((28 : ℝ) * (B_LO : ℝ)) = P1 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * P1) / ((10 : ℝ) * (B_LO : ℝ)) = P0 ∧
      P0 = (B_LO : ℝ) * omega5Poly10 y := by
  refine ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, ?_⟩
  unfold B_LO omega5Poly10; push_cast; ring

private theorem real_om7_horner_chain (y : ℝ) :
    ∃ (Q4 Q3 Q2 Q1 Q0 : ℝ),
      (B_LO : ℝ) - ((B_LO : ℝ) * y ^ 2) / 150 = Q4 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * Q4) / ((104 : ℝ) * (B_LO : ℝ)) = Q3 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * Q3) / ((66 : ℝ) * (B_LO : ℝ)) = Q2 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * Q2) / ((36 : ℝ) * (B_LO : ℝ)) = Q1 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * Q1) / ((14 : ℝ) * (B_LO : ℝ)) = Q0 ∧
      Q0 = (B_LO : ℝ) * omega7Poly10 y := by
  refine ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, ?_⟩
  unfold B_LO omega7Poly10; push_cast; ring

theorem evalOm5Om7SmallFromU_sound {u : Nat} {y : ℝ}
    (hy0 : 0 ≤ y) (hy2 : y ≤ 2)
    (hu_le : u ≤ 4 * B_LO)
    (hUu : |(B_LO : ℝ) * y ^ 2 - (u : ℝ)| ≤ 1) :
    let (om5, om7) := evalOm5Om7SmallFromU u
    |om5.toReal - (B_LO : ℝ) * omega5 y| ≤ 290 ∧
    |om7.toReal - (B_LO : ℝ) * omega7 y| ≤ 90 := by
  dsimp only [evalOm5Om7SmallFromU]
  simp only [sOfNat_toReal, nat_sub_def, nat_div_def, nat_mul_def]
  have hBLO_val : (B_LO : ℝ) = 2147483648 := by unfold B_LO; norm_num
  have hBLO_pos : (0 : ℝ) < (B_LO : ℝ) := by rw [hBLO_val]; norm_num
  generalize hU_def : (B_LO : ℝ) * y ^ 2 = U at hUu
  have hy_sq : y ^ 2 ≤ 4 := by nlinarith
  have hU0 : 0 ≤ U := by rw [← hU_def]; positivity
  have hU_le : U ≤ 4 * (B_LO : ℝ) := by rw [← hU_def]; nlinarith
  -- omega5 Horner chain
  generalize hp4 : B_LO - u / 130 = p4
  generalize hp3 : B_LO - (u * p4) / 188978561024 = p3
  generalize hp2 : B_LO - (u * p3) / 115964116992 = p2
  generalize hp1 : B_LO - (u * p2) / 60129542144 = p1
  generalize hp0 : B_LO - (u * p1) / 21474836480 = p0
  rcases real_om5_horner_chain y with ⟨P4, P3, P2, P1, P0, hP4, hP3, hP2, hP1, hP0, hP0_poly⟩
  rw [hU_def] at hP4 hP3 hP2 hP1 hP0
  have hP4_b : 0 ≤ P4 ∧ P4 ≤ (B_LO : ℝ) := by
    rw [← hP4]; exact ⟨by linarith only [hU0, hU_le, hBLO_pos], by linarith only [hU0, hU_le]⟩
  have hP3_b := horner_stage_bounds hP3 (by norm_num : (0 : ℝ) < 4) (by norm_num) hBLO_pos hU0 hU_le hP4_b.1 hP4_b.2
  have hP2_b := horner_stage_bounds hP2 (by norm_num : (0 : ℝ) < 4) (by norm_num) hBLO_pos hU0 hU_le hP3_b.1 hP3_b.2
  have hP1_b := horner_stage_bounds hP1 (by norm_num : (0 : ℝ) < 4) (by norm_num) hBLO_pos hU0 hU_le hP2_b.1 hP2_b.2
  have hp4_le : p4 ≤ B_LO := by rw [← hp4]; exact Nat.sub_le _ _
  have hp4_err : |(p4 : ℝ) - P4| ≤ 2 := by
    have hsub : u / 130 ≤ B_LO := by unfold B_LO at hu_le ⊢; omega
    rw [← hp4, ← hP4, Nat.cast_sub hsub]
    have ⟨hd0, hd1⟩ := nat_div_sub_le_one u 130 (by norm_num)
    have hUu' := abs_le.mp hUu
    rw [abs_le]; constructor <;> linarith only [hUu'.1, hUu'.2, hd0, hd1]
  have hp3_step := horner_step_bound (m := 4) (d := 88) hp3 hP3 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hp4_le hUu hP4_b hp4_err
  have hp2_step := horner_step_bound (m := 4) (d := 54) hp2 hP2 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hp3_step.1 hUu hP3_b (hp3_step.2.trans (by norm_num))
  have hp1_step := horner_step_bound (m := 4) (d := 28) hp1 hP1 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hp2_step.1 hUu hP2_b (hp2_step.2.trans (by norm_num))
  have hp0_step := horner_step_bound (m := 4) (d := 10) hp0 hP0 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hp1_step.1 hUu hP1_b (hp1_step.2.trans (by norm_num))
  -- omega7 Horner chain
  generalize hq4 : B_LO - u / 150 = q4
  generalize hq3 : B_LO - (u * q4) / 223338299392 = q3
  generalize hq2 : B_LO - (u * q3) / 141733920768 = q2
  generalize hq1 : B_LO - (u * q2) / 77309411328 = q1
  generalize hq0 : B_LO - (u * q1) / 30064771072 = q0
  rcases real_om7_horner_chain y with ⟨Q4, Q3, Q2, Q1, Q0, hQ4, hQ3, hQ2, hQ1, hQ0, hQ0_poly⟩
  rw [hU_def] at hQ4 hQ3 hQ2 hQ1 hQ0
  have hQ4_b : 0 ≤ Q4 ∧ Q4 ≤ (B_LO : ℝ) := by
    rw [← hQ4]; exact ⟨by linarith only [hU0, hU_le, hBLO_pos], by linarith only [hU0, hU_le]⟩
  have hQ3_b := horner_stage_bounds hQ3 (by norm_num : (0 : ℝ) < 4) (by norm_num) hBLO_pos hU0 hU_le hQ4_b.1 hQ4_b.2
  have hQ2_b := horner_stage_bounds hQ2 (by norm_num : (0 : ℝ) < 4) (by norm_num) hBLO_pos hU0 hU_le hQ3_b.1 hQ3_b.2
  have hQ1_b := horner_stage_bounds hQ1 (by norm_num : (0 : ℝ) < 4) (by norm_num) hBLO_pos hU0 hU_le hQ2_b.1 hQ2_b.2
  have hq4_le : q4 ≤ B_LO := by rw [← hq4]; exact Nat.sub_le _ _
  have hq4_err : |(q4 : ℝ) - Q4| ≤ 2 := by
    have hsub : u / 150 ≤ B_LO := by unfold B_LO at hu_le ⊢; omega
    rw [← hq4, ← hQ4, Nat.cast_sub hsub]
    have ⟨hd0, hd1⟩ := nat_div_sub_le_one u 150 (by norm_num)
    have hUu' := abs_le.mp hUu
    rw [abs_le]; constructor <;> linarith only [hUu'.1, hUu'.2, hd0, hd1]
  have hq3_step := horner_step_bound (m := 4) (d := 104) hq3 hQ3 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hq4_le hUu hQ4_b hq4_err
  have hq2_step := horner_step_bound (m := 4) (d := 66) hq2 hQ2 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hq3_step.1 hUu hQ3_b (hq3_step.2.trans (by norm_num))
  have hq1_step := horner_step_bound (m := 4) (d := 36) hq1 hQ1 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hq2_step.1 hUu hQ2_b (hq2_step.2.trans (by norm_num))
  have hq0_step := horner_step_bound (m := 4) (d := 14) hq0 hQ0 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hq1_step.1 hUu hQ1_b (hq1_step.2.trans (by norm_num))
  have hy12 : y ^ 12 ≤ (2 : ℝ) ^ 12 := pow_le_pow_left₀ hy0 hy2 12
  have hom5_tay : (B_LO : ℝ) * |omega5 y - omega5Poly10 y| ≤ 283 := by
    have ht := abs_omega5_sub_omega5Poly10_le y
    have hmul : (B_LO : ℝ) * |omega5 y - omega5Poly10 y| ≤
        (B_LO : ℝ) * ((2 : ℝ) ^ 12 / 31135104000) :=
      mul_le_mul_of_nonneg_left (ht.trans (div_le_div_of_nonneg_right hy12 (by norm_num))) hBLO_pos.le
    rw [hBLO_val] at hmul ⊢; exact hmul.trans (by norm_num)
  have hom7_tay : (B_LO : ℝ) * |omega7 y - omega7Poly10 y| ≤ 84 := by
    have ht := abs_omega7_sub_omega7Poly10_le y
    have hmul : (B_LO : ℝ) * |omega7 y - omega7Poly10 y| ≤
        (B_LO : ℝ) * ((2 : ℝ) ^ 12 / 105859353600) :=
      mul_le_mul_of_nonneg_left (ht.trans (div_le_div_of_nonneg_right hy12 (by norm_num))) hBLO_pos.le
    rw [hBLO_val] at hmul ⊢; exact hmul.trans (by norm_num)
  refine ⟨?_, ?_⟩
  · have hrew : (p0 : ℝ) - (B_LO : ℝ) * omega5 y =
        ((p0 : ℝ) - P0) - (B_LO : ℝ) * (omega5 y - omega5Poly10 y) := by rw [hP0_poly]; ring
    calc |(p0 : ℝ) - (B_LO : ℝ) * omega5 y|
      _ = |((p0 : ℝ) - P0) - (B_LO : ℝ) * (omega5 y - omega5Poly10 y)| := by rw [hrew]
      _ ≤ |(p0 : ℝ) - P0| + (B_LO : ℝ) * |omega5 y - omega5Poly10 y| := by
          refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_pos hBLO_pos]
      _ ≤ (1 + (1 + 2 * (4 : Nat)) / 10) + 283 := add_le_add hp0_step.2 hom5_tay
      _ ≤ 290 := by norm_num
  · have hrew : (q0 : ℝ) - (B_LO : ℝ) * omega7 y =
        ((q0 : ℝ) - Q0) - (B_LO : ℝ) * (omega7 y - omega7Poly10 y) := by rw [hQ0_poly]; ring
    calc |(q0 : ℝ) - (B_LO : ℝ) * omega7 y|
      _ = |((q0 : ℝ) - Q0) - (B_LO : ℝ) * (omega7 y - omega7Poly10 y)| := by rw [hrew]
      _ ≤ |(q0 : ℝ) - Q0| + (B_LO : ℝ) * |omega7 y - omega7Poly10 y| := by
          refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_pos hBLO_pos]
      _ ≤ (1 + (1 + 2 * (4 : Nat)) / 14) + 84 := add_le_add hq0_step.2 hom7_tay
      _ ≤ 90 := by norm_num

/-- **Master Soundness of `evalOm5Om7Nat`**:
For any positive rational radius `r = rNum / rDen` with certified `2^48`-scale floor `rHi` and any
positive grid numerator `1 ≤ t0Num ≤ T_TAIL_MAX_NUM`, if `(evalOm5Om7Nat rNum rDen rHi t0Num).1 = true`,
then the returned pair approximates `(2^31 * omega5(r * t0Num / 1024), 2^31 * omega7(r * t0Num / 1024))`
within `(7, 25)`. -/
theorem evalOm5Om7Nat_sound {rNum rDen rHi t0Num : Nat}
    (hrNum : 1 ≤ rNum) (hrDen : 1 ≤ rDen)
    (hr_lo : rHi * rDen ≤ B_HI * rNum)
    (hr_hi : B_HI * rNum ≤ (rHi + 1) * rDen)
    (ht0_lo : 1 ≤ t0Num) (ht0_hi : t0Num ≤ T_TAIL_MAX_NUM) :
    let res := evalOm5Om7Nat rNum rDen rHi t0Num
    let y : ℝ := ((rNum : ℝ) / (rDen : ℝ)) * ((t0Num : ℝ) / 1024)
    res.1 = true →
    |(res.2.1).toReal - (B_LO : ℝ) * omega5 y| ≤ 290 ∧
    |(res.2.2).toReal - (B_LO : ℝ) * omega7 y| ≤ 90 := by
  dsimp only [evalOm5Om7Nat]
  simp only [nat_mul_def, nat_div_def, nat_sub_def]
  let n : Nat := rNum * t0Num
  let dy : Nat := T_GRID * rDen
  have hn_pos : 1 ≤ n := Nat.mul_pos hrNum ht0_lo
  have hdy_pos : 1 ≤ dy := Nat.mul_pos (by unfold T_GRID; norm_num) hrDen
  have hdyR_pos : (0 : ℝ) < (dy : ℝ) := by exact_mod_cast hdy_pos
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hy_eq : ((rNum : ℝ) / (rDen : ℝ)) * ((t0Num : ℝ) / 1024) = (n : ℝ) / (dy : ℝ) := by
    dsimp only [n, dy]; unfold T_GRID; push_cast; ring
  by_cases hge : 2 * dy ≤ n
  · -- Large argument branch: `y ≥ 2`
    have hble : Nat.ble (2 * (T_GRID * rDen)) (rNum * t0Num) = true := Nat.ble_eq.mpr hge
    simp only [hble, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    generalize hsc : evalSinCosNat rHi t0Num = sc
    by_cases hsc_ok : sc.ok = true
    · simp only [hsc_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      intro _
      have hrDenR_pos : (0 : ℝ) < (rDen : ℝ) := by exact_mod_cast hrDen
      have hr_loR : (rHi : ℝ) ≤ (B_HI : ℝ) * ((rNum : ℝ) / (rDen : ℝ)) := by
        rw [mul_div_assoc', le_div_iff₀ hrDenR_pos]; exact_mod_cast hr_lo
      have hr_hiR : (B_HI : ℝ) * ((rNum : ℝ) / (rDen : ℝ)) ≤ (rHi : ℝ) + 1 := by
        rw [mul_div_assoc', div_le_iff₀ hrDenR_pos]; exact_mod_cast hr_hi
      have htrig := evalSinCosNat_sound hr_loR hr_hiR ht0_hi (by rwa [hsc])
      dsimp only at htrig
      rw [hsc] at htrig
      rcases htrig with ⟨_, _, hsin_err, hcos_err⟩
      let y : ℝ := ((rNum : ℝ) / (rDen : ℝ)) * ((t0Num : ℝ) / 1024)
      let sR : ℝ := (sSigned (!sc.sinNeg) sc.sinMag).toReal
      let cR : ℝ := (sSigned (!sc.cosNeg) sc.cosMag).toReal
      have hy_ge2 : 2 ≤ y := by
        dsimp only [y]; rw [hy_eq, le_div_iff₀ hdyR_pos]; exact_mod_cast hge
      have hy_pos : 0 < y := by linarith
      have hBLO_pos : (0 : ℝ) < (B_LO : ℝ) := by unfold B_LO; positivity
      -- Bound for omega5:
      let inner5 : SInt := sAdd (sMulNat (sSigned (!sc.sinNeg) sc.sinMag) dy)
                                (sNeg (sMulNat (sSigned (!sc.cosNeg) sc.cosMag) n))
      have hn3_pos : 1 ≤ n * n * n := Nat.mul_pos (Nat.mul_pos hn_pos hn_pos) hn_pos
      have htdiv5 := abs_sTdivNat_sub_div_le (sMulNat inner5 (3 * (dy * dy))) hn3_pos
      have hexact5 :
          (sMulNat inner5 (3 * (dy * dy))).toReal / ((n * n * n : Nat) : ℝ) -
            (B_LO : ℝ) * omega5 y =
          (3 * (dy : ℝ) ^ 3 * (sR - (B_LO : ℝ) * Real.sin y) -
           3 * (dy : ℝ) ^ 2 * (n : ℝ) * (cR - (B_LO : ℝ) * Real.cos y)) / ((n : ℝ) ^ 3) := by
        dsimp only [inner5, sR, cR]
        rw [omega5_of_ne_zero hy_pos.ne']
        simp only [sMulNat_toReal, sAdd_toReal, sNeg_toReal, Nat.cast_mul, Nat.cast_ofNat]
        generalize Real.sin y = sinY
        generalize Real.cos y = cosY
        have hy_nd : y = (n : ℝ) / (dy : ℝ) := hy_eq
        rw [hy_nd]
        field_simp [hnR_pos.ne', hdyR_pos.ne']
        ring
      have hprop5 :
          |(3 * (dy : ℝ) ^ 3 * (sR - (B_LO : ℝ) * Real.sin y) -
            3 * (dy : ℝ) ^ 2 * (n : ℝ) * (cR - (B_LO : ℝ) * Real.cos y)) / ((n : ℝ) ^ 3)| ≤ 6 := by
        rw [abs_div, abs_of_pos (pow_pos hnR_pos 3), div_le_iff₀ (pow_pos hnR_pos 3)]
        have h1 : |3 * (dy : ℝ) ^ 3 * (sR - (B_LO : ℝ) * Real.sin y) -
            3 * (dy : ℝ) ^ 2 * (n : ℝ) * (cR - (B_LO : ℝ) * Real.cos y)| ≤
            15 * (dy : ℝ) ^ 3 + 15 * (dy : ℝ) ^ 2 * (n : ℝ) := by
          calc |3 * (dy : ℝ) ^ 3 * (sR - (B_LO : ℝ) * Real.sin y) -
                3 * (dy : ℝ) ^ 2 * (n : ℝ) * (cR - (B_LO : ℝ) * Real.cos y)|
            _ ≤ |3 * (dy : ℝ) ^ 3 * (sR - (B_LO : ℝ) * Real.sin y)| +
                |3 * (dy : ℝ) ^ 2 * (n : ℝ) * (cR - (B_LO : ℝ) * Real.cos y)| := abs_sub _ _
            _ = 3 * (dy : ℝ) ^ 3 * |sR - (B_LO : ℝ) * Real.sin y| +
                3 * (dy : ℝ) ^ 2 * (n : ℝ) * |cR - (B_LO : ℝ) * Real.cos y| := by
                rw [abs_mul, abs_of_pos (by positivity : 0 < 3 * (dy : ℝ) ^ 3),
                    abs_mul, abs_of_pos (by positivity : 0 < 3 * (dy : ℝ) ^ 2 * (n : ℝ))]
            _ ≤ 3 * (dy : ℝ) ^ 3 * 5 + 3 * (dy : ℝ) ^ 2 * (n : ℝ) * 5 :=
                add_le_add
                  (mul_le_mul_of_nonneg_left hsin_err (by positivity))
                  (mul_le_mul_of_nonneg_left hcos_err (by positivity))
            _ = 15 * (dy : ℝ) ^ 3 + 15 * (dy : ℝ) ^ 2 * (n : ℝ) := by ring
        have hgeR : 2 * (dy : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
        have h2 : 15 * (dy : ℝ) ^ 3 + 15 * (dy : ℝ) ^ 2 * (n : ℝ) ≤ 6 * (n : ℝ) ^ 3 := by
          have : 0 ≤ ((n : ℝ) - 2 * (dy : ℝ)) *
              (6 * (n : ℝ) ^ 2 + 12 * (n : ℝ) * (dy : ℝ) + 9 * (dy : ℝ) ^ 2) +
              3 * (dy : ℝ) ^ 2 * ((n : ℝ) - 2 * (dy : ℝ)) + 3 * (dy : ℝ) ^ 3 := by positivity
          nlinarith [sq_nonneg ((n : ℝ) - 2 * (dy : ℝ))]
        exact h1.trans h2
      -- Bound for omega7:
      have h3dy2_le : 3 * (dy * dy) ≤ n * n := by
        have h4 : 4 * (dy * dy) ≤ n * n := by
          calc 4 * (dy * dy) = (2 * dy) * (2 * dy) := by ring
            _ ≤ n * n := Nat.mul_le_mul hge hge
        omega
      let inner7 : SInt :=
        sAdd (sNeg (sMulNat (sSigned (!sc.sinNeg) sc.sinMag) (n * n - 3 * (dy * dy))))
             (sNeg (sMulNat (sSigned (!sc.cosNeg) sc.cosMag) (3 * (n * dy))))
      have hn5_pos : 1 ≤ n * n * n * (n * n) :=
        Nat.mul_pos hn3_pos (Nat.mul_pos hn_pos hn_pos)
      have htdiv7 := abs_sTdivNat_sub_div_le (sMulNat inner7 (15 * (dy * dy * dy))) hn5_pos
      have hexact7 :
          (sMulNat inner7 (15 * (dy * dy * dy))).toReal / ((n * n * n * (n * n) : Nat) : ℝ) -
            (B_LO : ℝ) * omega7 y =
          (15 * (dy : ℝ) ^ 3 * (-(((n : ℝ) ^ 2 - 3 * (dy : ℝ) ^ 2) * (sR - (B_LO : ℝ) * Real.sin y)) -
           3 * (n : ℝ) * (dy : ℝ) * (cR - (B_LO : ℝ) * Real.cos y))) / ((n : ℝ) ^ 5) := by
        dsimp only [inner7, sR, cR]
        rw [omega7_of_ne_zero hy_pos.ne']
        simp only [sMulNat_toReal, sAdd_toReal, sNeg_toReal, Nat.cast_sub h3dy2_le,
          Nat.cast_mul, Nat.cast_ofNat]
        generalize Real.sin y = sinY
        generalize Real.cos y = cosY
        have hy_nd : y = (n : ℝ) / (dy : ℝ) := hy_eq
        rw [hy_nd]
        field_simp [hnR_pos.ne', hdyR_pos.ne']
        ring
      have hprop7 :
          |(15 * (dy : ℝ) ^ 3 * (-(((n : ℝ) ^ 2 - 3 * (dy : ℝ) ^ 2) * (sR - (B_LO : ℝ) * Real.sin y)) -
            3 * (n : ℝ) * (dy : ℝ) * (cR - (B_LO : ℝ) * Real.cos y))) / ((n : ℝ) ^ 5)| ≤ 24 := by
        rw [abs_div, abs_of_pos (pow_pos hnR_pos 5), div_le_iff₀ (pow_pos hnR_pos 5)]
        have hgeR : 2 * (dy : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
        have hsub_nn : 0 ≤ (n : ℝ) ^ 2 - 3 * (dy : ℝ) ^ 2 := by nlinarith
        have h1 :
            |15 * (dy : ℝ) ^ 3 * (-(((n : ℝ) ^ 2 - 3 * (dy : ℝ) ^ 2) * (sR - (B_LO : ℝ) * Real.sin y)) -
              3 * (n : ℝ) * (dy : ℝ) * (cR - (B_LO : ℝ) * Real.cos y))| ≤
            75 * (dy : ℝ) ^ 3 * ((n : ℝ) ^ 2 - 3 * (dy : ℝ) ^ 2 + 3 * (n : ℝ) * (dy : ℝ)) := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 15 * (dy : ℝ) ^ 3)]
          have hinner :
              |-(((n : ℝ) ^ 2 - 3 * (dy : ℝ) ^ 2) * (sR - (B_LO : ℝ) * Real.sin y)) -
                3 * (n : ℝ) * (dy : ℝ) * (cR - (B_LO : ℝ) * Real.cos y)| ≤
              ((n : ℝ) ^ 2 - 3 * (dy : ℝ) ^ 2) * 5 + 3 * (n : ℝ) * (dy : ℝ) * 5 := by
            calc |-(((n : ℝ) ^ 2 - 3 * (dy : ℝ) ^ 2) * (sR - (B_LO : ℝ) * Real.sin y)) -
                  3 * (n : ℝ) * (dy : ℝ) * (cR - (B_LO : ℝ) * Real.cos y)|
              _ ≤ |-(((n : ℝ) ^ 2 - 3 * (dy : ℝ) ^ 2) * (sR - (B_LO : ℝ) * Real.sin y))| +
                  |3 * (n : ℝ) * (dy : ℝ) * (cR - (B_LO : ℝ) * Real.cos y)| := abs_sub _ _
              _ = ((n : ℝ) ^ 2 - 3 * (dy : ℝ) ^ 2) * |sR - (B_LO : ℝ) * Real.sin y| +
                  3 * (n : ℝ) * (dy : ℝ) * |cR - (B_LO : ℝ) * Real.cos y| := by
                  rw [abs_neg, abs_mul, abs_of_nonneg hsub_nn, abs_mul,
                    abs_of_pos (by positivity : 0 < 3 * (n : ℝ) * (dy : ℝ))]
              _ ≤ ((n : ℝ) ^ 2 - 3 * (dy : ℝ) ^ 2) * 5 + 3 * (n : ℝ) * (dy : ℝ) * 5 :=
                  add_le_add (mul_le_mul_of_nonneg_left hsin_err hsub_nn)
                    (mul_le_mul_of_nonneg_left hcos_err (by positivity))
          calc 15 * (dy : ℝ) ^ 3 *
                |-(((n : ℝ) ^ 2 - 3 * (dy : ℝ) ^ 2) * (sR - (B_LO : ℝ) * Real.sin y)) -
                  3 * (n : ℝ) * (dy : ℝ) * (cR - (B_LO : ℝ) * Real.cos y)|
            _ ≤ 15 * (dy : ℝ) ^ 3 *
                  (((n : ℝ) ^ 2 - 3 * (dy : ℝ) ^ 2) * 5 + 3 * (n : ℝ) * (dy : ℝ) * 5) :=
                mul_le_mul_of_nonneg_left hinner (by positivity)
            _ = 75 * (dy : ℝ) ^ 3 * ((n : ℝ) ^ 2 - 3 * (dy : ℝ) ^ 2 + 3 * (n : ℝ) * (dy : ℝ)) := by
                ring
        have h2 :
            75 * (dy : ℝ) ^ 3 * ((n : ℝ) ^ 2 - 3 * (dy : ℝ) ^ 2 + 3 * (n : ℝ) * (dy : ℝ)) ≤
              24 * (n : ℝ) ^ 5 := by
          -- Write `n = 2 * dy + k` with `k ≥ 0`: EVERY coefficient of `dy^a * k^b` in RHS - LHS is positive!
          let k : ℝ := (n : ℝ) - 2 * (dy : ℝ)
          have hk : 0 ≤ k := by dsimp [k]; linarith
          have hn_k : (n : ℝ) = 2 * (dy : ℝ) + k := by dsimp [k]; ring
          have hdiff_nn :
              0 ≤ 24 * (2 * (dy : ℝ) + k) ^ 5 -
                75 * (dy : ℝ) ^ 3 * ((2 * (dy : ℝ) + k) ^ 2 - 3 * (dy : ℝ) ^ 2 +
                  3 * (2 * (dy : ℝ) + k) * (dy : ℝ)) := by
            have hid :
                24 * (2 * (dy : ℝ) + k) ^ 5 -
                  75 * (dy : ℝ) ^ 3 * ((2 * (dy : ℝ) + k) ^ 2 - 3 * (dy : ℝ) ^ 2 +
                    3 * (2 * (dy : ℝ) + k) * (dy : ℝ)) =
                243 * (dy : ℝ) ^ 5 + 1395 * (dy : ℝ) ^ 4 * k + 1845 * (dy : ℝ) ^ 3 * k ^ 2 +
                  960 * (dy : ℝ) ^ 2 * k ^ 3 + 240 * (dy : ℝ) * k ^ 4 + 24 * k ^ 5 := by ring
            rw [hid]; positivity
          rw [hn_k]; linarith only [hdiff_nn]
        exact h1.trans h2
      refine ⟨?_, ?_⟩
      · calc |(sTdivNat (sMulNat inner5 (3 * (dy * dy))) (n * n * n)).toReal - (B_LO : ℝ) * omega5 y|
          _ ≤ |(sTdivNat (sMulNat inner5 (3 * (dy * dy))) (n * n * n)).toReal -
                (sMulNat inner5 (3 * (dy * dy))).toReal / ((n * n * n : Nat) : ℝ)| +
              |(sMulNat inner5 (3 * (dy * dy))).toReal / ((n * n * n : Nat) : ℝ) -
                (B_LO : ℝ) * omega5 y| := by
              simpa using abs_add_le
                ((sTdivNat (sMulNat inner5 (3 * (dy * dy))) (n * n * n)).toReal -
                  (sMulNat inner5 (3 * (dy * dy))).toReal / ((n * n * n : Nat) : ℝ))
                ((sMulNat inner5 (3 * (dy * dy))).toReal / ((n * n * n : Nat) : ℝ) -
                  (B_LO : ℝ) * omega5 y)
          _ ≤ 1 + 6 := by rw [hexact5]; exact add_le_add htdiv5 hprop5
          _ ≤ 290 := by norm_num
      · calc |(sTdivNat (sMulNat inner7 (15 * (dy * dy * dy))) (n * n * n * (n * n))).toReal -
                (B_LO : ℝ) * omega7 y|
          _ ≤ |(sTdivNat (sMulNat inner7 (15 * (dy * dy * dy))) (n * n * n * (n * n))).toReal -
                (sMulNat inner7 (15 * (dy * dy * dy))).toReal / ((n * n * n * (n * n) : Nat) : ℝ)| +
              |(sMulNat inner7 (15 * (dy * dy * dy))).toReal / ((n * n * n * (n * n) : Nat) : ℝ) -
                (B_LO : ℝ) * omega7 y| := by
              simpa using abs_add_le
                ((sTdivNat (sMulNat inner7 (15 * (dy * dy * dy))) (n * n * n * (n * n))).toReal -
                  (sMulNat inner7 (15 * (dy * dy * dy))).toReal / ((n * n * n * (n * n) : Nat) : ℝ))
                ((sMulNat inner7 (15 * (dy * dy * dy))).toReal / ((n * n * n * (n * n) : Nat) : ℝ) -
                  (B_LO : ℝ) * omega7 y)
          _ ≤ 1 + 24 := by rw [hexact7]; exact add_le_add htdiv7 hprop7
          _ ≤ 90 := by norm_num
    · have hsc_f : sc.ok = false := Bool.eq_false_iff.mpr hsc_ok
      simp [hsc_f]
  · -- Small argument branch: `0 < y < 2`
    have hble : Nat.ble (2 * (T_GRID * rDen)) (rNum * t0Num) = false :=
      Bool.eq_false_iff.mpr (fun h => hge (Nat.ble_eq.mp h))
    have hlt : n < 2 * dy := Nat.lt_of_not_le hge
    simp only [hble, Bool.not_false, ↓reduceIte]
    intro _
    let y : ℝ := ((rNum : ℝ) / (rDen : ℝ)) * ((t0Num : ℝ) / 1024)
    have hy0 : 0 ≤ y := by dsimp [y]; positivity
    have hy2 : y ≤ 2 := by
      dsimp [y]; rw [hy_eq, div_le_iff₀ hdyR_pos]
      have : (n : ℝ) ≤ 2 * (dy : ℝ) := by exact_mod_cast hlt.le
      linarith
    let u : Nat := (B_LO * (n * n)) / (dy * dy)
    have hu_le : u ≤ 4 * B_LO := by
      dsimp only [u]
      have hsq : n * n ≤ 4 * (dy * dy) := by
        calc n * n ≤ (2 * dy) * (2 * dy) := Nat.mul_le_mul hlt.le hlt.le
          _ = 4 * (dy * dy) := by ring
      have hmul : B_LO * (n * n) ≤ (4 * B_LO) * (dy * dy) := by
        calc B_LO * (n * n) ≤ B_LO * (4 * (dy * dy)) := Nat.mul_le_mul_left B_LO hsq
          _ = (4 * B_LO) * (dy * dy) := by ring
      have hdy2_pos : 0 < dy * dy := Nat.mul_pos hdy_pos hdy_pos
      have hdiv := Nat.div_le_div_right hmul (c := dy * dy)
      rwa [Nat.mul_div_cancel (4 * B_LO) hdy2_pos] at hdiv
    have hUu : |(B_LO : ℝ) * y ^ 2 - (u : ℝ)| ≤ 1 := by
      have hdy2_pos : 1 ≤ dy * dy := Nat.mul_pos hdy_pos hdy_pos
      have ⟨hd0, hd1⟩ := nat_div_sub_le_one (B_LO * (n * n)) (dy * dy) hdy2_pos
      have heq_U : (B_LO : ℝ) * y ^ 2 = ((B_LO * (n * n) : Nat) : ℝ) / ((dy * dy : Nat) : ℝ) := by
        dsimp [y]; rw [hy_eq]; push_cast; ring
      rw [heq_U]; dsimp only [u]
      rw [abs_le]; constructor <;> linarith only [hd0, hd1]
    exact evalOm5Om7SmallFromU_sound hy0 hy2 hu_le hUu


/-! ### Degree-16 Polynomial Enclosures and `evalOm9Om11Nat_sound` -/

def omega9Poly16 (y : ℝ) : ℝ :=
  1 - y ^ 2 / 18 + y ^ 4 / 792 - y ^ 6 / 61776 + y ^ 8 / 7413120 -
    y ^ 10 / 1260230400 + y ^ 12 / 287332531200 - y ^ 14 / 84475764172800 +
    y ^ 16 / 31087081215590400

def omega11Poly16 (y : ℝ) : ℝ :=
  1 - y ^ 2 / 22 + y ^ 4 / 1144 - y ^ 6 / 102960 + y ^ 8 / 14002560 -
    y ^ 10 / 2660486400 + y ^ 12 / 670442572800 - y ^ 14 / 215882508441600 +
    y ^ 16 / 86353003376640000

private theorem hasDerivAt_poly_odd13_terms
    (c1 c3 c5 c7 c9 c11 c13 c15 c17 c19 c21 c23 c25 u : ℝ) :
    HasDerivAt
      (fun x : ℝ => c1 * x + c3 * x ^ 3 + c5 * x ^ 5 + c7 * x ^ 7 +
        c9 * x ^ 9 + c11 * x ^ 11 + c13 * x ^ 13 + c15 * x ^ 15 +
        c17 * x ^ 17 + c19 * x ^ 19 + c21 * x ^ 21 + c23 * x ^ 23 + c25 * x ^ 25)
      (c1 + 3 * c3 * u ^ 2 + 5 * c5 * u ^ 4 + 7 * c7 * u ^ 6 +
        9 * c9 * u ^ 8 + 11 * c11 * u ^ 10 + 13 * c13 * u ^ 12 + 15 * c15 * u ^ 14 +
        17 * c17 * u ^ 16 + 19 * c19 * u ^ 18 + 21 * c21 * u ^ 20 +
        23 * c23 * u ^ 22 + 25 * c25 * u ^ 24) u := by
  have h8 := hasDerivAt_poly_odd8 c1 c3 c5 c7 c9 c11 c13 c15 u
  have h17 := (hasDerivAt_pow 17 u).const_mul c17
  have h19 := (hasDerivAt_pow 19 u).const_mul c19
  have h21 := (hasDerivAt_pow 21 u).const_mul c21
  have h23 := (hasDerivAt_pow 23 u).const_mul c23
  have h25 := (hasDerivAt_pow 25 u).const_mul c25
  convert ((((h8.add h17).add h19).add h21).add h23).add h25 using 1
  push_cast; ring

theorem abs_omega9_sub_omega9Poly16_le (y : ℝ) :
    |omega9 y - omega9Poly16 y| ≤ y ^ 18 / 13989186547015680000 := by
  have hpoly_int :
      (35 / 32 : ℝ) * (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 3 * cosPoly16 (y * u)) =
        omega9Poly16 y := by
    let a0 : ℝ := 1
    let a2 : ℝ := -y ^ 2 / 2
    let a4 : ℝ := y ^ 4 / 24
    let a6 : ℝ := -y ^ 6 / 720
    let a8 : ℝ := y ^ 8 / 40320
    let a10 : ℝ := -y ^ 10 / 3628800
    let a12 : ℝ := y ^ 12 / 479001600
    let a14 : ℝ := -y ^ 14 / 87178291200
    let a16 : ℝ := y ^ 16 / 20922789888000
    let c1 : ℝ := a0
    let c3 : ℝ := (a2 - 3 * a0) / 3
    let c5 : ℝ := (a4 - 3 * a2 + 3 * a0) / 5
    let c7 : ℝ := (a6 - 3 * a4 + 3 * a2 - a0) / 7
    let c9 : ℝ := (a8 - 3 * a6 + 3 * a4 - a2) / 9
    let c11 : ℝ := (a10 - 3 * a8 + 3 * a6 - a4) / 11
    let c13 : ℝ := (a12 - 3 * a10 + 3 * a8 - a6) / 13
    let c15 : ℝ := (a14 - 3 * a12 + 3 * a10 - a8) / 15
    let c17 : ℝ := (a16 - 3 * a14 + 3 * a12 - a10) / 17
    let c19 : ℝ := (-3 * a16 + 3 * a14 - a12) / 19
    let c21 : ℝ := (3 * a16 - a14) / 21
    let c23 : ℝ := (-a16) / 23
    let F : ℝ → ℝ := fun u =>
      c1 * u + c3 * u ^ 3 + c5 * u ^ 5 + c7 * u ^ 7 + c9 * u ^ 9 + c11 * u ^ 11 +
      c13 * u ^ 13 + c15 * u ^ 15 + c17 * u ^ 17 + c19 * u ^ 19 + c21 * u ^ 21 +
      c23 * u ^ 23 + 0 * u ^ 25
    have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt F ((1 - u ^ 2) ^ 3 * cosPoly16 (y * u)) u := by
      intro u _
      convert hasDerivAt_poly_odd13_terms c1 c3 c5 c7 c9 c11 c13 c15 c17 c19 c21 c23 0 u using 1
      dsimp only [c1, c3, c5, c7, c9, c11, c13, c15, c17, c19, c21, c23,
        a0, a2, a4, a6, a8, a10, a12, a14, a16]
      unfold cosPoly16; ring
    have hc : Continuous (fun u : ℝ => (1 - u ^ 2) ^ 3 * cosPoly16 (y * u)) := by
      unfold cosPoly16; continuity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    dsimp only [F, c1, c3, c5, c7, c9, c11, c13, c15, c17, c19, c21, c23,
      a0, a2, a4, a6, a8, a10, a12, a14, a16]
    unfold omega9Poly16; ring
  have hrem_int :
      (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 3 * ((y * u) ^ 18 / 6402373705728000)) =
        (32 / 35 : ℝ) * (y ^ 18 / 13989186547015680000) := by
    let G : ℝ → ℝ := fun u =>
      (y ^ 18 / 6402373705728000) *
        (u ^ 19 / 19 - u ^ 21 / 7 + 3 * u ^ 23 / 23 - u ^ 25 / 25)
    have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt G ((1 - u ^ 2) ^ 3 * ((y * u) ^ 18 / 6402373705728000)) u := by
      intro u _
      have h19 := (hasDerivAt_pow 19 u).div_const (19 : ℝ)
      have h21 := (hasDerivAt_pow 21 u).div_const (7 : ℝ)
      have h23 := ((hasDerivAt_pow 23 u).const_mul 3).div_const (23 : ℝ)
      have h25 := (hasDerivAt_pow 25 u).div_const (25 : ℝ)
      convert (((h19.sub h21).add h23).sub h25).const_mul (y ^ 18 / 6402373705728000) using 1
      push_cast; ring
    have hc : Continuous (fun u : ℝ =>
        (1 - u ^ 2) ^ 3 * ((y * u) ^ 18 / 6402373705728000)) := by continuity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    dsimp only [G]; ring
  rw [omega9_eq_integral y, ← hpoly_int, ← mul_sub]
  have hc1 : Continuous (fun u : ℝ => (1 - u ^ 2) ^ 3 * Real.cos (y * u)) := by continuity
  have hc2 : Continuous (fun u : ℝ => (1 - u ^ 2) ^ 3 * cosPoly16 (y * u)) := by
    unfold cosPoly16; continuity
  have hc3 : Continuous (fun u : ℝ =>
      (1 - u ^ 2) ^ 3 * ((y * u) ^ 18 / 6402373705728000)) := by continuity
  rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 35 / 32)]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le
    (E := ℝ) (μ := MeasureTheory.volume)
    (f := fun u : ℝ => (1 - u ^ 2) ^ 3 * Real.cos (y * u) - (1 - u ^ 2) ^ 3 * cosPoly16 (y * u))
    (g := fun u : ℝ => (1 - u ^ 2) ^ 3 * ((y * u) ^ 18 / 6402373705728000))
    (a := -1) (b := 1) (by norm_num) ?_ (hc3.intervalIntegrable _ _)
  · rw [Real.norm_eq_abs, hrem_int] at hnorm
    linarith only [hnorm]
  · refine Filter.Eventually.of_forall fun u hu => ?_
    have hu1 : -1 ≤ u ∧ u ≤ 1 := ⟨hu.1.le, hu.2⟩
    have hw_nn : 0 ≤ (1 - u ^ 2) ^ 3 := pow_nonneg (by nlinarith) 3
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hw_nn]
    exact mul_le_mul_of_nonneg_left (abs_cos_sub_cosPoly16_all (y * u)) hw_nn

theorem abs_omega11_sub_omega11Poly16_le (y : ℝ) :
    |omega11 y - omega11Poly16 y| ≤ y ^ 18 / 41967559641047040000 := by
  have hpoly_int :
      (315 / 256 : ℝ) * (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 4 * cosPoly16 (y * u)) =
        omega11Poly16 y := by
    let a0 : ℝ := 1
    let a2 : ℝ := -y ^ 2 / 2
    let a4 : ℝ := y ^ 4 / 24
    let a6 : ℝ := -y ^ 6 / 720
    let a8 : ℝ := y ^ 8 / 40320
    let a10 : ℝ := -y ^ 10 / 3628800
    let a12 : ℝ := y ^ 12 / 479001600
    let a14 : ℝ := -y ^ 14 / 87178291200
    let a16 : ℝ := y ^ 16 / 20922789888000
    let c1 : ℝ := a0
    let c3 : ℝ := (a2 - 4 * a0) / 3
    let c5 : ℝ := (a4 - 4 * a2 + 6 * a0) / 5
    let c7 : ℝ := (a6 - 4 * a4 + 6 * a2 - 4 * a0) / 7
    let c9 : ℝ := (a8 - 4 * a6 + 6 * a4 - 4 * a2 + a0) / 9
    let c11 : ℝ := (a10 - 4 * a8 + 6 * a6 - 4 * a4 + a2) / 11
    let c13 : ℝ := (a12 - 4 * a10 + 6 * a8 - 4 * a6 + a4) / 13
    let c15 : ℝ := (a14 - 4 * a12 + 6 * a10 - 4 * a8 + a6) / 15
    let c17 : ℝ := (a16 - 4 * a14 + 6 * a12 - 4 * a10 + a8) / 17
    let c19 : ℝ := (-4 * a16 + 6 * a14 - 4 * a12 + a10) / 19
    let c21 : ℝ := (6 * a16 - 4 * a14 + a12) / 21
    let c23 : ℝ := (-4 * a16 + a14) / 23
    let c25 : ℝ := a16 / 25
    let F : ℝ → ℝ := fun u =>
      c1 * u + c3 * u ^ 3 + c5 * u ^ 5 + c7 * u ^ 7 + c9 * u ^ 9 + c11 * u ^ 11 +
      c13 * u ^ 13 + c15 * u ^ 15 + c17 * u ^ 17 + c19 * u ^ 19 + c21 * u ^ 21 +
      c23 * u ^ 23 + c25 * u ^ 25
    have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt F ((1 - u ^ 2) ^ 4 * cosPoly16 (y * u)) u := by
      intro u _
      convert hasDerivAt_poly_odd13_terms c1 c3 c5 c7 c9 c11 c13 c15 c17 c19 c21 c23 c25 u using 1
      dsimp only [c1, c3, c5, c7, c9, c11, c13, c15, c17, c19, c21, c23, c25,
        a0, a2, a4, a6, a8, a10, a12, a14, a16]
      unfold cosPoly16; ring
    have hc : Continuous (fun u : ℝ => (1 - u ^ 2) ^ 4 * cosPoly16 (y * u)) := by
      unfold cosPoly16; continuity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    dsimp only [F, c1, c3, c5, c7, c9, c11, c13, c15, c17, c19, c21, c23, c25,
      a0, a2, a4, a6, a8, a10, a12, a14, a16]
    unfold omega11Poly16; ring
  have hrem_int :
      (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 4 * ((y * u) ^ 18 / 6402373705728000)) =
        (256 / 315 : ℝ) * (y ^ 18 / 41967559641047040000) := by
    let G : ℝ → ℝ := fun u =>
      (y ^ 18 / 6402373705728000) *
        (u ^ 19 / 19 - 4 * u ^ 21 / 21 + 6 * u ^ 23 / 23 - 4 * u ^ 25 / 25 + u ^ 27 / 27)
    have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt G ((1 - u ^ 2) ^ 4 * ((y * u) ^ 18 / 6402373705728000)) u := by
      intro u _
      have h19 := (hasDerivAt_pow 19 u).div_const (19 : ℝ)
      have h21 := ((hasDerivAt_pow 21 u).const_mul 4).div_const (21 : ℝ)
      have h23 := ((hasDerivAt_pow 23 u).const_mul 6).div_const (23 : ℝ)
      have h25 := ((hasDerivAt_pow 25 u).const_mul 4).div_const (25 : ℝ)
      have h27 := (hasDerivAt_pow 27 u).div_const (27 : ℝ)
      convert ((((h19.sub h21).add h23).sub h25).add h27).const_mul
        (y ^ 18 / 6402373705728000) using 1
      push_cast; ring
    have hc : Continuous (fun u : ℝ =>
        (1 - u ^ 2) ^ 4 * ((y * u) ^ 18 / 6402373705728000)) := by continuity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    dsimp only [G]; ring
  rw [omega11_eq_integral y, ← hpoly_int, ← mul_sub]
  have hc1 : Continuous (fun u : ℝ => (1 - u ^ 2) ^ 4 * Real.cos (y * u)) := by continuity
  have hc2 : Continuous (fun u : ℝ => (1 - u ^ 2) ^ 4 * cosPoly16 (y * u)) := by
    unfold cosPoly16; continuity
  have hc3 : Continuous (fun u : ℝ =>
      (1 - u ^ 2) ^ 4 * ((y * u) ^ 18 / 6402373705728000)) := by continuity
  rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 315 / 256)]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le
    (E := ℝ) (μ := MeasureTheory.volume)
    (f := fun u : ℝ => (1 - u ^ 2) ^ 4 * Real.cos (y * u) - (1 - u ^ 2) ^ 4 * cosPoly16 (y * u))
    (g := fun u : ℝ => (1 - u ^ 2) ^ 4 * ((y * u) ^ 18 / 6402373705728000))
    (a := -1) (b := 1) (by norm_num) ?_ (hc3.intervalIntegrable _ _)
  · rw [Real.norm_eq_abs, hrem_int] at hnorm
    linarith only [hnorm]
  · refine Filter.Eventually.of_forall fun u _ => ?_
    have hw_nn : 0 ≤ (1 - u ^ 2) ^ 4 := by positivity
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hw_nn]
    exact mul_le_mul_of_nonneg_left (abs_cos_sub_cosPoly16_all (y * u)) hw_nn

private theorem real_om9_horner_chain (y : ℝ) :
    ∃ (V7 V6 V5 V4 V3 V2 V1 V0 : ℝ),
      (B_LO : ℝ) - ((B_LO : ℝ) * y ^ 2) / 368 = V7 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * V7) / ((294 : ℝ) * (B_LO : ℝ)) = V6 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * V6) / ((228 : ℝ) * (B_LO : ℝ)) = V5 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * V5) / ((170 : ℝ) * (B_LO : ℝ)) = V4 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * V4) / ((120 : ℝ) * (B_LO : ℝ)) = V3 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * V3) / ((78 : ℝ) * (B_LO : ℝ)) = V2 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * V2) / ((44 : ℝ) * (B_LO : ℝ)) = V1 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * V1) / ((18 : ℝ) * (B_LO : ℝ)) = V0 ∧
      V0 = (B_LO : ℝ) * omega9Poly16 y := by
  refine ⟨_, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  unfold B_LO omega9Poly16; push_cast; ring

private theorem real_om11_horner_chain (y : ℝ) :
    ∃ (W7 W6 W5 W4 W3 W2 W1 W0 : ℝ),
      (B_LO : ℝ) - ((B_LO : ℝ) * y ^ 2) / 400 = W7 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * W7) / ((322 : ℝ) * (B_LO : ℝ)) = W6 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * W6) / ((252 : ℝ) * (B_LO : ℝ)) = W5 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * W5) / ((190 : ℝ) * (B_LO : ℝ)) = W4 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * W4) / ((136 : ℝ) * (B_LO : ℝ)) = W3 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * W3) / ((90 : ℝ) * (B_LO : ℝ)) = W2 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * W2) / ((52 : ℝ) * (B_LO : ℝ)) = W1 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * W1) / ((22 : ℝ) * (B_LO : ℝ)) = W0 ∧
      W0 = (B_LO : ℝ) * omega11Poly16 y := by
  refine ⟨_, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  unfold B_LO omega11Poly16; push_cast; ring

theorem evalOm9Om11SmallFromU_sound {u : Nat} {y : ℝ}
    (hy0 : 0 ≤ y) (hy4 : y ≤ 4)
    (hu_le : u ≤ 16 * B_LO)
    (hUu : |(B_LO : ℝ) * y ^ 2 - (u : ℝ)| ≤ 1) :
    let (om9, om11) := evalOm9Om11SmallFromU u
    |om9.toReal - (B_LO : ℝ) * omega9 y| ≤ 20 ∧
    |om11.toReal - (B_LO : ℝ) * omega11 y| ≤ 45 := by
  dsimp only [evalOm9Om11SmallFromU]
  simp only [sOfNat_toReal, nat_sub_def, nat_div_def, nat_mul_def]
  have hBLO_val : (B_LO : ℝ) = 2147483648 := by unfold B_LO; norm_num
  have hBLO_pos : (0 : ℝ) < (B_LO : ℝ) := by rw [hBLO_val]; norm_num
  generalize hU_def : (B_LO : ℝ) * y ^ 2 = U at hUu
  have hy_sq : y ^ 2 ≤ 16 := by nlinarith
  have hU0 : 0 ≤ U := by rw [← hU_def]; positivity
  have hU_le : U ≤ 16 * (B_LO : ℝ) := by rw [← hU_def]; nlinarith
  -- omega9 Horner chain
  generalize hv7 : B_LO - u / 368 = v7
  generalize hv6 : B_LO - (u * v7) / 631360192512 = v6
  generalize hv5 : B_LO - (u * v6) / 489626271744 = v5
  generalize hv4 : B_LO - (u * v5) / 365072220160 = v4
  generalize hv3 : B_LO - (u * v4) / 257698037760 = v3
  generalize hv2 : B_LO - (u * v3) / 167503724544 = v2
  generalize hv1 : B_LO - (u * v2) / 94489280512 = v1
  generalize hv0 : B_LO - (u * v1) / 38654705664 = v0
  rcases real_om9_horner_chain y with
    ⟨V7, V6, V5, V4, V3, V2, V1, V0, hV7, hV6, hV5, hV4, hV3, hV2, hV1, hV0, hV0_poly⟩
  rw [hU_def] at hV7 hV6 hV5 hV4 hV3 hV2 hV1 hV0
  have hV7_b : 0 ≤ V7 ∧ V7 ≤ (B_LO : ℝ) := by
    rw [← hV7]; exact ⟨by linarith only [hU0, hU_le, hBLO_pos], by linarith only [hU0, hU_le]⟩
  have hV6_b := horner_stage_bounds hV6 (by norm_num : (0 : ℝ) < 16) (by norm_num) hBLO_pos hU0 hU_le hV7_b.1 hV7_b.2
  have hV5_b := horner_stage_bounds hV5 (by norm_num : (0 : ℝ) < 16) (by norm_num) hBLO_pos hU0 hU_le hV6_b.1 hV6_b.2
  have hV4_b := horner_stage_bounds hV4 (by norm_num : (0 : ℝ) < 16) (by norm_num) hBLO_pos hU0 hU_le hV5_b.1 hV5_b.2
  have hV3_b := horner_stage_bounds hV3 (by norm_num : (0 : ℝ) < 16) (by norm_num) hBLO_pos hU0 hU_le hV4_b.1 hV4_b.2
  have hV2_b := horner_stage_bounds hV2 (by norm_num : (0 : ℝ) < 16) (by norm_num) hBLO_pos hU0 hU_le hV3_b.1 hV3_b.2
  have hV1_b := horner_stage_bounds hV1 (by norm_num : (0 : ℝ) < 16) (by norm_num) hBLO_pos hU0 hU_le hV2_b.1 hV2_b.2
  have hv7_le : v7 ≤ B_LO := by rw [← hv7]; exact Nat.sub_le _ _
  have hv7_err : |(v7 : ℝ) - V7| ≤ 2 := by
    have hsub : u / 368 ≤ B_LO := by unfold B_LO at hu_le ⊢; omega
    rw [← hv7, ← hV7, Nat.cast_sub hsub]
    have ⟨hd0, hd1⟩ := nat_div_sub_le_one u 368 (by norm_num)
    have hUu' := abs_le.mp hUu
    rw [abs_le]; constructor <;> linarith only [hUu'.1, hUu'.2, hd0, hd1]
  have hv6_step := horner_step_bound (m := 16) (d := 294) hv6 hV6 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hv7_le hUu hV7_b hv7_err
  have hv5_step := horner_step_bound (m := 16) (d := 228) hv5 hV5 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hv6_step.1 hUu hV6_b (hv6_step.2.trans (by norm_num))
  have hv4_step := horner_step_bound (m := 16) (d := 170) hv4 hV4 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hv5_step.1 hUu hV5_b (hv5_step.2.trans (by norm_num))
  have hv3_step := horner_step_bound (m := 16) (d := 120) hv3 hV3 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hv4_step.1 hUu hV4_b (hv4_step.2.trans (by norm_num))
  have hv2_step := horner_step_bound (m := 16) (d := 78) hv2 hV2 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hv3_step.1 hUu hV3_b (hv3_step.2.trans (by norm_num))
  have hv1_step := horner_step_bound (m := 16) (d := 44) hv1 hV1 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hv2_step.1 hUu hV2_b (hv2_step.2.trans (by norm_num))
  have hv0_step := horner_step_bound (m := 16) (d := 18) hv0 hV0 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hv1_step.1 hUu hV1_b (hv1_step.2.trans (by norm_num))
  -- omega11 Horner chain
  generalize hw7 : B_LO - u / 400 = w7
  generalize hw6 : B_LO - (u * w7) / 691489734656 = w6
  generalize hw5 : B_LO - (u * w6) / 541165879296 = w5
  generalize hw4 : B_LO - (u * w5) / 408021893120 = w4
  generalize hw3 : B_LO - (u * w4) / 292057776128 = w3
  generalize hw2 : B_LO - (u * w3) / 193273528320 = w2
  generalize hw1 : B_LO - (u * w2) / 111669149696 = w1
  generalize hw0 : B_LO - (u * w1) / 47244640256 = w0
  rcases real_om11_horner_chain y with
    ⟨W7, W6, W5, W4, W3, W2, W1, W0, hW7, hW6, hW5, hW4, hW3, hW2, hW1, hW0, hW0_poly⟩
  rw [hU_def] at hW7 hW6 hW5 hW4 hW3 hW2 hW1 hW0
  have hW7_b : 0 ≤ W7 ∧ W7 ≤ (B_LO : ℝ) := by
    rw [← hW7]; exact ⟨by linarith only [hU0, hU_le, hBLO_pos], by linarith only [hU0, hU_le]⟩
  have hW6_b := horner_stage_bounds hW6 (by norm_num : (0 : ℝ) < 16) (by norm_num) hBLO_pos hU0 hU_le hW7_b.1 hW7_b.2
  have hW5_b := horner_stage_bounds hW5 (by norm_num : (0 : ℝ) < 16) (by norm_num) hBLO_pos hU0 hU_le hW6_b.1 hW6_b.2
  have hW4_b := horner_stage_bounds hW4 (by norm_num : (0 : ℝ) < 16) (by norm_num) hBLO_pos hU0 hU_le hW5_b.1 hW5_b.2
  have hW3_b := horner_stage_bounds hW3 (by norm_num : (0 : ℝ) < 16) (by norm_num) hBLO_pos hU0 hU_le hW4_b.1 hW4_b.2
  have hW2_b := horner_stage_bounds hW2 (by norm_num : (0 : ℝ) < 16) (by norm_num) hBLO_pos hU0 hU_le hW3_b.1 hW3_b.2
  have hW1_b := horner_stage_bounds hW1 (by norm_num : (0 : ℝ) < 16) (by norm_num) hBLO_pos hU0 hU_le hW2_b.1 hW2_b.2
  have hw7_le : w7 ≤ B_LO := by rw [← hw7]; exact Nat.sub_le _ _
  have hw7_err : |(w7 : ℝ) - W7| ≤ 2 := by
    have hsub : u / 400 ≤ B_LO := by unfold B_LO at hu_le ⊢; omega
    rw [← hw7, ← hW7, Nat.cast_sub hsub]
    have ⟨hd0, hd1⟩ := nat_div_sub_le_one u 400 (by norm_num)
    have hUu' := abs_le.mp hUu
    rw [abs_le]; constructor <;> linarith only [hUu'.1, hUu'.2, hd0, hd1]
  have hw6_step := horner_step_bound (m := 16) (d := 322) hw6 hW6 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hw7_le hUu hW7_b hw7_err
  have hw5_step := horner_step_bound (m := 16) (d := 252) hw5 hW5 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hw6_step.1 hUu hW6_b (hw6_step.2.trans (by norm_num))
  have hw4_step := horner_step_bound (m := 16) (d := 190) hw4 hW4 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hw5_step.1 hUu hW5_b (hw5_step.2.trans (by norm_num))
  have hw3_step := horner_step_bound (m := 16) (d := 136) hw3 hW3 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hw4_step.1 hUu hW4_b (hw4_step.2.trans (by norm_num))
  have hw2_step := horner_step_bound (m := 16) (d := 90) hw2 hW2 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hw3_step.1 hUu hW3_b (hw3_step.2.trans (by norm_num))
  have hw1_step := horner_step_bound (m := 16) (d := 52) hw1 hW1 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hw2_step.1 hUu hW2_b (hw2_step.2.trans (by norm_num))
  have hw0_step := horner_step_bound (m := 16) (d := 22) hw0 hW0 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hw1_step.1 hUu hW1_b (hw1_step.2.trans (by norm_num))
  have hy18 : y ^ 18 ≤ (4 : ℝ) ^ 18 := pow_le_pow_left₀ hy0 hy4 18
  have hom9_tay : (B_LO : ℝ) * |omega9 y - omega9Poly16 y| ≤ 11 := by
    have ht := abs_omega9_sub_omega9Poly16_le y
    have hmul : (B_LO : ℝ) * |omega9 y - omega9Poly16 y| ≤
        (B_LO : ℝ) * ((4 : ℝ) ^ 18 / 13989186547015680000) :=
      mul_le_mul_of_nonneg_left (ht.trans (div_le_div_of_nonneg_right hy18 (by norm_num))) hBLO_pos.le
    rw [hBLO_val] at hmul ⊢; exact hmul.trans (by norm_num)
  have hom11_tay : (B_LO : ℝ) * |omega11 y - omega11Poly16 y| ≤ 4 := by
    have ht := abs_omega11_sub_omega11Poly16_le y
    have hmul : (B_LO : ℝ) * |omega11 y - omega11Poly16 y| ≤
        (B_LO : ℝ) * ((4 : ℝ) ^ 18 / 41967559641047040000) :=
      mul_le_mul_of_nonneg_left (ht.trans (div_le_div_of_nonneg_right hy18 (by norm_num))) hBLO_pos.le
    rw [hBLO_val] at hmul ⊢; exact hmul.trans (by norm_num)
  refine ⟨?_, ?_⟩
  · have hrew : (v0 : ℝ) - (B_LO : ℝ) * omega9 y =
        ((v0 : ℝ) - V0) - (B_LO : ℝ) * (omega9 y - omega9Poly16 y) := by rw [hV0_poly]; ring
    calc |(v0 : ℝ) - (B_LO : ℝ) * omega9 y|
      _ = |((v0 : ℝ) - V0) - (B_LO : ℝ) * (omega9 y - omega9Poly16 y)| := by rw [hrew]
      _ ≤ |(v0 : ℝ) - V0| + (B_LO : ℝ) * |omega9 y - omega9Poly16 y| := by
          refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_pos hBLO_pos]
      _ ≤ (1 + (1 + 2 * (16 : Nat)) / 18) + 11 := add_le_add hv0_step.2 hom9_tay
      _ ≤ 20 := by norm_num
  · have hrew : (w0 : ℝ) - (B_LO : ℝ) * omega11 y =
        ((w0 : ℝ) - W0) - (B_LO : ℝ) * (omega11 y - omega11Poly16 y) := by rw [hW0_poly]; ring
    calc |(w0 : ℝ) - (B_LO : ℝ) * omega11 y|
      _ = |((w0 : ℝ) - W0) - (B_LO : ℝ) * (omega11 y - omega11Poly16 y)| := by rw [hrew]
      _ ≤ |(w0 : ℝ) - W0| + (B_LO : ℝ) * |omega11 y - omega11Poly16 y| := by
          refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_pos hBLO_pos]
      _ ≤ (1 + (1 + 2 * (16 : Nat)) / 22) + 4 := add_le_add hw0_step.2 hom11_tay
      _ ≤ 45 := by norm_num

/-- **Master Soundness of `evalOm9Om11Nat`**:
For any positive rational radius `r = rNum / rDen` with certified `2^48`-scale floor `rHi` and any
positive grid numerator `1 ≤ t0Num ≤ T_TAIL_MAX_NUM`, if `(evalOm9Om11Nat rNum rDen rHi t0Num).1 = true`,
then the returned pair approximates `(2^31 * omega9(r * t0Num / 1024), 2^31 * omega11(r * t0Num / 1024))`
within `(20, 45)`. -/
theorem evalOm9Om11Nat_sound {rNum rDen rHi t0Num : Nat}
    (hrNum : 1 ≤ rNum) (hrDen : 1 ≤ rDen)
    (hr_lo : rHi * rDen ≤ B_HI * rNum)
    (hr_hi : B_HI * rNum ≤ (rHi + 1) * rDen)
    (ht0_lo : 1 ≤ t0Num) (ht0_hi : t0Num ≤ T_TAIL_MAX_NUM) :
    let res := evalOm9Om11Nat rNum rDen rHi t0Num
    let y : ℝ := ((rNum : ℝ) / (rDen : ℝ)) * ((t0Num : ℝ) / 1024)
    res.1 = true →
    |(res.2.1).toReal - (B_LO : ℝ) * omega9 y| ≤ 20 ∧
    |(res.2.2).toReal - (B_LO : ℝ) * omega11 y| ≤ 45 := by
  dsimp only [evalOm9Om11Nat]
  simp only [nat_mul_def, nat_div_def, nat_add_def]
  let n : Nat := rNum * t0Num
  let dy : Nat := T_GRID * rDen
  have hn_pos : 1 ≤ n := Nat.mul_pos hrNum ht0_lo
  have hdy_pos : 1 ≤ dy := Nat.mul_pos (by unfold T_GRID; norm_num) hrDen
  have hdyR_pos : (0 : ℝ) < (dy : ℝ) := by exact_mod_cast hdy_pos
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hy_eq : ((rNum : ℝ) / (rDen : ℝ)) * ((t0Num : ℝ) / 1024) = (n : ℝ) / (dy : ℝ) := by
    dsimp only [n, dy]; unfold T_GRID; push_cast; ring
  by_cases hge : 4 * dy ≤ n
  · -- Large argument branch: `y ≥ 4`
    have hble : Nat.ble (4 * (T_GRID * rDen)) (rNum * t0Num) = true := Nat.ble_eq.mpr hge
    simp only [hble, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    generalize hsc : evalSinCosNat rHi t0Num = sc
    by_cases hsc_ok : sc.ok = true
    · simp only [hsc_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      intro _
      have hrDenR_pos : (0 : ℝ) < (rDen : ℝ) := by exact_mod_cast hrDen
      have hr_loR : (rHi : ℝ) ≤ (B_HI : ℝ) * ((rNum : ℝ) / (rDen : ℝ)) := by
        rw [mul_div_assoc', le_div_iff₀ hrDenR_pos]; exact_mod_cast hr_lo
      have hr_hiR : (B_HI : ℝ) * ((rNum : ℝ) / (rDen : ℝ)) ≤ (rHi : ℝ) + 1 := by
        rw [mul_div_assoc', div_le_iff₀ hrDenR_pos]; exact_mod_cast hr_hi
      have htrig := evalSinCosNat_sound hr_loR hr_hiR ht0_hi (by rwa [hsc])
      dsimp only at htrig
      rw [hsc] at htrig
      rcases htrig with ⟨_, _, hsin_err, hcos_err⟩
      let y : ℝ := ((rNum : ℝ) / (rDen : ℝ)) * ((t0Num : ℝ) / 1024)
      let sVal : SInt := sSigned (!sc.sinNeg) sc.sinMag
      let cVal : SInt := sSigned (!sc.cosNeg) sc.cosMag
      let sR : ℝ := sVal.toReal
      let cR : ℝ := cVal.toReal
      have hy_ge4 : 4 ≤ y := by
        dsimp only [y]; rw [hy_eq, le_div_iff₀ hdyR_pos]; exact_mod_cast hge
      have hy_pos : 0 < y := by linarith
      have hgeR : 4 * (dy : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
      let dy2 : Nat := dy * dy
      let dy4 : Nat := dy2 * dy2
      let dy5 : Nat := dy4 * dy
      let n2 : Nat := n * n
      let n4 : Nat := n2 * n2
      let n7 : Nat := n4 * n2 * n
      let n9 : Nat := n7 * n2
      have hn2_pos : 1 ≤ n2 := Nat.mul_pos hn_pos hn_pos
      have hn4_pos : 1 ≤ n4 := Nat.mul_pos hn2_pos hn2_pos
      have hn7_pos : 1 ≤ n7 := Nat.mul_pos (Nat.mul_pos hn4_pos hn2_pos) hn_pos
      have hn9_pos : 1 ≤ n9 := Nat.mul_pos hn7_pos hn2_pos
      -- Bound for omega9:
      let p9Sin : SInt := sAdd (sOfNat (15 * dy2)) (sNeg (sOfNat (6 * n2)))
      let p9Cos : SInt := sAdd (sOfNat (15 * dy2)) (sNeg (sOfNat n2))
      let inner9 : SInt := sAdd (sMul (sMulNat sVal dy) p9Sin) (sNeg (sMul (sMulNat cVal n) p9Cos))
      have htdiv9 := abs_sTdivNat_sub_div_le (sMulNat inner9 (105 * dy4)) hn7_pos
      have hexact9 :
          (sMulNat inner9 (105 * dy4)).toReal / (n7 : ℝ) - (B_LO : ℝ) * omega9 y =
          (105 * (dy : ℝ) ^ 4 *
            ((dy : ℝ) * (15 * (dy : ℝ) ^ 2 - 6 * (n : ℝ) ^ 2) * (sR - (B_LO : ℝ) * Real.sin y) -
             (n : ℝ) * (15 * (dy : ℝ) ^ 2 - (n : ℝ) ^ 2) * (cR - (B_LO : ℝ) * Real.cos y))) /
            ((n : ℝ) ^ 7) := by
        dsimp only [inner9, p9Sin, p9Cos, sR, cR, dy2, dy4, n2, n4, n7]
        rw [omega9_of_ne_zero hy_pos.ne']
        simp only [sMulNat_toReal, sAdd_toReal, sNeg_toReal, sMul_toReal, sOfNat_toReal,
          Nat.cast_mul, Nat.cast_ofNat]
        generalize Real.sin y = sinY
        generalize Real.cos y = cosY
        have hy_nd : y = (n : ℝ) / (dy : ℝ) := hy_eq
        rw [hy_nd]
        field_simp [hnR_pos.ne', hdyR_pos.ne']
        ring
      have hprop9 :
          |(105 * (dy : ℝ) ^ 4 *
            ((dy : ℝ) * (15 * (dy : ℝ) ^ 2 - 6 * (n : ℝ) ^ 2) * (sR - (B_LO : ℝ) * Real.sin y) -
             (n : ℝ) * (15 * (dy : ℝ) ^ 2 - (n : ℝ) ^ 2) * (cR - (B_LO : ℝ) * Real.cos y))) /
            ((n : ℝ) ^ 7)| ≤ 19 := by
        rw [abs_div, abs_of_pos (pow_pos hnR_pos 7), div_le_iff₀ (pow_pos hnR_pos 7)]
        have h6n2 : 0 ≤ 6 * (n : ℝ) ^ 2 - 15 * (dy : ℝ) ^ 2 := by nlinarith only [hgeR, hdyR_pos]
        have hn2_15 : 0 ≤ (n : ℝ) ^ 2 - 15 * (dy : ℝ) ^ 2 := by nlinarith only [hgeR, hdyR_pos]
        have hp9s : |15 * (dy : ℝ) ^ 2 - 6 * (n : ℝ) ^ 2| = 6 * (n : ℝ) ^ 2 - 15 * (dy : ℝ) ^ 2 := by
          rw [abs_of_nonpos (by linarith only [h6n2])]; ring
        have hp9c : |15 * (dy : ℝ) ^ 2 - (n : ℝ) ^ 2| = (n : ℝ) ^ 2 - 15 * (dy : ℝ) ^ 2 := by
          rw [abs_of_nonpos (by linarith only [hn2_15])]; ring
        have h1 :
            |105 * (dy : ℝ) ^ 4 *
              ((dy : ℝ) * (15 * (dy : ℝ) ^ 2 - 6 * (n : ℝ) ^ 2) * (sR - (B_LO : ℝ) * Real.sin y) -
               (n : ℝ) * (15 * (dy : ℝ) ^ 2 - (n : ℝ) ^ 2) * (cR - (B_LO : ℝ) * Real.cos y))| ≤
            525 * (dy : ℝ) ^ 4 *
              ((dy : ℝ) * (6 * (n : ℝ) ^ 2 - 15 * (dy : ℝ) ^ 2) +
               (n : ℝ) * ((n : ℝ) ^ 2 - 15 * (dy : ℝ) ^ 2)) := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 105 * (dy : ℝ) ^ 4)]
          have hinner :
              |(dy : ℝ) * (15 * (dy : ℝ) ^ 2 - 6 * (n : ℝ) ^ 2) * (sR - (B_LO : ℝ) * Real.sin y) -
               (n : ℝ) * (15 * (dy : ℝ) ^ 2 - (n : ℝ) ^ 2) * (cR - (B_LO : ℝ) * Real.cos y)| ≤
              (dy : ℝ) * (6 * (n : ℝ) ^ 2 - 15 * (dy : ℝ) ^ 2) * 5 +
              (n : ℝ) * ((n : ℝ) ^ 2 - 15 * (dy : ℝ) ^ 2) * 5 := by
            refine (abs_sub _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_mul, abs_of_pos hdyR_pos, hp9s]
              exact mul_le_mul_of_nonneg_left hsin_err (mul_nonneg hdyR_pos.le h6n2)
            · rw [abs_mul, abs_mul, abs_of_pos hnR_pos, hp9c]
              exact mul_le_mul_of_nonneg_left hcos_err (mul_nonneg hnR_pos.le hn2_15)
          calc 105 * (dy : ℝ) ^ 4 * _
            _ ≤ 105 * (dy : ℝ) ^ 4 *
                  ((dy : ℝ) * (6 * (n : ℝ) ^ 2 - 15 * (dy : ℝ) ^ 2) * 5 +
                   (n : ℝ) * ((n : ℝ) ^ 2 - 15 * (dy : ℝ) ^ 2) * 5) :=
                mul_le_mul_of_nonneg_left hinner (by positivity)
            _ = _ := by ring
        have h2 :
            525 * (dy : ℝ) ^ 4 *
              ((dy : ℝ) * (6 * (n : ℝ) ^ 2 - 15 * (dy : ℝ) ^ 2) +
               (n : ℝ) * ((n : ℝ) ^ 2 - 15 * (dy : ℝ) ^ 2)) ≤
            19 * (n : ℝ) ^ 7 := by
          let k : ℝ := (n : ℝ) - 4 * (dy : ℝ)
          have hk : 0 ≤ k := by dsimp [k]; linarith
          have hn_k : (n : ℝ) = 4 * (dy : ℝ) + k := by dsimp [k]; ring
          have hdiff_nn :
              0 ≤ 19 * (4 * (dy : ℝ) + k) ^ 7 -
                525 * (dy : ℝ) ^ 4 *
                  ((dy : ℝ) * (6 * (4 * (dy : ℝ) + k) ^ 2 - 15 * (dy : ℝ) ^ 2) +
                   (4 * (dy : ℝ) + k) * ((4 * (dy : ℝ) + k) ^ 2 - 15 * (dy : ℝ) ^ 2)) := by
            have hid :
                19 * (4 * (dy : ℝ) + k) ^ 7 -
                  525 * (dy : ℝ) ^ 4 *
                    ((dy : ℝ) * (6 * (4 * (dy : ℝ) + k) ^ 2 - 15 * (dy : ℝ) ^ 2) +
                     (4 * (dy : ℝ) + k) * ((4 * (dy : ℝ) + k) ^ 2 - 15 * (dy : ℝ) ^ 2)) =
                266671 * (dy : ℝ) ^ 7 + 502243 * (dy : ℝ) ^ 6 * k +
                399126 * (dy : ℝ) ^ 5 * k ^ 2 + 169715 * (dy : ℝ) ^ 4 * k ^ 3 +
                42560 * (dy : ℝ) ^ 3 * k ^ 4 + 6384 * (dy : ℝ) ^ 2 * k ^ 5 +
                532 * (dy : ℝ) * k ^ 6 + 19 * k ^ 7 := by ring
            rw [hid]; positivity
          rw [hn_k]; linarith only [hdiff_nn]
        exact h1.trans h2
      -- Bound for omega11:
      let p11Sin : SInt := sAdd (sOfNat (105 * dy4 + n4)) (sNeg (sOfNat (45 * (n2 * dy2))))
      let p11Cos : SInt := sAdd (sOfNat (105 * dy2)) (sNeg (sOfNat (10 * n2)))
      let inner11 : SInt := sAdd (sMul sVal p11Sin) (sNeg (sMul (sMulNat cVal (n * dy)) p11Cos))
      have htdiv11 := abs_sTdivNat_sub_div_le (sMulNat inner11 (945 * dy5)) hn9_pos
      have hexact11 :
          (sMulNat inner11 (945 * dy5)).toReal / (n9 : ℝ) - (B_LO : ℝ) * omega11 y =
          (945 * (dy : ℝ) ^ 5 *
            ((105 * (dy : ℝ) ^ 4 + (n : ℝ) ^ 4 - 45 * (n : ℝ) ^ 2 * (dy : ℝ) ^ 2) *
              (sR - (B_LO : ℝ) * Real.sin y) -
             (n : ℝ) * (dy : ℝ) * (105 * (dy : ℝ) ^ 2 - 10 * (n : ℝ) ^ 2) *
              (cR - (B_LO : ℝ) * Real.cos y))) / ((n : ℝ) ^ 9) := by
        dsimp only [inner11, p11Sin, p11Cos, sR, cR, dy2, dy4, dy5, n2, n4, n7, n9]
        rw [omega11_of_ne_zero hy_pos.ne']
        simp only [sMulNat_toReal, sAdd_toReal, sNeg_toReal, sMul_toReal, sOfNat_toReal,
          Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
        generalize Real.sin y = sinY
        generalize Real.cos y = cosY
        have hy_nd : y = (n : ℝ) / (dy : ℝ) := hy_eq
        rw [hy_nd]
        field_simp [hnR_pos.ne', hdyR_pos.ne']
        ring
      have hprop11 :
          |(945 * (dy : ℝ) ^ 5 *
            ((105 * (dy : ℝ) ^ 4 + (n : ℝ) ^ 4 - 45 * (n : ℝ) ^ 2 * (dy : ℝ) ^ 2) *
              (sR - (B_LO : ℝ) * Real.sin y) -
             (n : ℝ) * (dy : ℝ) * (105 * (dy : ℝ) ^ 2 - 10 * (n : ℝ) ^ 2) *
              (cR - (B_LO : ℝ) * Real.cos y))) / ((n : ℝ) ^ 9)| ≤ 39 := by
        rw [abs_div, abs_of_pos (pow_pos hnR_pos 9), div_le_iff₀ (pow_pos hnR_pos 9)]
        have hp11s :
            |105 * (dy : ℝ) ^ 4 + (n : ℝ) ^ 4 - 45 * (n : ℝ) ^ 2 * (dy : ℝ) ^ 2| ≤
              105 * (dy : ℝ) ^ 4 + 45 * (n : ℝ) ^ 2 * (dy : ℝ) ^ 2 + (n : ℝ) ^ 4 := by
          rw [abs_le]
          have ha : 0 ≤ 105 * (dy : ℝ) ^ 4 + (n : ℝ) ^ 4 := by positivity
          have hb : 0 ≤ 45 * (n : ℝ) ^ 2 * (dy : ℝ) ^ 2 := by positivity
          constructor <;> linarith
        have h10n2 : 0 ≤ 10 * (n : ℝ) ^ 2 - 105 * (dy : ℝ) ^ 2 := by nlinarith only [hgeR, hdyR_pos]
        have hp11c :
            |105 * (dy : ℝ) ^ 2 - 10 * (n : ℝ) ^ 2| = 10 * (n : ℝ) ^ 2 - 105 * (dy : ℝ) ^ 2 := by
          rw [abs_of_nonpos (by linarith only [h10n2])]; ring
        have h1 :
            |945 * (dy : ℝ) ^ 5 *
              ((105 * (dy : ℝ) ^ 4 + (n : ℝ) ^ 4 - 45 * (n : ℝ) ^ 2 * (dy : ℝ) ^ 2) *
                (sR - (B_LO : ℝ) * Real.sin y) -
               (n : ℝ) * (dy : ℝ) * (105 * (dy : ℝ) ^ 2 - 10 * (n : ℝ) ^ 2) *
                (cR - (B_LO : ℝ) * Real.cos y))| ≤
            4725 * (dy : ℝ) ^ 5 *
              ((105 * (dy : ℝ) ^ 4 + 45 * (n : ℝ) ^ 2 * (dy : ℝ) ^ 2 + (n : ℝ) ^ 4) +
               (n : ℝ) * (dy : ℝ) * (10 * (n : ℝ) ^ 2 - 105 * (dy : ℝ) ^ 2)) := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 945 * (dy : ℝ) ^ 5)]
          have hinner :
              |(105 * (dy : ℝ) ^ 4 + (n : ℝ) ^ 4 - 45 * (n : ℝ) ^ 2 * (dy : ℝ) ^ 2) *
                (sR - (B_LO : ℝ) * Real.sin y) -
               (n : ℝ) * (dy : ℝ) * (105 * (dy : ℝ) ^ 2 - 10 * (n : ℝ) ^ 2) *
                (cR - (B_LO : ℝ) * Real.cos y)| ≤
              (105 * (dy : ℝ) ^ 4 + 45 * (n : ℝ) ^ 2 * (dy : ℝ) ^ 2 + (n : ℝ) ^ 4) * 5 +
              (n : ℝ) * (dy : ℝ) * (10 * (n : ℝ) ^ 2 - 105 * (dy : ℝ) ^ 2) * 5 := by
            refine (abs_sub _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul]
              exact mul_le_mul hp11s hsin_err (abs_nonneg _) (by positivity)
            · rw [abs_mul, abs_mul, abs_mul, abs_of_pos hnR_pos, abs_of_pos hdyR_pos, hp11c]
              exact mul_le_mul_of_nonneg_left hcos_err
                (mul_nonneg (mul_nonneg hnR_pos.le hdyR_pos.le) h10n2)
          calc 945 * (dy : ℝ) ^ 5 * _
            _ ≤ 945 * (dy : ℝ) ^ 5 *
                  ((105 * (dy : ℝ) ^ 4 + 45 * (n : ℝ) ^ 2 * (dy : ℝ) ^ 2 + (n : ℝ) ^ 4) * 5 +
                   (n : ℝ) * (dy : ℝ) * (10 * (n : ℝ) ^ 2 - 105 * (dy : ℝ) ^ 2) * 5) :=
                mul_le_mul_of_nonneg_left hinner (by positivity)
            _ = _ := by ring
        have h2 :
            4725 * (dy : ℝ) ^ 5 *
              ((105 * (dy : ℝ) ^ 4 + 45 * (n : ℝ) ^ 2 * (dy : ℝ) ^ 2 + (n : ℝ) ^ 4) +
               (n : ℝ) * (dy : ℝ) * (10 * (n : ℝ) ^ 2 - 105 * (dy : ℝ) ^ 2)) ≤
            39 * (n : ℝ) ^ 9 := by
          let k : ℝ := (n : ℝ) - 4 * (dy : ℝ)
          have hk : 0 ≤ k := by dsimp [k]; linarith
          have hn_k : (n : ℝ) = 4 * (dy : ℝ) + k := by dsimp [k]; ring
          have hdiff_nn :
              0 ≤ 39 * (4 * (dy : ℝ) + k) ^ 9 -
                4725 * (dy : ℝ) ^ 5 *
                  ((105 * (dy : ℝ) ^ 4 + 45 * (4 * (dy : ℝ) + k) ^ 2 * (dy : ℝ) ^ 2 +
                    (4 * (dy : ℝ) + k) ^ 4) +
                   (4 * (dy : ℝ) + k) * (dy : ℝ) *
                    (10 * (4 * (dy : ℝ) + k) ^ 2 - 105 * (dy : ℝ) ^ 2)) := by
            have hid :
                39 * (4 * (dy : ℝ) + k) ^ 9 -
                  4725 * (dy : ℝ) ^ 5 *
                    ((105 * (dy : ℝ) ^ 4 + 45 * (4 * (dy : ℝ) + k) ^ 2 * (dy : ℝ) ^ 2 +
                      (4 * (dy : ℝ) + k) ^ 4) +
                     (4 * (dy : ℝ) + k) * (dy : ℝ) *
                      (10 * (4 * (dy : ℝ) + k) ^ 2 - 105 * (dy : ℝ) ^ 2)) =
                4076391 * (dy : ℝ) ^ 9 + 18320661 * (dy : ℝ) ^ 8 * k +
                21769911 * (dy : ℝ) ^ 7 * k ^ 2 + 13295646 * (dy : ℝ) ^ 6 * k ^ 3 +
                5027211 * (dy : ℝ) ^ 5 * k ^ 4 + 1257984 * (dy : ℝ) ^ 4 * k ^ 5 +
                209664 * (dy : ℝ) ^ 3 * k ^ 6 + 22464 * (dy : ℝ) ^ 2 * k ^ 7 +
                1404 * (dy : ℝ) * k ^ 8 + 39 * k ^ 9 := by ring
            rw [hid]; positivity
          rw [hn_k]; linarith only [hdiff_nn]
        exact h1.trans h2
      refine ⟨?_, ?_⟩
      · calc |(sTdivNat (sMulNat inner9 (105 * dy4)) n7).toReal - (B_LO : ℝ) * omega9 y|
          _ ≤ |(sTdivNat (sMulNat inner9 (105 * dy4)) n7).toReal -
                (sMulNat inner9 (105 * dy4)).toReal / (n7 : ℝ)| +
              |(sMulNat inner9 (105 * dy4)).toReal / (n7 : ℝ) - (B_LO : ℝ) * omega9 y| := by
              simpa using abs_add_le
                ((sTdivNat (sMulNat inner9 (105 * dy4)) n7).toReal -
                  (sMulNat inner9 (105 * dy4)).toReal / (n7 : ℝ))
                ((sMulNat inner9 (105 * dy4)).toReal / (n7 : ℝ) - (B_LO : ℝ) * omega9 y)
          _ ≤ 1 + 19 := by rw [hexact9]; exact add_le_add htdiv9 hprop9
          _ = 20 := by norm_num
      · calc |(sTdivNat (sMulNat inner11 (945 * dy5)) n9).toReal - (B_LO : ℝ) * omega11 y|
          _ ≤ |(sTdivNat (sMulNat inner11 (945 * dy5)) n9).toReal -
                (sMulNat inner11 (945 * dy5)).toReal / (n9 : ℝ)| +
              |(sMulNat inner11 (945 * dy5)).toReal / (n9 : ℝ) - (B_LO : ℝ) * omega11 y| := by
              simpa using abs_add_le
                ((sTdivNat (sMulNat inner11 (945 * dy5)) n9).toReal -
                  (sMulNat inner11 (945 * dy5)).toReal / (n9 : ℝ))
                ((sMulNat inner11 (945 * dy5)).toReal / (n9 : ℝ) - (B_LO : ℝ) * omega11 y)
          _ ≤ 1 + 39 := by rw [hexact11]; exact add_le_add htdiv11 hprop11
          _ ≤ 45 := by norm_num
    · have hsc_f : sc.ok = false := Bool.eq_false_iff.mpr hsc_ok
      simp [hsc_f]
  · -- Small argument branch: `0 < y < 4`
    have hble : Nat.ble (4 * (T_GRID * rDen)) (rNum * t0Num) = false :=
      Bool.eq_false_iff.mpr (fun h => hge (Nat.ble_eq.mp h))
    have hlt : n < 4 * dy := Nat.lt_of_not_le hge
    simp only [hble, Bool.not_false, ↓reduceIte]
    intro _
    let y : ℝ := ((rNum : ℝ) / (rDen : ℝ)) * ((t0Num : ℝ) / 1024)
    have hy0 : 0 ≤ y := by dsimp [y]; positivity
    have hy4 : y ≤ 4 := by
      dsimp [y]; rw [hy_eq, div_le_iff₀ hdyR_pos]
      have : (n : ℝ) ≤ 4 * (dy : ℝ) := by exact_mod_cast hlt.le
      linarith
    let u : Nat := (B_LO * (n * n)) / (dy * dy)
    have hu_le : u ≤ 16 * B_LO := by
      dsimp only [u]
      have hsq : n * n ≤ 16 * (dy * dy) := by
        calc n * n ≤ (4 * dy) * (4 * dy) := Nat.mul_le_mul hlt.le hlt.le
          _ = 16 * (dy * dy) := by ring
      have hmul : B_LO * (n * n) ≤ (16 * B_LO) * (dy * dy) := by
        calc B_LO * (n * n) ≤ B_LO * (16 * (dy * dy)) := Nat.mul_le_mul_left B_LO hsq
          _ = (16 * B_LO) * (dy * dy) := by ring
      have hdy2_pos : 0 < dy * dy := Nat.mul_pos hdy_pos hdy_pos
      have hdiv := Nat.div_le_div_right hmul (c := dy * dy)
      rwa [Nat.mul_div_cancel (16 * B_LO) hdy2_pos] at hdiv
    have hUu : |(B_LO : ℝ) * y ^ 2 - (u : ℝ)| ≤ 1 := by
      have hdy2_pos : 1 ≤ dy * dy := Nat.mul_pos hdy_pos hdy_pos
      have ⟨hd0, hd1⟩ := nat_div_sub_le_one (B_LO * (n * n)) (dy * dy) hdy2_pos
      have heq_U : (B_LO : ℝ) * y ^ 2 = ((B_LO * (n * n) : Nat) : ℝ) / ((dy * dy : Nat) : ℝ) := by
        dsimp [y]; rw [hy_eq]; push_cast; ring
      rw [heq_U]; dsimp only [u]
      rw [abs_le]; constructor <;> linarith only [hd0, hd1]
    exact evalOm9Om11SmallFromU_sound hy0 hy4 hu_le hUu

end

end TruthMines.Results.UnitDistanceDensity11D
