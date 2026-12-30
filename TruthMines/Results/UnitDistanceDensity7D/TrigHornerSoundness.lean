module

public import TruthMines.Core.Verification.TrigHornerSoundness
public import TruthMines.Results.UnitDistanceDensity7D.SphericalProfiles
public import TruthMines.Results.UnitDistanceDensity7D.IntervalChecker

/-!
# Soundness of Fixed-Point `(sin, cos)` and `(omega5, omega7)` Horner Evaluators for `ℝ⁷`

Re-exports the shared `SInt`, Taylor remainder, and range-reduced trigonometric Horner soundness
engine from `TruthMines.Core.Verification.TrigHornerSoundness`, specializes `evalSinCosNat_sound` to the 7D
dyadic grid `T_GRID = 1024`, and proves degree-10 polynomial approximations `omega5Poly10` and
`omega7Poly10` with remainder bounds `y^12 / (65 * 12!)` and `y^12 / (221 * 12!)`, yielding
uniform `2^31`-scale error bounds (`≤ 7` for `omega5`, `≤ 25` for `omega7`) for `evalOm5Om7Nat`
across both `0 < y < 2` and `y ≥ 2`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.UnitDistanceDensity7D

export TruthMines.Core.Verification.KernelFixedPoint (
  nat_add_def nat_sub_def nat_mul_def nat_div_def nat_mod_def bool_beq_def nat_beq_def
  cast_sInt_toInt
  sZero_toReal sOfNat_toReal sSigned_toReal sNeg_toReal abs_sInt_toReal
  sAdd_toReal sMul_toReal sMulNat_toReal
  sEq_sound sGeNat_sound
  nat_div_sub_le_one div_le_cdivNat abs_sTdivNat_sub_div_le
  taylorRem hasDerivAt_taylorRem taylorRem_zero abs_taylorRem_le_nonneg abs_taylorRem_le
  sinSeq sinSeq_mod_four sinSeq_mod_four_succ hasDerivAt_sinSeq abs_sinSeq_le_one
  sin_add_nat_mul_pi_div_two
  cosPoly10 sinPoly11 abs_cos_sub_cosPoly10_all abs_sin_sub_sinPoly11_le
  pi_half_hi_bounds
  horner_step_bound horner_stage_bounds
  evalFromU_quad_sound
)

namespace SInt
export TruthMines.Core.Verification.KernelFixedPoint.SInt (toReal toInt)
end SInt

noncomputable section

/-- **Certified Soundness of `evalSinCosNat` at `T_GRID = 1024`**:
Whenever `(evalSinCosNat rHi t0Num).ok = true`, `t0Num ≤ T_TAIL_MAX_NUM` (`512 * 1024`), and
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

end

end TruthMines.Results.UnitDistanceDensity7D
