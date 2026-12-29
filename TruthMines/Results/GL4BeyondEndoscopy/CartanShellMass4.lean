-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.CartanEvaluation4
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Exact Lebesgue shell masses for the actual real Cartans

The real multiplicative shell contributes 2 and the ordinary complex
entrywise shell contributes π. The self-dual complex measure doubles the
latter, matching the calibration in the frozen statement. -/

@[expose] public noncomputable section
set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Set Real
open scoped Classical ENNReal Topology

namespace TruthMines.Results.GL4BeyondEndoscopy

private theorem exp_one_gt_one4 : (1 : ℝ) < Real.exp 1 := by
  simpa only [Real.exp_zero] using (Real.exp_lt_exp.mpr (show (0 : ℝ) < 1 by norm_num))

/-- Exact one-dimensional real-unit Haar shell in entry Lebesgue. -/
theorem realUnitShell_integral4 :
    (∫ x : ℝ in {x | |x| ∈ Icc (1 : ℝ) (Real.exp 1)}, |x|⁻¹) = 2 := by
  let e := Real.exp 1
  have he : 1 ≤ e := exp_one_gt_one4.le
  have hS : {x : ℝ | |x| ∈ Icc (1 : ℝ) e} = Icc (-e) (-1) ∪ Icc 1 e := by
    ext x
    by_cases hx : 0 ≤ x
    · rw [Set.mem_ofPred_eq,abs_of_nonneg hx]
      simp only [Set.mem_union,Set.mem_Icc]
      constructor <;> intro h
      · exact Or.inr h
      · rcases h with h|h
        · linarith [h.2]
        · exact h
    · rw [Set.mem_ofPred_eq,abs_of_neg (lt_of_not_ge hx)]
      simp only [Set.mem_union,Set.mem_Icc]
      constructor <;> intro h
      · exact Or.inl ⟨by linarith [h.2],by linarith [h.1]⟩
      · rcases h with h|h
        · exact ⟨by linarith [h.2],by linarith [h.1]⟩
        · linarith [h.1]
  have hpos : IntegrableOn (fun x : ℝ => |x|⁻¹) (Icc 1 e) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    apply continuous_abs.continuousOn.inv₀
    intro x hx
    exact abs_ne_zero.mpr (by linarith [hx.1])
  have hneg : IntegrableOn (fun x : ℝ => |x|⁻¹) (Icc (-e) (-1)) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    apply continuous_abs.continuousOn.inv₀
    intro x hx
    exact abs_ne_zero.mpr (by linarith [hx.2])
  have hd : Disjoint (Icc (-e) (-1)) (Icc 1 e) := by
    rw [Set.disjoint_left]
    intro x hx hy
    linarith [hx.2,hy.1]
  have hp : (∫ x : ℝ in Icc 1 e, |x|⁻¹) = 1 := by
    calc
      _ = ∫ x : ℝ in Icc 1 e, x⁻¹ := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro x hx
        change |x|⁻¹ = x⁻¹
        rw [abs_of_nonneg (by linarith [hx.1])]
      _ = ∫ x : ℝ in 1..e, x⁻¹ := by rw [integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le he]
      _ = 1 := by
        rw [integral_inv (by
          rw [uIcc_of_le he]
          simp),div_one]
        exact Real.log_exp 1
  have hn : (∫ x : ℝ in Icc (-e) (-1), |x|⁻¹) = 1 := by
    have he' : -e ≤ -1 := neg_le_neg he
    calc
      _ = ∫ x : ℝ in (-e)..(-1), |x|⁻¹ := by rw [integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le he']
      _ = ∫ x : ℝ in 1..e, |x|⁻¹ := by
        have h := intervalIntegral.integral_comp_neg (a := (1 : ℝ)) (b := e) (fun x : ℝ => |x|⁻¹)
        simpa using h.symm
      _ = 1 := by rw [intervalIntegral.integral_of_le he,← integral_Icc_eq_integral_Ioc,hp]
  rw [hS,setIntegral_union hd measurableSet_Icc hneg hpos,hn,hp]
  norm_num

/-- Ordinary complex Lebesgue shell with inverse squared norm (before the
doubling of the self-dual complex additive Haar). -/
theorem complexUnitShell_integral4 :
    (∫ z : ℂ in {z | ‖z‖^2 ∈ Icc (1 : ℝ) (Real.exp 1)}, (‖z‖^2)⁻¹) = Real.pi := by
  let R := Real.exp (1/2 : ℝ)
  have hR : 1 < R := by
    simpa only [Real.exp_zero,R] using (Real.exp_lt_exp.mpr (show (0 : ℝ) < 1/2 by norm_num))
  have hR2 : R^2 = Real.exp 1 := by
    rw [pow_two,← Real.exp_add]
    norm_num
  let S : Set ℂ := {z | ‖z‖^2 ∈ Icc (1 : ℝ) (Real.exp 1)}
  let B : Set ℝ := Icc 1 R
  have hS : MeasurableSet S := measurableSet_Icc.preimage (continuous_norm.pow 2).measurable
  have hB : MeasurableSet B := measurableSet_Icc
  let A := Ioo (-Real.pi) Real.pi
  let f (z : ℂ) := S.indicator (fun w => (‖w‖^2)⁻¹) z
  change (∫ z in S, (‖z‖^2)⁻¹) = _
  rw [← integral_indicator hS]
  change (∫ z, f z) = _
  rw [← Complex.integral_comp_polarCoord_symm,polarCoord_target]
  have hpt (p : ℝ × ℝ) (hp : p ∈ Ioi (0 : ℝ) ×ˢ A) :
      p.1 • f (Complex.polarCoord.symm p) = B.indicator (fun r => r⁻¹) p.1 * 1 := by
    have hr : 0 < p.1 := hp.1
    have he : Complex.polarCoord.symm p ∈ S ↔ p.1 ∈ B := by
      change ‖Complex.polarCoord.symm p‖^2 ∈ Icc 1 (Real.exp 1) ↔ p.1 ∈ Icc 1 R
      rw [Complex.norm_polarCoord_symm,abs_of_pos hr,← hR2]
      simp only [Set.mem_Icc]
      constructor <;> intro h
      · constructor <;> nlinarith [h.1,h.2,hr,hR]
      · constructor <;> nlinarith [h.1,h.2,hr,hR]
    by_cases hb : p.1 ∈ B
    · rw [mul_one,Set.indicator_of_mem hb,show f (Complex.polarCoord.symm p) = _ from
        Set.indicator_of_mem (he.mpr hb) _,Complex.norm_polarCoord_symm,abs_of_pos hr,smul_eq_mul]
      field_simp [hr.ne']
    · rw [Set.indicator_of_notMem hb,show f (Complex.polarCoord.symm p) = 0 from
        Set.indicator_of_notMem (mt he.mp hb) _,smul_zero,zero_mul]
  rw [show Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi = Ioi 0 ×ˢ A from rfl]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hpt,
    volume_eq_prod,setIntegral_prod_mul (B.indicator (fun r => r⁻¹)) (fun _ : ℝ => (1 : ℝ))
      (Ioi 0) A,setIntegral_indicator hB,
    Set.inter_eq_right.mpr (show B ⊆ Ioi 0 from fun r hr => zero_lt_one.trans_le hr.1)]
  have hi : (∫ r : ℝ in B, r⁻¹) = 1/2 := by
    change (∫ r : ℝ in Icc 1 R, r⁻¹) = _
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hR.le,
      integral_inv (by rw [uIcc_of_le hR.le]; simp),div_one]
    exact Real.log_exp _
  rw [hi,integral_const,measureReal_restrict_apply MeasurableSet.univ,Set.univ_inter,
    volume_real_Ioo_of_le (by linarith [Real.pi_pos]),smul_eq_mul,mul_one]
  ring

end TruthMines.Results.GL4BeyondEndoscopy
