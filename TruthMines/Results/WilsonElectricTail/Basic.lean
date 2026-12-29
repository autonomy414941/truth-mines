module

public import TruthMines.Results.WilsonElectricTail.Statement.Group
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.UnitaryDual

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

theorem cInt {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] {f : X → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

@[fun_prop] theorem cχ (n : ℕ) : Continuous (χ n) :=
  (Polynomial.Chebyshev.U ℝ (n : ℤ)).continuous.comp continuous_halfTrace

@[fun_prop] theorem cW (b : ℝ) : Continuous (W b) :=
  (continuous_const.mul (continuous_const.sub continuous_halfTrace)).rexp

theorem half_inv (x : G) : halfTrace x⁻¹ = halfTrace x := by
  unfold halfTrace
  rw [re_trace_sun_inv]

theorem half_swap (x y : G) : halfTrace (x*y) = halfTrace (y*x) := by
  change (x.val * y.val).trace.re / 2 = (y.val * x.val).trace.re / 2
  rw [Matrix.trace_mul_comm]

theorem χ_inv (n : ℕ) (x : G) : χ n x⁻¹ = χ n x := by
  unfold χ spinCharacter
  rw [half_inv]

theorem χ_swap (n : ℕ) (x y : G) : χ n (x*y) = χ n (y*x) := by
  unfold χ spinCharacter
  rw [half_swap]

theorem χ_symm (n : ℕ) (x y : G) : χ n (x*y⁻¹) = χ n (y*x⁻¹) := by
  rw [← χ_inv, mul_inv_rev, inv_inv]

theorem χ_id (n : ℕ) : χ n 1 = (n : ℝ)+1 := by
  have h : halfTrace 1 = 1 := by
    norm_num [halfTrace, Matrix.trace, Fin.sum_univ_two]
  unfold χ spinCharacter
  rw [h, Polynomial.Chebyshev.U_eval_one]
  push_cast
  rfl

theorem W_inv (b : ℝ) (x : G) : W b x⁻¹ = W b x := by
  unfold W wilsonPlaquetteKernel
  rw [half_inv]

theorem W_swap (b : ℝ) (x y : G) : W b (x*y) = W b (y*x) := by
  unfold W wilsonPlaquetteKernel
  rw [half_swap]

theorem W_symm (b : ℝ) (x y : G) : W b (x*y⁻¹) = W b (y*x⁻¹) := by
  rw [← W_inv, mul_inv_rev, inv_inv]

theorem W_pos (b : ℝ) (x : G) : 0 < W b x := Real.exp_pos _

theorem half_bound (x : G) : |halfTrace x| ≤ 1 := by
  have h := abs_spinCharacter_le 1 x
  rw [spinCharacter_one] at h
  unfold halfTrace
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num at h
  linarith

theorem W_le {b : ℝ} (hb : 0 ≤ b) (x : G) : W b x ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb)
    (sub_nonneg.mpr (abs_le.mp (half_bound x)).2))

theorem W_ge {b : ℝ} (hb : 0 ≤ b) (x : G) : Real.exp (-2*b) ≤ W b x := by
  apply Real.exp_le_exp.mpr
  have h := (abs_le.mp (half_bound x)).1
  nlinarith

end TruthMines.Results.WilsonElectricTail
