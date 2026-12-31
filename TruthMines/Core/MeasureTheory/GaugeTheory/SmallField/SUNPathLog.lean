/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.Order.IntermediateValue
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten
public import TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.UnitaryLog

/-!
# The trace of the logarithm along a small special-unitary path

The trace need not vanish on every point of a fixed operator-norm
ball in every rank. It does vanish on any continuous path from the
identity that remains in the cut-free unitary ball.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open Set Matrix selfAdjoint
open scoped Matrix.Norms.L2Operator Real Matrix BigOperators

private theorem det_unitaryExp_eq_exp_trace {N : ℕ}
    {B : Matrix (Fin N) (Fin N) ℂ} (hB : B.IsHermitian) (t : ℝ) :
    (TruthMines.Core.LinearAlgebra.unitaryExp B t).det = Complex.exp ((t : ℂ) * Complex.I * B.trace) := by
  let U : Matrix (Fin N) (Fin N) ℂ := (hB.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
  let z : ℂ := (t : ℂ) * Complex.I
  have hUUh : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hB.eigenvectorUnitary.2
  have hsmul : t • (Complex.I • B) = z • B := by
    ext i j
    simp [z, Complex.real_smul, mul_assoc]
  have hsum : (∑ k : Fin N, (hB.eigenvalues k : ℂ)) = B.trace := by
    simpa using hB.trace_eq_sum_eigenvalues.symm
  unfold TruthMines.Core.LinearAlgebra.unitaryExp
  rw [hsmul, TruthMines.Core.LinearAlgebra.exp_smul_isHermitian_eq_conj_diagonal hB z,
    Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUUh,
    Matrix.det_one, one_mul, Matrix.det_diagonal, ← Complex.exp_sum, ← Finset.mul_sum, hsum]

private theorem continuous_periodic_trace_eq_zero {f : ℝ → ℝ} (h0 : f 0 = 0)
    (hc : ContinuousOn f (Set.Icc 0 1))
    (hZ : ∀ t ∈ Set.Icc 0 1, ∃ n : ℤ, f t = (n : ℝ) * (2 * π)) : f 1 = 0 := by
  by_contra hnz
  let r := min |f 1| π
  have hr : 0 < r := lt_min (abs_pos.mpr hnz) Real.pi_pos
  have hrπ : r ≤ π := min_le_right _ _
  have hm : r ∈ Set.Icc |f 0| |f 1| := by
    refine ⟨?_, min_le_left _ _⟩
    simpa [h0] using hr.le
  obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hc.abs hm
  change |f t| = r at ht'
  obtain ⟨k, hk⟩ := hZ t ht
  have hval : r = |(k : ℝ)| * (2 * π) := by
    rw [← ht', hk, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
  have hk₀ : k ≠ 0 := by
    intro hk₀
    simp [hk₀] at hval
    linarith
  have hk₁ : 1 ≤ |(k : ℝ)| := by
    rcases (show 1 ≤ k ∨ k ≤ -1 by omega) with hp | hn
    · exact (by exact_mod_cast hp : (1 : ℝ) ≤ (k : ℝ)).trans (le_abs_self _)
    · have hnr : (k : ℝ) ≤ -1 := by exact_mod_cast hn
      linarith [neg_le_abs (k : ℝ)]
  have hbig := mul_le_mul_of_nonneg_right hk₁ (by positivity : 0 ≤ 2 * π)
  linarith [Real.pi_pos]

/-- Tracelessness of the standard principal matrix logarithm for an
actual special-unitary path, with a pointwise operator-norm condition
that keeps the spectrum away from the branch cut. -/
theorem trace_cfc_log_eq_zero_of_sun_path {N : ℕ} (V : ℝ → SUN N)
    (h0 : V 0 = 1) (hV : ContinuousOn V (Set.Icc 0 1))
    (hrad : ∀ t ∈ Set.Icc 0 1, ‖(V t).1 - 1‖ < 2) :
    (cfc Complex.log (V 1).1).trace = 0 := by
  let M := Matrix (Fin N) (Fin N) ℂ
  let U (t : ℝ) : unitary M := ⟨(V t).1, (Matrix.mem_specialUnitaryGroup_iff.mp (V t).2).1⟩
  let H (t : ℝ) : selfAdjoint M := Unitary.argSelfAdjoint (U t)
  let f (t : ℝ) : ℝ := ((H t : M).trace).re
  have hUc : ContinuousOn U (Set.Icc 0 1) := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    change ContinuousOn (fun t => (V t : M)) (Set.Icc (0 : ℝ) 1)
    exact continuous_subtype_val.comp_continuousOn hV
  have hmaps : MapsTo U (Set.Icc 0 1) (Metric.ball (1 : unitary M) 2) := by
    intro t ht
    change dist ((V t : M)) (1 : M) < 2
    rw [dist_eq_norm]
    exact hrad t ht
  have hHc : ContinuousOn H (Set.Icc 0 1) :=
    Unitary.continuousOn_argSelfAdjoint.comp hUc hmaps
  have htrc : Continuous (fun X : M => X.trace) := by
    exact continuous_finsetSum _ (fun j _ => (continuous_apply j).comp (continuous_apply j))
  have hc : ContinuousOn f (Set.Icc 0 1) :=
    Complex.continuous_re.comp_continuousOn <|
      htrc.comp_continuousOn (continuous_subtype_val.comp_continuousOn hHc)
  have hU0 : U 0 = 1 := by
    apply Subtype.ext
    simp [U, h0]
  have hf0 : f 0 = 0 := by simp [f, H, hU0]
  have hrealTrace (t : ℝ) : (H t : M).trace = (f t : ℂ) := by
    have he : (H t : M)ᴴ = (H t : M) := (H t).2
    have hI := congrArg (fun T : M => T.trace.im) he
    simp [Matrix.trace_conjTranspose] at hI
    exact Complex.ext (by simp [f]) (by simp; linarith)
  have hperiod (t : ℝ) (ht : t ∈ Set.Icc 0 1) : ∃ n : ℤ, f t = (n : ℝ) * (2 * π) := by
    have he := congrArg (fun v : unitary M => (v : M))
      (expUnitary_argSelfAdjoint (u := U t) (hrad t ht))
    have hExp : TruthMines.Core.LinearAlgebra.unitaryExp (H t : M) 1 = (V t).1 := by
      simpa only [H, U, selfAdjoint.expUnitary_coe, TruthMines.Core.LinearAlgebra.unitaryExp, one_smul] using he
    have h := det_unitaryExp_eq_exp_trace (B := (H t : M)) (H t).2 1
    rw [hExp, hrealTrace] at h
    have hdet : (V t).1.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp (V t).2).2
    rw [hdet] at h
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h.symm
    have hi := congrArg Complex.im hk
    have hf : f t = (k : ℝ) * (2 * π) := by
      simpa [Complex.mul_im, Complex.mul_re] using hi
    exact ⟨k, hf⟩
  have hf1 := continuous_periodic_trace_eq_zero hf0 hc hperiod
  change (cfc Complex.log (U 1 : M)).trace = 0
  rw [cfc_log_eq_arg_smul (U 1) (hrad 1 (by norm_num)), Matrix.trace_smul]
  change Complex.I • (H 1 : M).trace = 0
  rw [hrealTrace 1, hf1]
  simp

end TruthMines.Core.MeasureTheory.GaugeTheory
