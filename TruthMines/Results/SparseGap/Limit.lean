module

public import TruthMines.Results.SparseGap.FrequencyZeros

/-!
# Removing the regularization

Mathlib supplies integrability of the logarithm on the circle. There are
only finitely many exceptional angles in a period, so dominated convergence
identifies the limiting mean.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseGap

open Polynomial Finset Real MeasureTheory Filter Core.NumberTheory.MahlerMeasure.LogKernel
open scoped Topology

private lemma almost_ne {P : ℂ[X]} (hp : P ≠ 0) :
    ∀ᵐ t : ℝ ∂volume, t ∈ Set.uIoc 0 (2*π) → P.eval (turn t) ≠ 0 := by
  classical
  obtain ⟨s,_,_,hs⟩ := finite_zeros hp
  have he : ∀ᵐ t : ℝ ∂volume, t ∉ insert (2*π) s := by
    rw [ae_iff]
    simp only [not_not]
    exact (insert (2*π) s).finite_toSet.measure_zero volume
  filter_upwards [he] with t ht
  rw [Set.uIoc_of_le (by positivity)]
  intro h he
  obtain ⟨h0,h1⟩ := not_or.mp (mt mem_insert.mpr ht)
  exact h1 (hs t ⟨h.1,lt_of_le_of_ne h.2 h0⟩ he)

private lemma smooth_dom {f : ℝ → ℂ} {t : ℝ} (hf : f t ≠ 0)
    {r : ℝ} (hr : r ≤ 1) (hr' : 0 ≤ r) :
    ‖smooth r f t‖ ≤ |smooth 1 f t| + |2*log ‖f t‖| := by
  have h0 : 0 < ‖f t‖^2 := pow_pos (norm_pos_iff.mpr hf) _
  have hlo : 2*log ‖f t‖ ≤ smooth r f t := by
    simpa [log_pow,smooth] using log_le_log h0 (le_add_of_nonneg_left (sq_nonneg r))
  have hhi : smooth r f t ≤ smooth 1 f t :=
    log_le_log (h0.trans_le (le_add_of_nonneg_left (sq_nonneg r)))
      (add_le_add (pow_le_pow_left₀ hr' hr 2) le_rfl)
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith [le_abs_self (smooth 1 f t), neg_le_abs (2*log ‖f t‖),
    abs_nonneg (smooth 1 f t),abs_nonneg (2*log ‖f t‖)]

theorem smooth_limit {P : ℂ[X]} (hp : P ≠ 0) {f : ℝ → ℂ}
    (hf : ∀ t, f t = P.eval (turn t)) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hr' : ∀ n, r n ≤ 1) (hlim : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n ↦ avg (smooth (r n) f)) atTop (𝓝 (2*log P.mahlerMeasure)) := by
  have hc : Continuous f := by
    rw [funext hf]
    exact P.continuous.comp turn_cont
  have hi : IntervalIntegrable (fun t ↦ log ‖f t‖) volume 0 (2*π) := by
    simp_rw [hf, ← circle_turn]
    exact intervalIntegrable_mahlerMeasure P
  have hh : avg (fun t ↦ log ‖f t‖) = log P.mahlerMeasure := by
    rw [← logMahlerMeasure_eq_log_MahlerMeasure,logMahlerMeasure_def,avg,circleAverage,
      smul_eq_mul]
    simp_rw [hf,circle_turn]
  rw [← hh, ← avg_mul]
  have hne : ∀ᵐ t : ℝ ∂volume, t ∈ Set.uIoc 0 (2*π) → f t ≠ 0 := by
    simp_rw [hf]
    exact almost_ne hp
  let bound := fun t ↦ |smooth 1 f t| + |2 * log ‖f t‖|
  have hb : IntervalIntegrable bound volume 0 (2*π) :=
    ((smooth_cont one_pos hc).intervalIntegrable _ _).abs.add (hi.const_mul 2).abs
  apply Tendsto.const_mul
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall fun n ↦ (smooth_cont (hr n) hc).aestronglyMeasurable) ?_ hb ?_
  · refine Eventually.of_forall fun n ↦ ?_
    filter_upwards [hne] with t ht hmem
    exact smooth_dom (ht hmem) (hr' n) (hr n).le
  · filter_upwards [hne] with t ht hmem
    have hu : 0 < ‖f t‖ ^ 2 := pow_pos (norm_pos_iff.mpr (ht hmem)) _
    have hl := ((hlim.pow 2).add_const (‖f t‖^2)).log (by simp [hu.ne'])
    simpa [smooth,log_pow] using hl

end TruthMines.Results.SparseGap
