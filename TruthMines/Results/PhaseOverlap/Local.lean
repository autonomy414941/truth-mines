module

public import TruthMines.Results.PhaseOverlap.Windows

/-!
# Testing a common submeasure on a compact set

The moving windows control mass even on exceptional sets for Lebesgue
differentiation. The error on the inner neighbourhood is bounded by the
square root of its length times the L² norm of the windows.
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped ENNReal

noncomputable section

namespace TruthMines.PhaseOverlap

def average (α : Measure ℝ) (b t : ℝ) := α (closedBall t b) / width b

lemma measurable_average (α : Measure ℝ) [SFinite α] (b : ℝ) :
    Measurable (average α b) := (measurable_mass α b).div_const _

private lemma average_formula (α : Measure ℝ) [SFinite α] (U : Set ℝ)
    {b : ℝ} (hb : 0 < b) :
    (∫⁻ t in U, average α b t) =
      ∫⁻ x, (volume.restrict U) (closedBall x b) / width b ∂α := by
  let T := {p : ℝ × ℝ | dist p.2 p.1 ≤ b}
  have ht : MeasurableSet T :=
    measurableSet_le (measurable_snd.dist measurable_fst) measurable_const
  have he : (∫⁻ t in U, α (closedBall t b)) =
      ∫⁻ x, (volume.restrict U) (closedBall x b) ∂α := by
    change (∫⁻ t in U, α (Prod.mk t ⁻¹' T)) = _
    rw [← Measure.prod_apply ht, Measure.prod_apply_symm ht]
    congr 1
    ext x
    congr 1
    ext t
    change dist x t ≤ b ↔ dist t x ≤ b
    rw [dist_comm]
  have hc : (width b)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (width_pos hb).ne'
  simp_rw [average, div_eq_mul_inv, lintegral_mul_const' _ _ hc, he]

private lemma lower (α : Measure ℝ) [SFinite α] {K U : Set ℝ}
    (hk : MeasurableSet K) {b : ℝ} (hb : 0 < b) (hu : ∀ x ∈ K, closedBall x b ⊆ U) :
    α K ≤ ∫⁻ t in U, average α b t := by
  rw [average_formula α U hb, ← one_mul (α K), ← lintegral_indicator_const hk]
  apply lintegral_mono
  intro x
  dsimp only
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx, Measure.restrict_apply measurableSet_closedBall,
      inter_eq_left.mpr (hu x hx), Real.volume_closedBall]
    exact (ENNReal.div_self (width_pos hb).ne' (width_ne_top b)).symm.le
  rw [indicator_of_notMem hx]
  exact zero_le

private lemma upper (α : Measure ℝ) [SFinite α] {U V : Set ℝ}
    (hv : MeasurableSet V) {b : ℝ} (hb : 0 < b) (hu : ∀ t ∈ U, closedBall t b ⊆ V) :
    (∫⁻ t in U, average α b t) ≤ α V := by
  rw [average_formula α U hb, ← one_mul (α V), ← lintegral_indicator_const hv]
  apply lintegral_mono
  intro x
  dsimp only
  rw [Measure.restrict_apply measurableSet_closedBall]
  by_cases hx : x ∈ V
  · rw [indicator_of_mem hx, ENNReal.div_le_iff (width_pos hb).ne' (width_ne_top b), one_mul]
    exact (measure_mono inter_subset_left).trans (Real.volume_closedBall x b).le
  have h : closedBall x b ∩ U = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    exact fun t ht => hx (hu t ht.2 (mem_closedBall_comm.mp ht.1))
  rw [h, measure_empty, ENNReal.zero_div]
  exact zero_le

variable {α β σ ρ : Measure ℝ}

lemma average_le (hα : ρ ≤ α) (hβ : ρ ≤ β) (σ : Measure ℝ) (b t : ℝ) :
    average ρ b t ≤ average σ b t + window α β σ b t := by
  simp only [window, average, excess, div_eq_mul_inv, ← add_mul]
  exact mul_le_mul_left ((le_min (hα _) (hβ _)).trans le_add_tsub) _

variable [IsFiniteMeasure α] [IsFiniteMeasure β] [IsFiniteMeasure ρ]

lemma local_sq_le (hα : ρ ≤ α) (hβ : ρ ≤ β) (σ : Measure ℝ) [IsFiniteMeasure σ]
    {K U V : Set ℝ} (hk : MeasurableSet K) (hv : MeasurableSet V)
    {b : ℝ} (hb : 0 < b) (hu : ∀ x ∈ K, closedBall x b ⊆ U)
    (huv : ∀ t ∈ U, closedBall t b ⊆ V) :
    (ρ K - σ V) ^ 2 ≤ volume U * ∫⁻ t, window α β σ b t ^ 2 := by
  have h := (lower ρ hk hb hu).trans (lintegral_mono (average_le hα hβ σ b))
  rw [lintegral_add_left (measurable_average σ b), add_comm] at h
  have he : ρ K - σ V ≤ ∫⁻ t in U, window α β σ b t :=
    tsub_le_iff_right.mpr (h.trans (add_le_add_right (upper σ hv hb huv) _))
  refine (pow_le_pow_left₀ (by exact zero_le) he 2).trans ?_
  refine (integral_sq_le (volume.restrict U) _ (measurable_window α β σ b)).trans ?_
  rw [Measure.restrict_apply_univ]
  exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _

end TruthMines.PhaseOverlap
