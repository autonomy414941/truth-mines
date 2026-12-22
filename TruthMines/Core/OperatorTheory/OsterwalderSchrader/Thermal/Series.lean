module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Data

/-!
# Cauchy–Schwarz and selection of a thermal mode
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

open scoped InnerProductSpace
open Filter Topology

variable {ι : Type*}

/-- Removing a designated mode from a trace series. -/
theorem hasSum_except {E : Type*} [NormedAddCommGroup E] {f : ι → E} {a : E}
    [DecidableEq ι] (h : HasSum f a) (j : ι) :
    HasSum (fun i => if i = j then 0 else f i) (a - f j) := by
  refine (h.sub (hasSum_ite_eq j (f j))).congr_fun ?_
  intro i
  by_cases hi : i = j <;> simp [hi]

theorem term_le_sum {f : ι → ℝ} {a : ℝ} (h : HasSum f a)
    (hf : ∀ i, 0 ≤ f i) (j : ι) : f j ≤ a := by
  classical
  exact sub_nonneg.mp ((hasSum_except h j).nonneg fun i => by
    split
    · exact le_rfl
    · exact hf _)

/-- Cauchy–Schwarz for a trace dominated by two nonnegative diagonal sums. -/
theorem squared_trace_le {E : Type*} [NormedAddCommGroup E] {f : ι → E} {a : E}
    {g h : ι → ℝ} {b c : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) (hh : HasSum h c)
    (hgn : ∀ i, 0 ≤ g i) (hhn : ∀ i, 0 ≤ h i)
    (hterm : ∀ i, ‖f i‖ ^ 2 ≤ g i * h i) :
    ‖a‖ ^ 2 ≤ b * c := by
  have hb := hg.nonneg hgn
  have hc := hh.nonneg hhn
  apply (Real.le_sqrt (norm_nonneg a) (mul_nonneg hb hc)).mp
  change Tendsto (fun s : Finset ι => ∑ i ∈ s, f i) atTop (𝓝 a) at hf
  apply le_of_tendsto hf.norm
  refine Eventually.of_forall fun s => ?_
  calc
    _ ≤ ∑ i ∈ s, ‖f i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, Real.sqrt (g i) * Real.sqrt (h i) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Real.sqrt_mul (hgn i)]
      exact Real.le_sqrt_of_sq_le (hterm i)
    _ ≤ Real.sqrt (∑ i ∈ s, g i) * Real.sqrt (∑ i ∈ s, h i) :=
      Real.sum_sqrt_mul_sqrt_le s hgn hhn
    _ ≤ Real.sqrt (b * c) := by
      rw [Real.sqrt_mul hb]
      apply mul_le_mul _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      · apply Real.sqrt_le_sqrt
        exact (hg.summable.sum_le_tsum s (fun i _ => hgn i)).trans_eq hg.tsum_eq
      · apply Real.sqrt_le_sqrt
        exact (hh.summable.sum_le_tsum s (fun i _ => hhn i)).trans_eq hh.tsum_eq

/-- A moment-biased mean is bounded by some member of its support. -/
theorem exists_mode_of_sq_sum {p : ι → ℝ} {z z₂ : ℝ}
    (h : HasSum p z) (h₂ : HasSum (fun i => p i ^ 2) z₂)
    (hn : ∀ i, 0 ≤ p i) (hz : 0 < z) (hz₂ : 0 < z₂) :
    ∃ i, 0 < p i ∧ z₂ ≤ p i * z := by
  obtain ⟨j, hj⟩ : ∃ i, 0 < p i := by
    by_contra! hzero
    exact hz.not_ge (hasSum_le hzero h hasSum_zero)
  by_contra! hbad
  have hr : ∀ i, p i * z < z₂ := by
    intro i
    rcases (hn i).eq_or_lt with hi|hi
    · simpa [← hi] using hz₂
    exact hbad i hi
  have hm := h₂.mul_right z
  have hu := h.mul_right z₂
  have strict := hm.summable.tsum_lt_tsum (g := fun i => p i * z₂)
    (fun i => by
      change p i ^ 2 * z ≤ p i * z₂
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hr i).le (hn i))
    (i := j) (by
      change p j ^ 2 * z < p j * z₂
      rw [sq, mul_assoc]
      exact mul_lt_mul_of_pos_left (hr j) hj) hu.summable
  rw [hm.tsum_eq, hu.tsum_eq, mul_comm] at strict
  exact lt_irrefl _ strict

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

