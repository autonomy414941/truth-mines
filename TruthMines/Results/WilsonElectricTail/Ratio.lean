module

public import TruthMines.Results.WilsonElectricTail.Assembly

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
  {K : X → X → ℝ} {F : Frame X} {b R : ℝ}

def lowerSize (b : ℝ) (n : ℕ) :=
  Real.exp (-70*b - b^2/4) * ((b^n / n.factorial) / ((n : ℝ)+1)^7)^2

theorem lower_eq (b : ℝ) (n : ℕ) :
    lowerSize b n = Real.exp (-2*b) * (Real.exp (-60*b) * pledge b n ^ 2) := by
  unfold lowerSize pledge
  rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc (Real.exp (-60*b)), ← Real.exp_add,
    ← mul_assoc, ← Real.exp_add]
  push_cast
  congr 2
  ring

/-- Uniform finite-volume cutoff bounds for any reflection-positive exterior.
All constants are independent of its total mass. -/
theorem compare (hb : 0 < b) (hR : 1 ≤ R)
    (h : RP K) (hp : ∀ l r, 0 < K l r) (hf : Regular F) (n : ℕ) :
    let Z := assemble μ K (ordinary b F)
    let p := assemble μ K (inserted b n F) / Z
    0 < Z ∧ lowerSize b n ≤ p ∧ p ≤ Real.exp (72*b) * upperSize b R n := by
  obtain ⟨hlo,hup⟩ := normal_comparison μ hb.le h hp hf
  have hZ := (mul_pos (Real.exp_pos _) (base_pos μ h hp)).trans_le hlo
  refine ⟨hZ,(le_div_iff₀ hZ).mpr ?_,(div_le_iff₀ hZ).mpr ?_⟩
  · apply le_trans (mul_le_mul_of_nonneg_left hup (by unfold lowerSize; positivity))
    rw [lower_eq, mul_assoc, mul_assoc]
    apply le_trans _ (peel μ hb.le h hf n)
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rw [← mul_assoc]
    exact assemble_low μ h hp (hf.trim _ _) fun l r => local_lower hb _ l r n
  · apply le_trans (assemble_high μ h hp (hf.split b n)
      (a := upperSize b R n) fun l r => (le_abs_self _).trans (local_upper hb hR F l r n))
    have hu : 0 ≤ Real.exp (72*b) * upperSize b R n := by unfold upperSize; positivity
    apply le_trans _ (mul_le_mul_of_nonneg_left hlo hu)
    rw [mul_assoc, mul_left_comm (upperSize _ _ _), ← mul_assoc, ← Real.exp_add,
      show 72*b + -72*b = 0 by ring, Real.exp_zero, one_mul]

end TruthMines.Results.WilsonElectricTail
