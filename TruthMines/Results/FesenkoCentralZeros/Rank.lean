module

public import TruthMines.Results.FesenkoCentralZeros.Archimedean
public import TruthMines.Results.FesenkoCentralZeros.Multiplicity

/-!
# A conductor bound for the analytic rank, without a zero-location hypothesis
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FesenkoCentralZeros

open Filter Finset
open scoped Classical Topology

open NumberField

theorem order_bound {K : Type*} [Field K] [NumberField K] {W : WeierstrassCurve K}
    {A : ℝ} {b : ℕ} {F : ℂ → ℂ}
    (hA : 0 < A) (hB : A ≤ 2^b) (hf : IsCompletion W A F) :
    ∃ m : ℕ, analyticOrderAt F 1 = ↑m ∧ m ≤ 2*b + 4*Module.finrank ℚ K := by
  have hn := interior_ne hA hf
  obtain ⟨m, hm, hu⟩ := strip_multiplicity hf.1 hf.2.2.2 hf.2.2.1 (edge hA hf) hn
  refine ⟨m, hm, (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp ?_⟩
  apply le_trans (le_of_mul_le_mul_left hu (norm_pos_iff.mpr hn))
  rw [pow_add, mul_comm 2 b, pow_mul (2 : ℝ) b 2]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA.le hB 2) (by positivity)

end TruthMines.Results.FesenkoCentralZeros
