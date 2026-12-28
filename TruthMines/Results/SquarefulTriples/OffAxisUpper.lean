module

public import TruthMines.Results.SquarefulTriples.OffAxisVariation

/-!
# An upper bound for variation away from the axes
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples

variable {σ ε : ℝ}

open scoped Classical in
def offError (σ B : ℝ) (f : Form) := if f.OffAxis then error σ B f else 0

lemma offError_nonneg (σ B : ℝ) (f : Form) : 0 ≤ offError σ B f := by
  unfold offError
  split
  · exact error_nonneg _ _ _
  · exact le_rfl

theorem off_upper (hσ : 0 ≤ σ) (hs : σ < 1/2) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B → Summable (offError σ B) ∧
      (∑' f, offError σ B f) ≤ C * B^(1/3+σ/3+ε) := by
  classical
  obtain ⟨C,hC,h⟩ := off_axis_variation hσ hs hε
  refine ⟨C,hC,?_⟩
  intro B hB
  have hh (S : Finset Form) : ∑ f ∈ S, offError σ B f ≤ C * B^(1/3+σ/3+ε) := by
    simp only [offError,← sum_filter]
    exact h B hB _ (fun _ hf => (mem_filter.mp hf).2)
  exact ⟨summable_of_sum_le (offError_nonneg σ B) hh,
    Real.tsum_le_of_sum_le (offError_nonneg σ B) hh⟩

end SquarefulTriples
