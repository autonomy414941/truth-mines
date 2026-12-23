module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation.Minimal

/-!
# Uniqueness of the marked cyclic Euclidean realization

The orbit Gram identity gives a unitary on the entire ambient space.
Minimality then identifies the future subspaces, not just the groups.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation

open scoped NNReal Topology

namespace Realization

variable {H E E' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [CompleteSpace E']
    {C : ℝ≥0 → H →L[ℂ] H} (D : Realization C E) (D' : Realization C E')

private theorem preserves_future (W : E ≃ₗᵢ[ℂ] E')
    (h : ∀ (t : ℝ) (x : H), W (D.vector t x) = D'.vector t x) (v : E)
    (hv : v ∈ D.space.positive) : W v ∈ D'.space.positive := by
  let K := D'.space.positive.comap W.toLinearEquiv.toLinearMap
  have hK : IsClosed (K : Set E) := D'.futureClosed.preimage W.continuous
  have hle : D.space.positive ≤ K := by
    rw [D.minimal]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hK
    rintro _ ⟨t, ht, x, rfl⟩
    change W (D.vector t x) ∈ D'.space.positive
    rw [h]
    exact D'.vector_mem ht x
  exact hle hv

private theorem equivalent_of_vector (W : E ≃ₗᵢ[ℂ] E')
    (h : ∀ (t : ℝ) (x : H), W (D.vector t x) = D'.vector t x) :
    Equivalent D D' W := by
  refine ⟨fun x => ?_, fun t => ?_, ?_, fun x => ?_⟩
  · simpa only [vector_zero] using h 0 x
  · have he : (D.flow.action t).trans W = W.trans (D'.flow.action t) := by
      apply D.total.ext
      rintro ⟨s, y⟩
      change W (D.flow.action t (D.vector s y)) = D'.flow.action t (W (D.vector s y))
      rw [← D.vector_add, h, h, D'.vector_add]
    intro v
    exact DFunLike.congr_fun he v
  · have he : D.space.reflection.trans W = W.trans D'.space.reflection := by
      apply D.total.ext
      rintro ⟨s, y⟩
      change W (D.space.reflection (D.vector s y)) = D'.space.reflection (W (D.vector s y))
      rw [D.reverse, h, h, D'.reverse]
    intro v
    exact DFunLike.congr_fun he v
  · refine ⟨fun hx => ?_, D.preserves_future D' W h x⟩
    have hi : ∀ t y, W.symm (D'.vector t y) = D.vector t y :=
      fun t y => by rw [← h, W.symm_apply_apply]
    simpa only [W.symm_apply_apply] using D'.preserves_future D W.symm hi (W x) hx

/-- Neeb–Ólafsson, Proposition 4.1, uniqueness. Even the intertwining
unitary is unique when the given Hilbert space marks the two slices. -/
theorem unique_equivalence : ∃! W : E ≃ₗᵢ[ℂ] E', Equivalent D D' W := by
  obtain ⟨W, h⟩ := D.total.unitary D'.total (by intros; rw [gram, gram])
  refine ⟨W, D.equivalent_of_vector D' W (fun t x => h (t,x)), ?_⟩
  intro V hv
  apply D.total.ext
  rintro ⟨s,y⟩
  rw [h]
  change V (D.flow.action s (D.slice y)) = D'.flow.action s (D'.slice y)
  rw [hv.2.1, hv.1]

end Realization

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation
