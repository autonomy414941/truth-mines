module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation.Realization
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Minimality of the Euclidean future

A future vector orthogonal to all nonnegative translates of the time-zero
slice is null in the physical space. It is therefore orthogonal also to
every negative translate. Cyclicity then forces it to vanish in the
ambient space. This is the argument of Neeb–Ólafsson, Proposition 3.17.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation

open scoped NNReal Topology

namespace Realization

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℝ≥0 → H →L[ℂ] H} (D : Realization C E)

private theorem null_of_orthogonal (v : D.space.positive)
    (hv : ∀ x : H, inner ℂ (D.slice x) v.val = 0) :
    D.space.q v = 0 := by
  obtain ⟨x, hx⟩ := D.physical.surjective (D.space.q v)
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  nth_rw 1 [← hx]
  rw [← D.quotient x (D.zero_mem x).1, ReflectionPositiveSpace.q, FormDomain.inner_quantize]
  change inner ℂ (D.space.reflection (D.slice x)) v.val = 0
  rw [(D.zero_mem x).2, hv]

private theorem vanishing (v : E) (hv : v ∈ D.space.positive)
    (ho : ∀ (t : ℝ), 0 ≤ t → ∀ x, inner ℂ (D.vector t x) v = 0) : v = 0 := by
  have hn : D.space.q ⟨v,hv⟩ = 0 :=
    D.null_of_orthogonal _ (fun x => by simpa only [D.vector_zero] using ho 0 le_rfl x)
  have hall (t : ℝ) (x : H) : inner ℂ (D.vector t x) v = 0 := by
    rcases le_total 0 t with h | h
    · exact ho t h x
    · have he : inner ℂ (D.space.q ⟨D.vector (-t) x, D.vector_mem (neg_nonneg.mpr h) x⟩)
          (D.space.q ⟨v,hv⟩) = 0 := by rw [hn, inner_zero_right]
      rw [ReflectionPositiveSpace.q, FormDomain.inner_quantize] at he
      change inner ℂ (D.space.reflection (D.vector (-t) x)) v = 0 at he
      rwa [D.reverse, neg_neg] at he
  apply D.total.dense.eq_zero_of_inner_right ℂ
  intro p
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_smul_left, hall,
    mul_zero, Finset.sum_const_zero]

/-- The future is forced by the slice and the Euclidean translations. -/
theorem minimal :
    D.space.positive = (Submodule.span ℂ {v : E | ∃ t : ℝ, 0 ≤ t ∧ ∃ x : H,
      D.vector t x = v}).topologicalClosure := by
  let K := Submodule.span ℂ {v : E | ∃ t : ℝ, 0 ≤ t ∧ ∃ x : H, D.vector t x = v}
  have hK : K.topologicalClosure ≤ D.space.positive := by
    refine K.topologicalClosure_minimal (Submodule.span_le.mpr ?_) D.futureClosed
    rintro _ ⟨t, ht, x, rfl⟩
    exact D.vector_mem ht x
  refine le_antisymm ?_ hK
  intro v hv
  have hp := K.topologicalClosure.starProjection_apply_mem v
  have hz : v - K.topologicalClosure.starProjection v = 0 := by
    refine D.vanishing _ (D.space.positive.sub_mem hv (hK hp)) fun t ht x => ?_
    exact (K.topologicalClosure.sub_starProjection_mem_orthogonal v)
      (D.vector t x) (K.le_topologicalClosure (Submodule.subset_span ⟨t,ht,x,rfl⟩))
  change v ∈ K.topologicalClosure
  rw [sub_eq_zero.mp hz]
  exact hp

end Realization

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation
