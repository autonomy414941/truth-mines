module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation.Existence
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerTimeSemigroup

/-!
# Realizing the intrinsic Schwinger semigroup

The dilation realizes the original reflected polynomial correlations
at every time separation. It includes the normalized vacuum and uses
the same Euclidean reflection as its own quotient map. No spatial
rotation assumption is needed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation

open scoped NNReal Topology

open Schwinger

universe u

private theorem intrinsic_flow {L : Type u} {F : Family L} (h : ScalarOSTimeData F) :
    HermitianFlow (intrinsicT h.reflectedTimeData) where
  zero x := by rw [intrinsicT_zero]; rfl
  add s t x := by rw [intrinsicT_add]; rfl
  selfAdjoint := intrinsicT_isSelfAdjoint h.reflectedTimeData
  contractive t x := by
    simpa using (intrinsicT h.reflectedTimeData t).le_of_opNorm_le (intrinsicT_norm h.reflectedTimeData t) x
  continuous := intrinsicT_continuous h.reflectedTimeData

/-- A minimal Euclidean realization for the actual OS data, with all
ambient orbit Gram entries identified on the original test polynomials.
The time-zero space of the realization is the completed physical Hilbert
space of these data. A full Euclidean field measure is not asserted. -/
theorem schwinger_realization {L : Type u} {F : Family L} (h : ScalarOSTimeData F) :
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
      (_ : CompleteSpace E) (D : Realization (intrinsicT h.reflectedTimeData) E),
      (∀ (s t : ℝ) (p q : TestPolynomial L),
        inner ℂ (D.vector s (FormDomain.quantize (schwingerForm F h.reflected) p))
          (D.vector t (FormDomain.quantize (schwingerForm F h.reflected) q)) =
        schwingerPair F p (advancePolynomial (nndist s t) q)) ∧
      ‖D.slice (intrinsicVacuum h.reflectedTimeData)‖ = 1 ∧
      ∀ t : ℝ, D.vector t (intrinsicVacuum h.reflectedTimeData) = D.slice (intrinsicVacuum h.reflectedTimeData) := by
  obtain ⟨E, i, j, k, ⟨D⟩⟩ := exists_realization (intrinsic_flow h)
  refine ⟨E, i, j, k, D, ?_, ?_, ?_⟩
  · intro s t p q
    rw [D.gram, intrinsicT_q, FormDomain.inner_quantize]
    rfl
  · rw [D.slice.norm_map, intrinsicVacuum_norm]
  · intro t
    rw [← D.vector_zero, ← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ),
      inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [D.gram, intrinsicT_vacuum, sub_self]

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation
