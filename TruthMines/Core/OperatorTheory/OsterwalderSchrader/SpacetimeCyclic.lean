module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeIntertwining
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.CyclicGram

/-!
# A single unitary model for the complete joint cyclic sector

The model is surjective onto exactly the closed orbit span; it does not replace
the whole physical Hilbert space. The general Gram extension is shared with
the one-variable temporal theory.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum

open MeasureTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every cyclic sector of the common spacetime calculus has one unitary multiplication
model, with the actual operators and the whole joint orbit (including time zero). -/
theorem cyclic_model_of_calculus (T : H →L[ℂ] H) (U : (Fin 3 → ℤ) → H ≃ₗᵢ[ℂ] H)
    (Φ : C(SpectralBox, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H))
    (ht : Φ lambda = T) (hs : ∀ a, Φ (character a) = (U a).toContinuousLinearEquiv.toContinuousLinearMap)
    (x : H) : HasCyclicModel T U x (vectorMeasure Φ x) := by
  let ν := vectorMeasure Φ x
  let u := fun i : Index => ContinuousMap.toLp 2 ν ℂ (atom i)
  let v := fun i : Index => (T^i.1) (U i.2 x)
  have hv (i : Index) : Φ (atom i) x = v i := by
    simp only [atom, kernel, map_mul, map_pow, ht, hs]
    rfl
  have gram (i j : Index) : inner ℂ (v i) (v j) = inner ℂ (u i) (u j) := by
    rw [← hv i, ← hv j]
    exact vectorMeasure_gram Φ x _ _
  obtain ⟨J, hJ⟩ := CyclicSpectrum.exists_gram_equivalence u v (lp_atoms_dense ν) gram
  let W : Lp ℂ 2 ν →L[ℂ] H := (cyclic T U x).subtypeL.comp J.toContinuousLinearEquiv.toContinuousLinearMap
  have hW (i : Index) : W (ContinuousMap.toLp 2 ν ℂ (atom i)) = Φ (atom i) x :=
    (hJ i).trans (hv i).symm
  refine ⟨J, fun n a => hJ (n,a), ?_, ?_⟩
  · intro f
    exact (intertwines_of_atoms Φ x ν W hW lambda f).trans (congrArg (fun A : H →L[ℂ] H => A (W f)) ht)
  · intro a f
    exact (intertwines_of_atoms Φ x ν W hW (character a) f).trans
      (congrArg (fun A : H →L[ℂ] H => A (W f)) (hs a))

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum
