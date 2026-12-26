module

public import TruthMines.Results.UnitLengths.Magnitudes

/-!
# Recognition by one log length at infinity

A single common nonzero length identifies a field of prime degree
among all fields of prime degree. Neither the degree nor the signature
has to be supplied with that length.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.UnitLengths
open NumberField IntermediateField Envelope

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]

namespace Envelope

variable {E : IntermediateField ℚ ℂ} [Normal ℚ E] (hF : normalClosure ℚ F ℂ ≤ E)

lemma magnitudes_fixed (u : (𝓞 F)ˣ) (i : Bool) (σ : F →+* ℂ) :
    magnitudes u (move hF (infinity E i) σ) = magnitudes u σ := by
  change logMag (infinity E i (up hF σ (unitVal u)) : ℂ) = logMag (σ (unitVal u))
  cases i <;> simp [logMag,infinity,reflection_apply]

lemma magnitudes_move (g : E ≃ₐ[ℚ] E) (r : ℂ →ₗ[ℚ] ℂ)
    (hr : ∀ z : E, z ≠ 0 → r (logMag (z : ℂ)) = ∑ i, logMag (g (infinity E i z) : ℂ))
    (u : (𝓞 F)ˣ) (f : ℂ →ₗ[ℚ] ℚ) (σ : F →+* ℂ) :
    f.comp r (magnitudes u σ) =
      ∑ i, f (magnitudes u (move hF g (move hF (infinity E i) σ))) := by
  have hn := (map_ne_zero (up hF σ)).mpr (unitVal_ne u)
  have he := hr _ hn
  rw [up_apply] at he
  rw [LinearMap.comp_apply,magnitudes,he,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← move_mul]; rfl

end Envelope

/-- A common nonzero length of one unit in each field determines an
isomorphism class among all prime-degree number fields. -/
theorem single_length_proof (hF : (Module.finrank ℚ F).Prime) (hL : (Module.finrank ℚ L).Prime)
    (u : (𝓞 F)ˣ) (v : (𝓞 L)ˣ) (hn : lengthSq u ≠ 0) (he : lengthSq u = lengthSq v) :
    Nonempty (F ≃ₐ[ℚ] L) := by
  have : Fact (Module.finrank ℚ F).Prime := ⟨hF⟩
  obtain ⟨E,hE,hN,h₁,h₂⟩ := common F L ℂ
  refine recognize h₁ h₂ rfl hL (infinity E) (magnitudes u) (magnitudes v)
    (magnitudes_sum u) (magnitudes_sum v) (magnitudes_fixed h₁ u) (magnitudes_fixed h₂ v)
    ?_ free_complex (magnitudes_mem u) (magnitudes_mem v) ?_ ?_
  · intro _ _ f g
    obtain ⟨r,hr⟩ := reflect_linear g
    exact ⟨f.comp r,magnitudes_move h₁ g r hr u f,magnitudes_move h₂ g r hr v f⟩
  · rw [magnitudes_squares,magnitudes_squares,he]
  · rw [magnitudes_squares]
    exact Complex.ofReal_ne_zero.mpr hn

end TruthMines.Results.UnitLengths
