module

public import TruthMines.UnitLengths.Vanishing

/-!
# Recognition by one local norm length at one prime

The rational prime may ramify. The statement in terms of a common
nonzero value needs no assumptions at all on splitting.
-/

@[expose] public noncomputable section

namespace TruthMines.UnitLengths
open Core.NumberTheory.Transcendence.PadicLogarithms
open NumberField IntermediateField Envelope
open scoped Classical

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]

/-- A common nonzero value of the quadratic form in the local norm
logarithms, at just one prime, identifies a prime-degree number field. -/
theorem single_local_length (hF : (Module.finrank ℚ F).Prime)
    (hL : (Module.finrank ℚ L).Prime) (p : ℕ) [Fact p.Prime]
    (u : (𝓞 F)ˣ) (v : (𝓞 L)ˣ) (hn : localLengthSq p u ≠ 0)
    (he : localLengthSq p u = localLengthSq p v) : Nonempty (F ≃ₐ[ℚ] L) := by
  have : Fact (Module.finrank ℚ F).Prime := ⟨hF⟩
  obtain ⟨E,hE,hN,h₁,h₂⟩ := common F L ℂ_[p]
  refine recognize h₁ h₂ rfl hL (Subtype.val : decomp E → E ≃ₐ[ℚ] E)
    (localVector h₁ u) (localVector h₂ v)
    (localVector_sum h₁ u) (localVector_sum h₂ v)
    (localVector_fixed h₁ u) (localVector_fixed h₂ v)
    ?_ free_padic (localVector_mem h₁ u) (localVector_mem h₂ v) ?_ ?_
  · intro _ _ f g
    choose r hr using fun i : decomp E => conjugate_log (i.val*g)
    exact ⟨∑ i, f.comp (r i),localVector_move h₁ g r hr u f,localVector_move h₂ g r hr v f⟩
  · rw [localVector_squares,localVector_squares,he]
  · rw [localVector_squares]
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      ((map_ne_zero _).mpr hn)

/-- If at least two primes of F lie over p, any nontorsion unit works.
There is no splitting hypothesis on L. -/
theorem local_recognition (hF : (Module.finrank ℚ F).Prime)
    (hL : (Module.finrank ℚ L).Prime) (p : ℕ) [Fact p.Prime]
    (u : (𝓞 F)ˣ) (v : (𝓞 L)ˣ) (hu : ¬ IsOfFinOrder u)
    (hs : Nontrivial (PrimeAbove F p))
    (he : localLengthSq p u = localLengthSq p v) : Nonempty (F ≃ₐ[ℚ] L) :=
  single_local_length hF hL p u v (local_nonzero hF u hu hs) he

end TruthMines.UnitLengths
