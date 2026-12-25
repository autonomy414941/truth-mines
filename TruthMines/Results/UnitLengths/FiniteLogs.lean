module

public import TruthMines.Results.UnitLengths.FinitePlace
import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Log.Basic
import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Consequences.Centered

/-!
# The logarithms at the finite place

Scalar logarithms of algebraic numbers admit simultaneous linear
transport along a Galois automorphism. This uses the specialization
theorem before summing over the local action.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.UnitLengths

open Core.NumberTheory.Arith Core.NumberTheory.Transcendence.PadicLogarithms
open NumberField IntermediateField PadicComplex
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {E : IntermediateField ℚ ℂ_[p]}

lemma free_padic : FreeLogs (logs p) := by
  intro T ht hi
  exact Independence.assembled.base ℚ (fun x => isAlgebraic_algebraMap x) (fun t => ht t.property) hi

namespace Envelope

variable [NumberField E]

lemma conjugate_log (g : E ≃ₐ[ℚ] E) :
    ∃ f : ℂ_[p] →ₗ[ℚ] ℂ_[p], ∀ x : E, x ≠ 0 →
      f (log (x : ℂ_[p])) = log (g x : ℂ_[p]) := by
  obtain ⟨φ,hφ⟩ := specialize_field Specialization.assembled E.val.toRingHom
    (fun x => log (g x : ℂ_[p]))
    (fun x y hx hy => by
      rw [map_mul, IntermediateField.coe_mul, log_mul]
      · exact_mod_cast (map_ne_zero g).mpr hx
      · exact_mod_cast (map_ne_zero g).mpr hy)
    (by simp [log_p])
  let t : (logRing p ℚ).toSubmodule →ₗ[ℚ] ℂ_[p] := φ.toLinearMap
  obtain ⟨f,hf⟩ := t.exists_extend
  refine ⟨f, fun x hx => ?_⟩
  let z := logElt _ (NormLog.alg E.val.toRingHom x)
  exact (LinearMap.congr_fun hf z).trans (hφ _ hx _)

end Envelope
end TruthMines.Results.UnitLengths
