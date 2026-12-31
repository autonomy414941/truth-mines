module

public import TruthMines.Core.Probability.LogConcavity.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Prékopa–Leindler in finite-dimensional Euclidean spaces

The Cartesian theorem is transported by a Mathlib orthonormal basis and
the genuine measure-preserving identification with product Lebesgue measure.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set WithLp

noncomputable section

namespace TruthMines.Core.Probability.LogConcavity

/-- Prékopa–Leindler for nonnegative continuous integrable functions and
the canonical Lebesgue measure of any finite-dimensional real inner-product
space. It includes the real line, but not arbitrary measurable functions. -/
theorem prekopaLeindler {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f g h : E → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hfi : Integrable f) (hgi : Integrable g) (hhi : Integrable h)
    (hp : ∀ x, 0 ≤ f x) (hq : ∀ x, 0 ≤ g x) (hr : ∀ x, 0 ≤ h x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1)
    (H : ∀ x y, f x ^ s * g y ^ t ≤ h (s • x + t • y)) :
    (∫ x, f x) ^ s * (∫ x, g x) ^ t ≤ ∫ x, h x := by
  let n := Module.finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  let e : (Fin n → ℝ) ≃ᵐ E :=
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).trans b.measurableEquiv.symm
  have he : MeasurePreserving e volume volume :=
    b.measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp (Fin n))
  have helin (x y : Fin n → ℝ) : e (s • x + t • y) = s • e x + t • e y := by
    change b.repr.symm (toLp 2 (s • x + t • y)) = _
    simp [e]
    rfl
  have hec : Continuous e := by
    change Continuous (b.repr.symm ∘ toLp 2)
    exact b.repr.symm.continuous.comp (PiLp.continuous_toLp _ _)
  have heq := prekopaLeindler_fin (hf.comp hec) (hg.comp hec) (hh.comp hec)
    (he.integrable_comp_of_integrable hfi) (he.integrable_comp_of_integrable hgi)
    (he.integrable_comp_of_integrable hhi)
    (fun x ↦ hp (e x)) (fun x ↦ hq (e x)) (fun x ↦ hr (e x))
    hs ht hst (by
      intro x y
      change f (e x) ^ s * g (e y) ^ t ≤ h (e (s • x + t • y))
      rw [helin]
      exact H _ _)
  simp only [Function.comp_apply, he.integral_comp'] at heq
  exact heq

end TruthMines.Core.Probability.LogConcavity
