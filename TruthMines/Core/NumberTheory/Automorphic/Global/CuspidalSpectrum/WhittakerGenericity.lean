/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalSpectrum.DiscreteSpectrum
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.CuspidalModel

/-! # Genuine global genericity on the actual discrete cuspidal spectrum

The canonical Whittaker period is nonzero on every nonzero closed
invariant cuspidal summand, not just on an abstract representation
purported to have an automorphic realization.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Matrix _root_.MeasureTheory NumberField Set
open TruthMines.Core.RepresentationTheory
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure]
variable (hn : 0<n) (χ : Multiplicative ℝ→*Circle)

/-- Actual nonzero rapid vectors in every nonzero closed invariant
summand are detected by the genuine global Whittaker coefficient. -/
theorem cuspConstituent_exists_genericRapidVector
    (hχ : Continuous fun t : ℝ=>χ (Multiplicative.ofAdd t))
    (S : ClosedSubmodule ℂ (cuspHilbert μ))
    (hS : IsClosedInvariant (cuspHilbertAction μ hn χ) S) (hS₀ : S≠⊥) :
    ∃ f : squareCuspWithCharacter χ μ,
      cuspidalPeterssonVector χ μ f∈S ∧ cuspidalPeterssonVector χ μ f≠0 ∧
      HasQuotientHeightMoments μ f.val.val.val ∧
      ∃ g, globalWhittakerCoeff f.val.val.val g≠0 := by
  obtain ⟨T,x,f,_,hmem,hne,hvector,_,hm⟩ :=
    cuspConstituent_exists_rapidVector μ hn χ hχ S hS hS₀
  have h0 : cuspidalPeterssonVector χ μ f≠0 := hvector ▸ hne
  have hf0 : f.val.val.val≠0 := by
    intro he
    have hf : f=0 := Subtype.ext (Subtype.ext (Subtype.ext he))
    apply h0
    rw [hf]
    exact Subtype.ext (map_zero (centralCuspToL2 χ μ))
  exact ⟨f,hvector ▸ hmem,h0,hm,
    exists_globalWhittakerCoeff_ne_zero hn f.val.val.property hf0⟩

/-- The canonical Whittaker functional (evaluation at the identity)
is nonzero in the genuine fixed-character realization of every nonzero
invariant cuspidal summand. Right translation preserves that realization
and the actual original Hilbert subspace. -/
theorem cuspConstituent_whittakerFunctional_nonzero
    (hχ : Continuous fun t : ℝ=>χ (Multiplicative.ofAdd t))
    (S : ClosedSubmodule ℂ (cuspHilbert μ))
    (hS : IsClosedInvariant (cuspHilbertAction μ hn χ) S) (hS₀ : S≠⊥) :
    ∃ f : squareCuspWithCharacter χ μ,
      cuspidalPeterssonVector χ μ f∈S ∧
      globalWhittakerCoeff f.val.val.val 1≠0 := by
  obtain ⟨f,hmem,_,_,g,hne⟩ := cuspConstituent_exists_genericRapidVector μ hn χ hχ S hS hS₀
  obtain ⟨h,he,hP⟩ := cuspHilbertAction_intertwines hn χ μ f g
  refine ⟨h,?_,?_⟩
  · rw [hP]
    exact hS g _ hmem
  · rw [show h.val.val.val = (fun x=>f.val.val.val (x*g)) from funext he,
      globalWhittakerCoeff_mulRight,one_mul]
    exact hne

end TruthMines.Core.NumberTheory.Automorphic.Global
end
