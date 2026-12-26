/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.CategoryTheory.DerivedHypercohomology
public import TruthMines.Core.CategoryTheory.DerivedPlusHigherComparison
public import TruthMines.Core.CategoryTheory.SpectralObjectPagesConvergence

/-! The hypercohomology spectral sequence E₂^{p,q} = R^pF(H^q K)
converging to H^{p+q}(RF K), for a bounded-below complex in the
native derived category of any abelian category with enough injectives.

Reference: Stacks Project, Lemma 13.21.3 (015J), the second
spectral sequence; the Postnikov construction of the sequence. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Triangulated CategoryTheory.Abelian.SpectralObject
open DerivedCategory

namespace TruthMines.Core.CategoryTheory

universe u v u' v' w w'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
variable (F : C ⥤ D) [F.Additive] [EnoughInjectives C] (K : DerivedCategory.Plus C)

set_option backward.isDefEq.respectTransparency false

/-- Bounded-below objects give stationary Postnikov spectral objects.
The upper bound in degree n is n+1 and the lower bound is any lower
cohomological bound of K. -/
instance derivedHypercohomologyStationary :
    SpectralStationary (derivedHypercohomologySpectralObject F K) where
  bounds n := by
    obtain ⟨m,hm⟩ := K.property
    let _ : K.IsGE m := (DerivedCategory.Plus.isGE_ι_obj_iff K m).1 hm
    exact ⟨n+1,m,
      fun a b hab h => derivedHypercohomologyInterval_upper_zero F K n a b hab h,
      fun a b hab h => derivedHypercohomologyInterval_lower_zero F K m n a b hab h⟩

/-- The standard second page, expressed in Mathlib's ordinary higher
right derived functors rather than a separately defined derived functor. -/
def derivedHypercohomologyE₂RightDerivedIso (p : ℕ) (q : ℤ) :
    ((derivedHypercohomologySpectralObject F K).E₂SpectralSequence.page 2).X ((p : ℤ),q) ≅
      (F.rightDerived p).obj ((DerivedCategory.Plus.homologyFunctor C q).obj K) :=
  derivedHypercohomologyE₂Iso F K p q ≪≫ derivedPlusHigherIso F p _

/-- The second page vanishes in negative functor degree. -/
theorem derivedHypercohomologyE₂_negative_zero (p q : ℤ) (h : p < 0) :
    IsZero (((derivedHypercohomologySpectralObject F K).E₂SpectralSequence.page 2).X (p,q)) := by
  let L := (DerivedCategory.Plus.singleFunctor C 0).obj
    ((DerivedCategory.Plus.homologyFunctor C q).obj K)
  let _ : L.IsGE 0 := by dsimp [L]; infer_instance
  let _ : (F.rightDerivedFunctorPlus.obj L).IsGE 0 := rightDerivedPlus_isGE F L 0
  exact (DerivedCategory.Plus.isZero_homology_of_isGE (F.rightDerivedFunctorPlus.obj L)
    0 p h).of_iso (derivedHypercohomologyE₂Iso F K p q)

/-- The second page also vanishes below the lower bound of the
cohomological degree of K. -/
theorem derivedHypercohomologyE₂_below_zero (m p q : ℤ) [K.IsGE m] (h : q < m) :
    IsZero (((derivedHypercohomologySpectralObject F K).E₂SpectralSequence.page 2).X (p,q)) := by
  have hz := DerivedCategory.Plus.isZero_homology_of_isGE K m q h
  have hz₁ := (DerivedCategory.Plus.singleFunctor C 0).map_isZero hz
  have hz₂ := F.rightDerivedFunctorPlus.map_isZero hz₁
  exact ((DerivedCategory.Plus.homologyFunctor D p).map_isZero hz₂).of_iso
    (derivedHypercohomologyE₂Iso F K p q)

/-- The increasing subobject filtration is on the actual hypercohomology
object in degree n. -/
def derivedHypercohomologyFiltration (n : ℤ) :
    EInt →o Subobject ((DerivedCategory.Plus.homologyFunctor D n).obj
      (F.rightDerivedFunctorPlus.obj K)) :=
  spectralAbutmentFiltration (derivedHypercohomologySpectralObject F K) n

/-- The hypercohomology filtration is finite, with explicit zero and
full stages obtained from connectivity. -/
theorem derivedHypercohomologyFiltration_finite (m n : ℤ) [K.IsGE m] :
    derivedHypercohomologyFiltration F K n (m : EInt) = ⊥ ∧
    derivedHypercohomologyFiltration F K n ((n+1 : ℤ) : EInt) = ⊤ :=
  ⟨spectralAbutmentFiltration_eq_bot _ n _
      (derivedHypercohomologyInterval_lower_zero F K m n ⊥ (m : EInt) bot_le le_rfl),
    spectralAbutmentFiltration_eq_top _ n _
      (derivedHypercohomologyInterval_upper_zero F K n ((n+1 : ℤ) : EInt) ⊤ le_top le_rfl)⟩

/-- Strong convergence of the actual hypercohomology sequence on
integer bidegrees: the limiting page term is the adjacent quotient
of the native filtration on H^{p+q}(RF K), and both differential
directions vanish. -/
theorem derivedHypercohomologyConverges (p q : ℤ) :
    ∃ R : ℤ, ∃ hR : 2 ≤ R, ∀ (r : ℤ) (hr : R ≤ r),
      Nonempty (((derivedHypercohomologySpectralObject F K).E₂SpectralSequence.page r
          (hR.trans hr)).X (p,q) ≅
        cokernel (spectralFiltrationInclusion (derivedHypercohomologySpectralObject F K) (p+q)
          (show (q : EInt) ≤ ((q+1 : ℤ) : EInt) from WithBotTop.coe_le_coe.mpr (by omega)))) ∧
      (∀ x, ((derivedHypercohomologySpectralObject F K).E₂SpectralSequence.page r
        (hR.trans hr)).d (p,q) x = 0) ∧
      (∀ x, ((derivedHypercohomologySpectralObject F K).E₂SpectralSequence.page r
        (hR.trans hr)).d x (p,q) = 0) :=
  spectralStationaryE₂Converges (derivedHypercohomologySpectralObject F K) p q

section FirstQuadrant

variable [K.IsGE 0]

/-- The native natural-number first-quadrant sequence has the same
classical E₂ term when K is connective. -/
def derivedHypercohomologyE₂NatIso (p q : ℕ) :
    ((derivedHypercohomologySpectralObject F K).E₂SpectralSequenceNat.page 2).X (p,q) ≅
      (F.rightDerived p).obj ((DerivedCategory.Plus.homologyFunctor C q).obj K) := by
  let S := DerivedCategory.Plus.TStructure.t (C := C)
  let Y := derivedHypercohomologySpectralObject F K
  let n := (p : ℤ)+(q : ℤ)
  let e := Y.spectralSequenceFirstPageXIso coreE₂CohomologicalNat (p,q)
    ((q : ℤ) : EInt) (((q : ℤ)+1) : EInt) rfl rfl n rfl
  let e' := (S.truncGELTIsoLTGE q ((q : ℤ)+1)).app K
  exact e ≪≫ (DerivedCategory.Plus.homologyFunctor D n).mapIso
    (F.rightDerivedFunctorPlus.mapIso (e' ≪≫ derivedPostnikovPieceIso K q)) ≪≫
      derivedPlusSingleShiftIso F _ p q ≪≫ derivedPlusHigherIso F p _

/-- Explicit convergence bound for the actual first-quadrant
hypercohomology sequence, as a graded quotient of H^{p+q}(RF K). -/
def derivedHypercohomologyNatGradedIso (p q : ℕ) (r : ℤ) (hr : 2 ≤ r)
    (hl : (q : ℤ)+2 ≤ r) (hu : (p : ℤ)+2 ≤ r) :
    ((derivedHypercohomologySpectralObject F K).E₂SpectralSequenceNat.page r hr).X (p,q) ≅
      cokernel (spectralFiltrationInclusion (derivedHypercohomologySpectralObject F K)
        ((p : ℤ)+(q : ℤ)) (coreE₂CohomologicalNat.le₁₂ (p,q))) :=
  spectralFirstQuadrantPageGradedIso (derivedHypercohomologySpectralObject F K) p q r hr hl hu

end FirstQuadrant

end TruthMines.Core.CategoryTheory
