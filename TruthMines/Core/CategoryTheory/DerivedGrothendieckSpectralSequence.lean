/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.CategoryTheory.DerivedHypercohomologyConvergence
public import TruthMines.Core.CategoryTheory.DerivedLocalization

/-! Application of the hypercohomology spectral sequence to the
composition of additive functors when the first preserves injectives.
This uses the existing actual total-derived composition isomorphism,
and supplies the first-quadrant Grothendieck sequence in this standard
case (for instance, a right adjoint of an exact functor). -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Triangulated CategoryTheory.Abelian.SpectralObject

namespace TruthMines.Core.CategoryTheory

universe u v u' v' u'' v'' w w' w''

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
variable {E : Type u''} [Category.{v''} E] [Abelian E] [HasDerivedCategory.{w''} E]
variable (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
variable [EnoughInjectives C] [EnoughInjectives D] (A : C)

set_option backward.isDefEq.respectTransparency false

/-- The actual inner total right derived object used in the
Grothendieck spectral sequence is connective. -/
abbrev derivedGrothendieckInner : DerivedCategory.Plus D :=
  F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj A)

instance derivedGrothendieckInner_isGE : (derivedGrothendieckInner F A).IsGE 0 :=
  rightDerivedPlus_isGE F ((DerivedCategory.Plus.singleFunctor C 0).obj A) 0

/-- The genuine spectral object for the composite derived functors. -/
abbrev derivedGrothendieckSpectralObject : Abelian.SpectralObject E EInt :=
  derivedHypercohomologySpectralObject G (derivedGrothendieckInner F A)

/-- The native first-quadrant E₂ term is R^pG(R^qF(A)). -/
def derivedGrothendieckE₂Iso (p q : ℕ) :
    ((derivedGrothendieckSpectralObject F G A).E₂SpectralSequenceNat.page 2).X (p,q) ≅
      (G.rightDerived p).obj ((F.rightDerived q).obj A) :=
  derivedHypercohomologyE₂NatIso G (derivedGrothendieckInner F A) p q ≪≫
    (G.rightDerived p).mapIso (derivedPlusHigherIso F q A)

variable [F.PreservesInjectiveObjects]

/-- In the injective-preserving composition case, the actual spectral
abutment is the higher derived object of the ordinary composite. -/
def derivedGrothendieckAbutmentIso (n : ℕ) :
    spectralAbutment (derivedGrothendieckSpectralObject F G A) n ≅
      ((F ⋙ G).rightDerived n).obj A :=
  derivedHypercohomologyAbutmentIso G (derivedGrothendieckInner F A) n ≪≫
    (DerivedCategory.Plus.homologyFunctor E n).mapIso
      ((DerivedLocalization.derivedCompIso F G).symm.app
        ((DerivedCategory.Plus.singleFunctor C 0).obj A)) ≪≫
    derivedPlusHigherIso (F ⋙ G) n A

/-- Transport the actual image-subobject filtration to the higher
right derived object of the ordinary composite using its canonical
abutment isomorphism. -/
def derivedGrothendieckFiltration (n : ℕ) :
    EInt →o Subobject (((F ⋙ G).rightDerived n).obj A) where
  toFun a := Subobject.mapIsoToOrderIso (derivedGrothendieckAbutmentIso F G A n)
    (spectralAbutmentFiltration (derivedGrothendieckSpectralObject F G A) n a)
  monotone' _ _ h := (Subobject.mapIsoToOrderIso (derivedGrothendieckAbutmentIso F G A n)).monotone
    ((spectralAbutmentFiltration (derivedGrothendieckSpectralObject F G A) n).monotone h)

/-- The transported Grothendieck filtration has the zero and full
stages 0 and n+1, in the actual ordinary higher derived object. -/
theorem derivedGrothendieckFiltration_finite (n : ℕ) :
    derivedGrothendieckFiltration F G A n ((0 : ℤ) : EInt) = ⊥ ∧
    derivedGrothendieckFiltration F G A n (WithBotTop.coe ((n : ℤ)+1)) = ⊤ := by
  have h := spectralFirstQuadrantFiltration_bounds (derivedGrothendieckSpectralObject F G A) n
  constructor
  · change Subobject.mapIsoToOrderIso (derivedGrothendieckAbutmentIso F G A n)
      (spectralAbutmentFiltration (derivedGrothendieckSpectralObject F G A) n ((0 : ℤ) : EInt)) = ⊥
    rw [h.1, OrderIso.map_bot]
  · change Subobject.mapIsoToOrderIso (derivedGrothendieckAbutmentIso F G A n)
      (spectralAbutmentFiltration (derivedGrothendieckSpectralObject F G A) n (WithBotTop.coe ((n : ℤ)+1))) = ⊤
    rw [h.2, OrderIso.map_top]

/-- The convergence is to the abutment with its actual finite
filtration. The first-quadrant sequence has graded pieces on every
page beyond the explicit bidegree bound. In conjunction with
derivedGrothendieckAbutmentIso, this is the Grothendieck sequence
for the ordinary composite in the injective-preserving case. -/
def derivedGrothendieckPageGradedIso (p q : ℕ) (r : ℤ) (hr : 2 ≤ r)
    (hl : (q : ℤ)+2 ≤ r) (hu : (p : ℤ)+2 ≤ r) :
    ((derivedGrothendieckSpectralObject F G A).E₂SpectralSequenceNat.page r hr).X (p,q) ≅
      cokernel (spectralFiltrationInclusion (derivedGrothendieckSpectralObject F G A)
        ((p : ℤ)+(q : ℤ)) (coreE₂CohomologicalNat.le₁₂ (p,q))) :=
  derivedHypercohomologyNatGradedIso G (derivedGrothendieckInner F A) p q r hr hl hu

end TruthMines.Core.CategoryTheory
