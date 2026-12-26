/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.CategoryTheory.BoundedBelowAcyclicComplex
public import TruthMines.Core.CategoryTheory.DerivedGrothendieckSpectralSequence

/-! The general acyclic-image derived-composition theorem and its
Grothendieck spectral sequence. Reference: Stacks Project,
Lemma 13.22.1 (015M) and Lemma 13.22.2, in the classical
bounded-below setting. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace TruthMines.Core.CategoryTheory

universe u v u' v' u'' v'' w w' w''

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
variable {E : Type u''} [Category.{v''} E] [Abelian E] [HasDerivedCategory.{w''} E]
variable (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
variable [EnoughInjectives C] [EnoughInjectives D]

set_option backward.isDefEq.respectTransparency false

/-- Acyclic-image criterion: F need not preserve injectives. Its
values on injective objects need only compute the right derived
functor of G on the single complex. -/
abbrev DerivedAcyclicImage : Prop :=
  ∀ X : C, Injective X → RightDerivedAcyclic G (F.obj X)

/-- The native canonical comparison of total right derived
functors, using their bounded-below homotopy localization units. -/
def derivedCompHomotopyComparison :
    (F ⋙ G).rightDerivedFunctorPlus ⟶ F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus :=
  Functor.natTransOfIsRightDerivedFunctorComp
    (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G)))
    DerivedCategory.Plus.Qh DerivedCategory.Plus.Qh DerivedCategory.Plus.Qh
    (HomotopyCategory.Plus.quasiIso C)
    F.rightDerivedFunctorPlusUnith G.rightDerivedFunctorPlusUnith
    (F ⋙ G).rightDerivedFunctorPlusUnith

/-- The genuine canonical homotopy derived-composition comparison is an
isomorphism for every bounded-below object under the general
acyclic-image condition. -/
theorem derivedCompComparison_isIso_of_acyclicImage (h : DerivedAcyclicImage F G)
    (K : DerivedCategory.Plus C) :
    IsIso ((derivedCompHomotopyComparison F G).app K) := by
  obtain ⟨m,hm⟩ := K.property
  let _ : K.IsGE m := (DerivedCategory.Plus.isGE_ι_obj_iff K m).1 hm
  obtain ⟨I, _, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso K m
  let L := (InjectiveObject.ι C).mapCochainComplexPlus.obj I
  let J := (HomotopyCategory.Plus.quotient C).obj L
  let _ : IsIso (F.rightDerivedFunctorPlusUnith.app J) := by dsimp [J,L]; infer_instance
  let _ : IsIso ((F ⋙ G).rightDerivedFunctorPlusUnith.app J) := by dsimp [J,L]; infer_instance
  let _ : IsIso (G.rightDerivedFunctorPlusUnith.app (F.mapHomotopyCategoryPlus.obj J)) :=
    computesRightDerived_of_mappedAcyclicTerms G F L (fun j => h _ (I.obj.X j).property)
  have hc : IsIso ((derivedCompHomotopyComparison F G).app (DerivedCategory.Plus.Qh.obj J)) :=
    Functor.isIso_natTransOfIsRightDerivedFunctorComp_app
      (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G)))
      DerivedCategory.Plus.Qh DerivedCategory.Plus.Qh DerivedCategory.Plus.Qh
      (HomotopyCategory.Plus.quasiIso C)
      F.rightDerivedFunctorPlusUnith G.rightDerivedFunctorPlusUnith
      (F ⋙ G).rightDerivedFunctorPlusUnith J
  let e' := (DerivedCategory.Plus.quotientCompQhIso C).app L ≪≫ e
  let τ := derivedCompHomotopyComparison F G
  let _ : IsIso (τ.app (DerivedCategory.Plus.Qh.obj J)) := hc
  have hcomp : IsIso (((F ⋙ G).rightDerivedFunctorPlus).map e'.hom ≫ τ.app K) := by
    rw [τ.naturality e'.hom]
    change IsIso (τ.app (DerivedCategory.Plus.Qh.obj J) ≫
      (F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus).map e'.hom)
    infer_instance
  exact (isIso_comp_left_iff _ _).1 hcomp

/-- Conversely, the canonical composition comparison can be an
isomorphism on every bounded-below object only when every injective
object is mapped to a right G-acyclic object. Use the actual
degree-zero complex of the given injective object. -/
theorem acyclicImage_of_derivedCompComparison_isIso
    (h : ∀ K : DerivedCategory.Plus C, IsIso ((derivedCompHomotopyComparison F G).app K)) :
    DerivedAcyclicImage F G := by
  intro X hX
  let X' : InjectiveObject C := ⟨X,hX⟩
  let I : CochainComplex.Plus (InjectiveObject C) :=
    ⟨(CochainComplex.singleFunctor (InjectiveObject C) 0).obj X', 0, inferInstance⟩
  let L := (InjectiveObject.ι C).mapCochainComplexPlus.obj I
  let J := (HomotopyCategory.Plus.quotient C).obj L
  let τ := derivedCompHomotopyComparison F G
  let _ : IsIso ((F ⋙ G).rightDerivedFunctorPlusUnith.app J) := by dsimp [L,J]; infer_instance
  let _ : IsIso (F.rightDerivedFunctorPlusUnith.app J) := by dsimp [L,J]; infer_instance
  let _ : IsIso (τ.app (DerivedCategory.Plus.Qh.obj J)) := h _
  let e := Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))
  have hcomp : IsIso ((F ⋙ G).rightDerivedFunctorPlusUnith.app J ≫
      τ.app (DerivedCategory.Plus.Qh.obj J)) := by infer_instance
  have he := Functor.comp_natTransOfIsRightDerivedFunctorComp_app e
    DerivedCategory.Plus.Qh DerivedCategory.Plus.Qh DerivedCategory.Plus.Qh
    (HomotopyCategory.Plus.quasiIso C)
    F.rightDerivedFunctorPlusUnith G.rightDerivedFunctorPlusUnith
    (F ⋙ G).rightDerivedFunctorPlusUnith J
  change (F ⋙ G).rightDerivedFunctorPlusUnith.app J ≫
      τ.app (DerivedCategory.Plus.Qh.obj J) = _ at he
  rw [he] at hcomp
  have hi : IsIso (G.rightDerivedFunctorPlusUnith.app (F.mapHomotopyCategoryPlus.obj J) ≫
      G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnith.app J)) :=
    (isIso_comp_left_iff _ _).1 hcomp
  have hJ : ComputesRightDerived G (F.mapHomotopyCategoryPlus.obj J) :=
    (isIso_comp_right_iff _ _).1 hi
  let e₀ := (HomologicalComplex.singleMapHomologicalComplex (InjectiveObject.ι C)
    (.up ℤ) 0).app X'
  let e₁ := (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).app X
  let e₂ := (F.mapHomologicalComplex (.up ℤ)).mapIso e₀ ≪≫ e₁
  let P := F.mapCochainComplexPlus.obj L
  let e₃ := (HomotopyCategory.Plus.quotientCompιIso D).app P ≪≫
    (HomotopyCategory.quotient D (.up ℤ)).mapIso e₂ ≪≫
    eqToIso (HomotopyCategory.quotient_obj_singleFunctors_obj D 0 (F.obj X)) ≪≫
    ((HomotopyCategory.Plus.singleFunctorCompιIso D 0).app (F.obj X)).symm
  let e₄ := (F.quotientCompMapHomotopyCategoryPlusIso.app L) ≪≫
    (HomotopyCategory.Plus.ι D).preimageIso e₃
  exact computesRightDerived_of_iso G e₄ hJ

/-- The full equivalence in the acyclic-image composition criterion,
for the native canonical homotopy localization comparison. -/
theorem derivedCompComparison_isIso_iff_acyclicImage :
    (∀ K : DerivedCategory.Plus C, IsIso ((derivedCompHomotopyComparison F G).app K)) ↔
      DerivedAcyclicImage F G :=
  ⟨acyclicImage_of_derivedCompComparison_isIso F G,
    fun h => derivedCompComparison_isIso_of_acyclicImage F G h⟩

/-- The total-derived composition isomorphism in the standard
acyclic-image case, with the actual canonical comparison as its
forward map. -/
def derivedCompAcyclicIso (h : DerivedAcyclicImage F G) :
    (F ⋙ G).rightDerivedFunctorPlus ≅ F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus :=
  NatIso.ofComponents (fun K => by
    let _ := derivedCompComparison_isIso_of_acyclicImage F G h K
    exact asIso ((derivedCompHomotopyComparison F G).app K))
    (fun f => (derivedCompHomotopyComparison F G).naturality f)

/-- The identical native first-quadrant Grothendieck sequence of the
inner total right derived object has the actual R^n(G ∘ F)(A) as
its abutment under the acyclic-image condition, without preservation
of injective objects. -/
def derivedGrothendieckAcyclicAbutmentIso (h : DerivedAcyclicImage F G) (A : C) (n : ℕ) :
    spectralAbutment (derivedGrothendieckSpectralObject F G A) n ≅
      ((F ⋙ G).rightDerived n).obj A :=
  derivedHypercohomologyAbutmentIso G (derivedGrothendieckInner F A) n ≪≫
    (DerivedCategory.Plus.homologyFunctor E n).mapIso
      ((derivedCompAcyclicIso F G h).symm.app
        ((DerivedCategory.Plus.singleFunctor C 0).obj A)) ≪≫
    derivedPlusHigherIso (F ⋙ G) n A

/-- The actual finite filtration on the ordinary higher derived
composite object in the full acyclic-image case. -/
def derivedGrothendieckAcyclicFiltration (h : DerivedAcyclicImage F G) (A : C) (n : ℕ) :
    EInt →o Subobject (((F ⋙ G).rightDerived n).obj A) where
  toFun a := Subobject.mapIsoToOrderIso (derivedGrothendieckAcyclicAbutmentIso F G h A n)
    (spectralAbutmentFiltration (derivedGrothendieckSpectralObject F G A) n a)
  monotone' _ _ h' := (Subobject.mapIsoToOrderIso
    (derivedGrothendieckAcyclicAbutmentIso F G h A n)).monotone
    ((spectralAbutmentFiltration (derivedGrothendieckSpectralObject F G A) n).monotone h')

theorem derivedGrothendieckAcyclicFiltration_finite (h : DerivedAcyclicImage F G) (A : C) (n : ℕ) :
    derivedGrothendieckAcyclicFiltration F G h A n ((0 : ℤ) : EInt) = ⊥ ∧
    derivedGrothendieckAcyclicFiltration F G h A n (WithBotTop.coe ((n : ℤ)+1)) = ⊤ := by
  have hn := spectralFirstQuadrantFiltration_bounds (derivedGrothendieckSpectralObject F G A) n
  constructor
  · change Subobject.mapIsoToOrderIso (derivedGrothendieckAcyclicAbutmentIso F G h A n)
      (spectralAbutmentFiltration (derivedGrothendieckSpectralObject F G A) n ((0 : ℤ) : EInt)) = ⊥
    rw [hn.1, OrderIso.map_bot]
  · change Subobject.mapIsoToOrderIso (derivedGrothendieckAcyclicAbutmentIso F G h A n)
      (spectralAbutmentFiltration (derivedGrothendieckSpectralObject F G A) n (WithBotTop.coe ((n : ℤ)+1))) = ⊤
    rw [hn.2, OrderIso.map_top]

end TruthMines.Core.CategoryTheory
