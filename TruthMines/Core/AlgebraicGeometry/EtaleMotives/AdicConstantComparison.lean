module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AdicChangeCoefficients
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.AlgebraicGeometry.Restrict

/-!
# Discrete coefficient sheaves on the small pro-étale site

The actual sheaf of continuous functions with values in a discrete
abelian group is canonically the constant sheaf. The comparison uses
the open fibres of the given section as a Zariski cover.
Reference: Bhatt–Scholze, The pro-étale topology for schemes, Lemma 4.2.12.
-/

@[expose] public section

open CategoryTheory Limits Opposite _root_.AlgebraicGeometry
open TopologicalSpace

universe u v
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}}

/-- Restriction of a small pro-étale object to an open subscheme. -/
abbrev openProEt (U : X.ProEt) (V : U.left.Opens) : X.ProEt :=
  Scheme.ProEt.mk (V.ι ≫ U.hom)

/-- The inclusion of this open subscheme in the original object. -/
abbrev openProEtInclusion (U : X.ProEt) (V : U.left.Opens) : openProEt U V ⟶ U :=
  MorphismProperty.Over.homMk V.ι rfl

/-- Every Zariski cover of a pro-étale object is a cover in the native small site. -/
theorem proEtOpenCover_mem (U : X.ProEt) {I : Type v} (V : I → U.left.Opens)
    (hV : IsOpenCover V) :
    Sieve.ofArrows (fun i => openProEt U (V i)) (fun i => openProEtInclusion U (V i)) ∈
      Scheme.ProEt.topology X U := by
  apply Precoverage.generate_mem_toGrothendieck
  rw [Scheme.ProEt.precoverage, Precoverage.mem_comap_iff, Presieve.map_ofArrows]
  change Presieve.ofArrows (fun i => (V i).toScheme) (fun i => (V i).ι) ∈
    Scheme.proetalePrecoverage U.left
  exact Scheme.zariskiPrecoverage_le_propQCPrecoverage
    (P := @WeaklyEtale) U.left (U.left.openCoverOfIsOpenCover V hV).mem₀

/-- A locally bijective comparison with an actual sheaf identifies the
sheafification of its source with that sheaf. -/
def proEtSheafifyIso {P : X.ProEtᵒᵖ ⥤ Ab.{u+1}} {F : proAb X}
    (g : P ⟶ F.obj) [Presheaf.IsLocallyInjective (Scheme.ProEt.topology X) g]
    [Presheaf.IsLocallySurjective (Scheme.ProEt.topology X) g] :
    (presheafToSheaf (Scheme.ProEt.topology X) Ab.{u+1}).obj P ≅ F := by
  let J := Scheme.ProEt.topology X
  letI : IsIso ((presheafToSheaf J Ab.{u+1}).map g) :=
    (J.W_iff g).mp (J.W_of_isLocallyBijective g)
  exact asIso ((presheafToSheaf J Ab.{u+1}).map g) ≪≫
    asIso ((sheafificationAdjunction J Ab.{u+1}).counit.app F)

theorem proEtSheafifyIso_unit {P : X.ProEtᵒᵖ ⥤ Ab.{u+1}} {F : proAb X}
    (g : P ⟶ F.obj) [Presheaf.IsLocallyInjective (Scheme.ProEt.topology X) g]
    [Presheaf.IsLocallySurjective (Scheme.ProEt.topology X) g] :
    toSheafify (Scheme.ProEt.topology X) P ≫ (proEtSheafifyIso g).hom.hom = g := by
  let J := Scheme.ProEt.topology X
  change toSheafify J P ≫ sheafifyMap J g ≫
      ((sheafificationAdjunction J Ab.{u+1}).counit.app F).hom = _
  rw [← Category.assoc, ← toSheafify_naturality, Category.assoc,
    sheafificationAdjunction_counit_app_val, toSheafify_sheafifyLift, Category.comp_id]

section
variable (A : Type) [AddCommGroup A] [TopologicalSpace A]
  [IsTopologicalAddGroup A] [DiscreteTopology A] (X)

/-- The underlying constant presheaf for discrete coefficient A. -/
abbrev discreteCoefficientPres : X.ProEtᵒᵖ ⥤ Ab.{u+1} :=
  (Functor.const X.ProEtᵒᵖ).obj (AddCommGrpCat.of (ULift.{u+1} A))

/-- Constant functions induce the canonical comparison of presheaves. -/
def discreteCoefficientRaw : discreteCoefficientPres X A ⟶ (adicCoeff A X).obj where
  app U := AddCommGrpCat.ofHom
    { toFun := fun a => ULift.up (ContinuousMap.const U.unop.left a.down)
      map_zero' := by rfl
      map_add' := by intro a b; rfl }
  naturality U V f := by
    ext a
    rfl

instance : Presheaf.IsLocallyInjective (Scheme.ProEt.topology X) (discreteCoefficientRaw X A) where
  equalizerSieve_mem {U} a b hab := by
    by_cases hU : Nonempty U.unop.left
    · have h : a = b := by
        change ULift.{u+1} A at a b
        change ULift.up (ContinuousMap.const U.unop.left a.down) =
          ULift.up (ContinuousMap.const U.unop.left b.down) at hab
        exact ULift.ext (congrArg
          (fun z : ULift.{u+1} C(U.unop.left, A) => z.down (Classical.choice hU)) hab)
      subst b
      rw [Presheaf.equalizerSieve_self_eq_top]
      exact (Scheme.ProEt.topology X).top_mem _
    · let _ : IsEmpty U.unop.left := not_nonempty_iff.mp hU
      exact (Scheme.ProEt.topology X).superset_covering bot_le
        (Scheme.ProEt.bot_mem_topology U.unop)

instance : Presheaf.IsLocallySurjective (Scheme.ProEt.topology X) (discreteCoefficientRaw X A) where
  imageSieve_mem {U} s := by
    change ULift.{u+1} C(U.left, A) at s
    let V : A → U.left.Opens := fun a =>
      ⟨s.down ⁻¹' {a}, (isOpen_discrete ({a} : Set A)).preimage s.down.continuous⟩
    have hV : IsOpenCover V := by
      apply IsOpenCover.mk
      apply top_unique
      intro x _
      rw [Opens.mem_iSup]
      exact ⟨s.down x, rfl⟩
    refine (Scheme.ProEt.topology X).superset_covering ?_ (proEtOpenCover_mem U V hV)
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨a⟩
    refine ⟨ULift.up a, ?_⟩
    change ULift.up (ContinuousMap.const (V a).toScheme a) =
      ULift.up (s.down.comp (V a).ι.base.hom)
    apply congrArg ULift.up
    ext y
    exact y.property.symm

/-- The canonical isomorphism between constant and continuous discrete
coefficient sheaves on the genuine small pro-étale site. -/
def discreteCoefficientIso :
    (constantSheaf (Scheme.ProEt.topology X) Ab.{u+1}).obj
      (AddCommGrpCat.of (ULift.{u+1} A)) ≅ adicCoeff A X :=
  proEtSheafifyIso (discreteCoefficientRaw X A)

/-- The canonical isomorphism extends the comparison on constant presheaf sections. -/
theorem discreteCoefficientIso_unit :
    toSheafify (Scheme.ProEt.topology X) (discreteCoefficientPres X A) ≫
      (discreteCoefficientIso X A).hom.hom = discreteCoefficientRaw X A :=
  proEtSheafifyIso_unit (discreteCoefficientRaw X A)

end

section
variable (X) {R S : Type} [CommRing R] [CommRing S]
  [TopologicalSpace R] [TopologicalSpace S] [IsTopologicalRing R] [IsTopologicalRing S]
  [DiscreteTopology R] [DiscreteTopology S]

/-- The homomorphism of constant coefficient values. -/
def discreteConstantValueMap (c : R →+* S) :
    AddCommGrpCat.of (ULift.{u+1} R) ⟶ AddCommGrpCat.of (ULift.{u+1} S) :=
  AddCommGrpCat.ofHom
    { toFun := fun a => ULift.up (c a.down)
      map_zero' := by change ULift.up (c 0) = ULift.up (0 : S); rw [map_zero]
      map_add' a b := by
        change ULift.up (c (a.down+b.down)) = ULift.up (c a.down+c b.down)
        rw [map_add] }

theorem discreteCoefficientIso_natural (c : R →+* S) (hc : Continuous c) :
    (constantSheaf (Scheme.ProEt.topology X) Ab.{u+1}).map (discreteConstantValueMap.{u} c) ≫
      (discreteCoefficientIso X S).hom =
    (discreteCoefficientIso X R).hom ≫ coefficientChange c hc X := by
  let J := Scheme.ProEt.topology X
  let f : discreteCoefficientPres X R ⟶ discreteCoefficientPres X S :=
    (Functor.const X.ProEtᵒᵖ).map (discreteConstantValueMap.{u} c)
  apply Sheaf.hom_ext
  apply sheafify_hom_ext J _ _ (adicCoeff S X).property
  change toSheafify J (discreteCoefficientPres X R) ≫
      sheafifyMap J f ≫ (discreteCoefficientIso X S).hom.hom =
    toSheafify J (discreteCoefficientPres X R) ≫
      (discreteCoefficientIso X R).hom.hom ≫ (coefficientChange c hc X).hom
  rw [← Category.assoc, ← toSheafify_naturality, Category.assoc,
    discreteCoefficientIso_unit, ← Category.assoc, discreteCoefficientIso_unit]
  ext U a
  rfl
end

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
