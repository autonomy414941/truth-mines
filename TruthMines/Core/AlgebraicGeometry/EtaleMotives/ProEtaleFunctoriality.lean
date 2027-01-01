module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProEtalePullback
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Sites.ConstantSheaf

/-!
# Functoriality of inverse image on the pro-étale site

The identities and composition isomorphisms arise from the universal
pullbacks of schemes. Adjoint transposition is compatible with these
isomorphisms, not merely with a chosen presentation of the cohomology.

Reference: Stacks Project, Lemma 61.12.17.
-/

@[expose] public section
open CategoryTheory Limits Opposite MorphismProperty
open _root_.AlgebraicGeometry
universe u
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y Z : Scheme.{u}}

def proBaseId (X : Scheme.{u}) : proBase (𝟙 X) ≅ 𝟭 X.ProEt :=
  NatIso.ofComponents (fun U =>
    MorphismProperty.Over.isoMk (asIso (pullback.fst U.hom (𝟙 X))) (by
      change pullback.fst U.hom (𝟙 X) ≫ U.hom = pullback.snd U.hom (𝟙 X)
      simpa using (pullback.condition (f := U.hom) (g := 𝟙 X)))) (by
        intro U V h
        apply MorphismProperty.Over.Hom.ext
        change ((proBase (𝟙 X)).map h).left ≫ pullback.fst V.hom (𝟙 X) =
          pullback.fst U.hom (𝟙 X) ≫ h.left
        simp [proBase])

def proBaseComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    proBase (f ≫ g) ≅ proBase g ⋙ proBase f :=
  MorphismProperty.Over.pullbackComp (P := (@WeaklyEtale : MorphismProperty Scheme.{u}))
    (Q := ⊤) f g

@[reassoc]
lemma proBaseComp_fst_fst (f : X ⟶ Y) (g : Y ⟶ Z) (U : Z.ProEt) :
    ((proBaseComp f g).hom.app U).left ≫
      pullback.fst (pullback.snd U.hom g) f ≫ pullback.fst U.hom g =
    pullback.fst U.hom (f ≫ g) :=
  MorphismProperty.Over.pullbackComp_left_fst_fst
    (P := (@WeaklyEtale : MorphismProperty Scheme.{u})) (Q := ⊤) f g U

abbrev proAb (X : Scheme.{u}) := Sheaf (Scheme.ProEt.topology X) Ab.{u+1}
abbrev pushImage (f : X ⟶ Y) : proAb X ⥤ proAb Y :=
  (proBase f).sheafPushforwardContinuous Ab.{u+1} _ _

def invAdj (f : X ⟶ Y) : invImage f ⊣ pushImage f :=
  (proBase f).sheafAdjunctionContinuous Ab.{u+1} _ _


def pushId (X : Scheme.{u}) : pushImage (𝟙 X) ≅ 𝟭 (proAb X) :=
  Functor.sheafPushforwardContinuousId' (proBaseId X) Ab.{u+1} _

def pushComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    pushImage f ⋙ pushImage g ≅ pushImage (f ≫ g) :=
  Functor.sheafPushforwardContinuousComp' (proBaseComp f g).symm Ab.{u+1} _ _ _

def invIdAdj (X : Scheme.{u}) : 𝟭 (proAb X) ⊣ pushImage (𝟙 X) :=
  (Adjunction.id).ofNatIsoRight (pushId X).symm

def invCompAdj (f : X ⟶ Y) (g : Y ⟶ Z) :
    invImage g ⋙ invImage f ⊣ pushImage (f ≫ g) :=
  ((invAdj g).comp (invAdj f)).ofNatIsoRight (pushComp f g)

def invId (X : Scheme.{u}) : invImage (𝟙 X) ≅ 𝟭 (proAb X) :=
  (invAdj (𝟙 X)).leftAdjointUniq (invIdAdj X)

def invComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    invImage (f ≫ g) ≅ invImage g ⋙ invImage f :=
  (invAdj (f ≫ g)).leftAdjointUniq (invCompAdj f g)

def transpose (f : X ⟶ Y) {A : proAb Y} {B : proAb X}
    (h : A ⟶ (pushImage f).obj B) : (invImage f).obj A ⟶ B :=
  ((invAdj f).homEquiv A B).symm h

lemma transpose_id {A B : proAb X} (h : A ⟶ B) :
    transpose (𝟙 X) (h ≫ (pushId X).inv.app B) = (invId X).hom.app A ≫ h := by
  apply ((invAdj (𝟙 X)).homEquiv A B).injective
  rw [transpose, Equiv.apply_symm_apply, Adjunction.homEquiv_naturality_right]
  rw [invId, Adjunction.homEquiv_leftAdjointUniq_hom_app]
  rw [← Adjunction.homEquiv_apply]
  rw [invIdAdj, Adjunction.homEquiv_ofNatIsoRight_apply]
  rfl

lemma transpose_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    {A : proAb Z} {B : proAb Y} {C : proAb X}
    (h : A ⟶ (pushImage g).obj B) (k : B ⟶ (pushImage f).obj C) :
    transpose (f ≫ g) (h ≫ (pushImage g).map k ≫ (pushComp f g).hom.app C) =
      (invComp f g).hom.app A ≫ (invImage f).map (transpose g h) ≫ transpose f k := by
  apply ((invAdj (f ≫ g)).homEquiv A C).injective
  rw [transpose, Equiv.apply_symm_apply, Adjunction.homEquiv_naturality_right]
  rw [invComp, Adjunction.homEquiv_leftAdjointUniq_hom_app]
  rw [← Adjunction.homEquiv_apply]
  rw [invCompAdj, Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv]
  change _ = (invAdj g).homEquiv _ _ ((invAdj f).homEquiv _ _
    ((invImage f).map (transpose g h) ≫ transpose f k)) ≫ (pushComp f g).hom.app C
  rw [Adjunction.homEquiv_naturality_left]
  simp only [transpose, Equiv.apply_symm_apply]
  rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
  simp

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
