module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.DenseModuleSite
/-!
# Grothendieck categories on an essentially small ringed site

Transport the actual module-sheaf category along the native equivalence
of sites with its small model. This proves the existence of injectives
without raising the coefficient universe, including on the small étale site.
-/

@[expose] public section
open CategoryTheory Limits Opposite
universe u v w
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {D : Type u} [Category.{v} D] {J : GrothendieckTopology D}
variable [EssentiallySmall.{w} D] (R : Sheaf J RingCat.{w})

/-- Actual module sheaves on an essentially small site form a Grothendieck abelian category. -/
instance (priority := 100) ringedSiteModuleGrothendieck [HasSheafify J Ab.{w}] [J.WEqualsLocallyBijective Ab.{w}] :
    IsGrothendieckAbelian.{w} (SheafOfModules.{w} R) := by
  let e := (equivSmallModel.{w} D).symm
  let K := e.functor.inducedTopology J
  letI : e.functor.IsContinuous K J := inferInstance
  letI : e.inverse.IsContinuous J K := by
    change (equivSmallModel.{w} D).functor.IsContinuous J
      ((equivSmallModel.{w} D).inverse.inducedTopology J)
    infer_instance
  let T := (e.functor.sheafPushforwardContinuous RingCat.{w} K J).obj R
  let φ : T ⟶ (e.functor.sheafPushforwardContinuous RingCat.{w} K J).obj R := 𝟙 _
  let ψ : R ⟶ (e.inverse.sheafPushforwardContinuous RingCat.{w} J K).obj T :=
    ⟨Functor.whiskerRight (NatTrans.op e.counit) R.obj⟩
  have h₁ : Functor.whiskerRight (NatTrans.op e.counit) R.obj =
      ψ.hom ≫ e.inverse.op.whiskerLeft φ.hom := by
    apply NatTrans.ext
    funext U
    change R.obj.map ((e.counit.app U.unop).op) =
      R.obj.map ((e.counit.app U.unop).op) ≫ 𝟙 _
    exact (Category.comp_id _).symm
  have h₂ : φ.hom ≫ e.functor.op.whiskerLeft ψ.hom ≫
      Functor.whiskerRight (NatTrans.op e.unit) T.obj = 𝟙 T.obj := by
    apply NatTrans.ext
    funext U
    change 𝟙 _ ≫ R.obj.map ((e.counit.app (e.functor.obj U.unop)).op) ≫
      R.obj.map ((e.functor.map (e.unit.app U.unop)).op) = 𝟙 _
    rw [Category.id_comp, ← R.obj.map_comp, ← op_comp]
    simp
  let eq := SheafOfModules.pushforwardPushforwardEquivalence.{w} e φ ψ h₁ h₂
  letI : IsGrothendieckAbelian.{w} (SheafOfModules.{w} T) := inferInstance
  exact IsGrothendieckAbelian.of_equivalence eq.symm

/-- The corresponding native result for abelian sheaves. -/
instance (priority := 100) ringedSiteAbGrothendieck [HasSheafify J Ab.{w}] :
    IsGrothendieckAbelian.{w} (Sheaf J Ab.{w}) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall J Ab.{w}


/-- A genuine dense module-sheaf comparison with an essentially small
basis gives a Grothendieck category in the coefficient universe. -/
theorem denseSmallModuleGrothendieck {C E : Type v} [Category.{u} C] [Category.{u} E]
    {K : GrothendieckTopology C} {L : GrothendieckTopology E}
    (G : C ⥤ E) [G.IsLocallyFull L] [G.IsCoverDense L] [G.IsDenseSubsite K L]
    [(G.sheafPushforwardContinuous Ab.{u} K L).IsEquivalence]
    [EssentiallySmall.{u} C] [HasSheafify K Ab.{u}] [K.WEqualsLocallyBijective Ab.{u}]
    [HasSheafify L Ab.{u}] [L.WEqualsLocallyBijective Ab.{u}] (T : Sheaf L RingCat.{u}) :
    IsGrothendieckAbelian.{u} (SheafOfModules.{u} T) := by
  let e := TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR.DenseModuleSite.denseModuleSheafEquiv
    (J := K) G T
  letI : IsGrothendieckAbelian.{u} (SheafOfModules.{u}
      (TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR.DenseModuleSite.smallRing
        (J := K) G T)) := ringedSiteModuleGrothendieck _
  exact IsGrothendieckAbelian.of_equivalence e

/-- The actual module-sheaf category on the small étale site is
Grothendieck abelian, in the native coefficient universe. Transport
through the existing dense module-sheaf equivalence with the
essentially small affine étale basis. -/
instance smallEtaleModuleGrothendieck (X : _root_.AlgebraicGeometry.Scheme.{u})
    (R : Sheaf X.smallEtaleTopology RingCat.{u}) :
    IsGrothendieckAbelian.{u} (SheafOfModules.{u} R) :=
  denseSmallModuleGrothendieck (K := _root_.AlgebraicGeometry.Scheme.AffineEtale.topology X)
    (_root_.AlgebraicGeometry.Scheme.AffineEtale.Spec X) R

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
