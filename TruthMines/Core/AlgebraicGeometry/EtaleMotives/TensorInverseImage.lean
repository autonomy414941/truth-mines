/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteTensorFrames
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ComposedModuleSectionPullback
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveTwistIsomorphism
public import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber

/-! # Inverse images and actual tensor sheaves

Two sheaf adjunctions give the comparison whose effect on sections is
the tensor of their inverse images. This does not assume flatness. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite TensorProduct TopologicalSpace
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR.DenseModuleSite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.TensorChangeBase
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (E F : Y.Modules)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


def pureSection {T : Scheme.{u}} (A B : T.Modules) (U : T.Opens) (a : Γ(A,U)) (b : Γ(B,U)) :
    Γ(sheafTensor T.sheaf A B,U) :=
  ((moduleSheafifyAdj T.sheaf).unit.app (sectionTensor T.sheaf A B)).app (op U) (a ⊗ₜ[Γ(T,U)] b)

theorem restrict_pure {T : Scheme.{u}} (A B : T.Modules) {U V : T.Opens} (i : V ≤ U)
    (a : Γ(A,U)) (b : Γ(B,U)) :
    (Scheme.Modules.presheaf (X:=T) (sheafTensor T.sheaf A B)).map (homOfLE i).op (pureSection A B U a b) =
    pureSection A B V (A.presheaf.map (homOfLE i).op a) (B.presheaf.map (homOfLE i).op b) := by
  let t := (moduleSheafifyAdj T.sheaf).unit.app (sectionTensor T.sheaf A B)
  have h := (PresheafOfModules.naturality_apply t (homOfLE i).op (a ⊗ₜ[Γ(T,U)] b)).symm
  exact h.trans (congrArg (t.app (op V))
    (PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul (R:=T.sheaf.obj)
      (M₁:=A.val) (M₂:=B.val) (homOfLE i).op a b))


def pullFull (E : Y.Modules) (U : Y.Opens) :
    Γ(E,U) →ₛₗ[(f.app U).hom] Γ((Scheme.Modules.pullback f).obj E, f ⁻¹ᵁ U) where
  toFun := pullModuleSection f E U
  map_add' := map_add (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E).app U).hom
  map_smul' := pullModuleSection_smul f U

def beforeSections (U : Y.Opens) :
    TensorProduct Γ(Y,U) Γ(E,U) Γ(F,U) →ₛₗ[(f.app U).hom]
      Γ(sheafTensor X.sheaf ((Scheme.Modules.pullback f).obj E) ((Scheme.Modules.pullback f).obj F),f ⁻¹ᵁ U) :=
  ((((moduleSheafifyAdj X.sheaf).unit.app (sectionTensor X.sheaf ((Scheme.Modules.pullback f).obj E)
    ((Scheme.Modules.pullback f).obj F))).app (op (f ⁻¹ᵁ U))).hom).comp
    (TensorProduct.map (pullFull f E U) (pullFull f F U))

def beforePresheaf : sectionTensor Y.sheaf E F ⟶
    ((Scheme.Modules.pushforward f).obj (sheafTensor X.sheaf ((Scheme.Modules.pullback f).obj E) ((Scheme.Modules.pullback f).obj F))).val where
  app := by
    rintro ⟨U⟩
    refine ModuleCat.homMk (AddCommGrpCat.ofHom (beforeSections f E F U).toAddMonoidHom) ?_
    intro r
    ext a
    exact ((beforeSections f E F U).map_smulₛₗ r a).symm
  naturality := by
    rintro ⟨U⟩ ⟨V⟩ i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    induction a using TensorProduct.inductionOn with
    | add x y hx hy => exact (map_add _ x y).trans ((congrArg₂ (·+·) hx hy).trans (map_add _ x y).symm)
    | tmul x y =>
      change beforeSections f E F V ((sectionTensor Y.sheaf E F).map i (x ⊗ₜ[Γ(Y,U)] y)) =
        (Scheme.Modules.presheaf (X:=X) (sheafTensor X.sheaf ((Scheme.Modules.pullback f).obj E) ((Scheme.Modules.pullback f).obj F))).map ((Opens.map f.base).map i.unop).op
          (pureSection ((Scheme.Modules.pullback f).obj E) ((Scheme.Modules.pullback f).obj F) _ (pullModuleSection f E U x) (pullModuleSection f F U y))
      have ep : (sectionTensor Y.sheaf E F).map i (x ⊗ₜ[Γ(Y,U)] y) =
          (E.presheaf.map i x) ⊗ₜ[Γ(Y,V)] (F.presheaf.map i y) :=
        PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul (R:=Y.sheaf.obj)
          (M₁:=E.val) (M₂:=F.val) i x y
      rw [ep]
      change pureSection _ _ _ (pullModuleSection f E V (E.presheaf.map i x))
        (pullModuleSection f F V (F.presheaf.map i y)) = _
      exact (congrArg₂ (pureSection _ _ _)
        (pullModuleSection_restrict f i.unop.le x) (pullModuleSection_restrict f i.unop.le y)).trans
        (restrict_pure _ _ ((Opens.map f.base).monotone i.unop.le) _ _).symm

def beforePullback : sheafTensor Y.sheaf E F ⟶ (Scheme.Modules.pushforward f).obj (sheafTensor X.sheaf ((Scheme.Modules.pullback f).obj E) ((Scheme.Modules.pullback f).obj F)) :=
  ((moduleSheafifyAdj Y.sheaf).homEquiv _ _).symm (beforePresheaf f E F)

def comparison : (Scheme.Modules.pullback f).obj (sheafTensor Y.sheaf E F) ⟶ sheafTensor X.sheaf ((Scheme.Modules.pullback f).obj E) ((Scheme.Modules.pullback f).obj F) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm (beforePullback f E F)

theorem comparison_pure (U : Y.Opens) (a : Γ(E,U)) (b : Γ(F,U)) :
    (comparison f E F).app (f ⁻¹ᵁ U) (pullModuleSection f (sheafTensor Y.sheaf E F) U (pureSection E F U a b)) =
    pureSection ((Scheme.Modules.pullback f).obj E) ((Scheme.Modules.pullback f).obj F) _ (pullModuleSection f E U a) (pullModuleSection f F U b) := by
  let J := Scheme.Modules.pullbackPushforwardAdjunction f
  have h : J.unit.app (sheafTensor Y.sheaf E F) ≫ (Scheme.Modules.pushforward f).map (comparison f E F) = beforePullback f E F :=
    (J.homEquiv_unit _ _ _).symm.trans ((J.homEquiv _ _).apply_symm_apply _)
  let D := moduleSheafifyAdj Y.sheaf
  have h' : D.unit.app (sectionTensor Y.sheaf E F) ≫ _ = beforePresheaf f E F :=
    (D.homEquiv_unit _ _ (beforePullback f E F)).symm.trans ((D.homEquiv _ _).apply_symm_apply _)
  exact (congrArg (fun z : (sheafTensor Y.sheaf E F : Y.Modules) ⟶ _ ↦ Scheme.Modules.Hom.app (X:=Y) z U (pureSection E F U a b)) h).trans
    (congrArg (fun z : sectionTensor Y.sheaf E F ⟶ _ ↦ z.app (op U) (a ⊗ₜ[Γ(Y,U)] b)) h')


theorem comparison_pure_on (U : Y.Opens) (W : X.Opens) (h : W ≤ f ⁻¹ᵁ U)
    (a : Γ(E,U)) (b : Γ(F,U)) :
    (comparison f E F).app W (pullSections f U W h (pureSection E F U a b)) =
      pureSection ((Scheme.Modules.pullback f).obj E) ((Scheme.Modules.pullback f).obj F) W (pullSections f U W h a) (pullSections f U W h b) := by
  change (comparison f E F).app W (((Scheme.Modules.pullback f).obj (sheafTensor Y.sheaf E F)).presheaf.map (homOfLE h).op _) = _
  rw [hom_on_restricted_section,comparison_pure]
  exact restrict_pure _ _ h _ _

theorem comparison_on_chart {U : Y.Opens} {W : X.Opens} {m n : ℕ}
    (e : OpenVectorFrame E U m) (g : OpenVectorFrame F U n) (h : W ≤ f ⁻¹ᵁ U) :
    Function.Bijective ((comparison f E F).app W) := by
  let R := Γ(X,W)
  let A := Γ((Scheme.Modules.pullback f).obj (sheafTensor Y.sheaf E F),W)
  let B := Γ(sheafTensor X.sheaf ((Scheme.Modules.pullback f).obj E) ((Scheme.Modules.pullback f).obj F),W)
  let φ : A →ₗ[R] B :=
    { toFun := (comparison f E F).app W
      map_add' := ((comparison f E F).app W).hom.map_add
      map_smul' := (comparison f E F).app_smul }
  let b := ((pulledSectionBasis f e le_rfl h).tensorProduct (pulledSectionBasis f g le_rfl h)).map
    (sectionTensorFrameIso (pullbackFrame f e) (pullbackFrame f g) h)
  have hs : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top]
    apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    refine ⟨pullSections f U W h (pureSection E F U (sectionBasis e le_rfl i) (sectionBasis g le_rfl j)),?_⟩
    simp only [b,Module.Basis.map_apply,Module.Basis.tensorProduct_apply,
      pulledSectionBasis_apply,sectionTensorFrameIso_apply]
    exact comparison_pure_on f E F U W h (sectionBasis e le_rfl i) (sectionBasis g le_rfl j)
  let c := pulledSectionBasis f (tensorVectorFrame e g) le_rfl h
  let t : A ≃ₗ[R] (Fin (m*n) → R) := c.equivFun
  let v : B ≃ₗ[R] (Fin (m*n) → R) := (b.reindex finProdFinEquiv).equivFun
  let T := v.toLinearMap.comp (φ.comp t.symm.toLinearMap)
  have hi := Module.End.injective_of_surjective_fin (f:=T) (v.surjective.comp (hs.comp t.symm.surjective))
  refine ⟨?_,hs⟩
  intro x y hh
  apply t.injective
  apply hi
  change v (φ (t.symm (t x))) = v (φ (t.symm (t y)))
  rw [t.symm_apply_apply,t.symm_apply_apply]
  exact congrArg v hh

/-- Tensoring finite locally free sheaves commutes with the actual inverse-image
functor under arbitrary, not necessarily flat, morphisms of schemes. -/
def comparisonIso {m n : ℕ} (he : HasLocalFrames E m) (hg : HasLocalFrames F n) :
    (Scheme.Modules.pullback f).obj (sheafTensor Y.sheaf E F) ≅ sheafTensor X.sheaf ((Scheme.Modules.pullback f).obj E) ((Scheme.Modules.pullback f).obj F) := by
  choose U hu e using he
  choose V hv g using hg
  let O (x : X) := f ⁻¹ᵁ (U (f x) ⊓ V (f x))
  have hc : ⨆ x, O x = ⊤ := top_unique (fun x _ ↦ Opens.mem_iSup.mpr ⟨x,hu (f x),hv (f x)⟩)
  have := iso_on_module_cover (comparison f E F) O hc (fun x W hw ↦ comparison_on_chart f E F
    (restrictVectorFrame (e (f x)).some inf_le_left) (restrictVectorFrame (g (f x)).some inf_le_right) hw)
  exact asIso (comparison f E F)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.TensorChangeBase
