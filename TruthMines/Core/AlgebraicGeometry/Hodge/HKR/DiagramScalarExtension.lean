module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.OfCommRing
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback

/-! # Tensor extension on an actual diagram of rings

Construct scalar extension chartwise, with the genuine semilinear
restriction along every chart map. Its adjunction with restriction will
identify it with native pullback; the explicit formula is needed when
comparing the two-sided and signed Hochschild chains.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped ChangeOfRings TensorProduct

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

universe u v w

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Square

variable {R S R' S' : CommRingCat.{u}}
    (φ : R ⟶ S) (ψ : R' ⟶ S') (i : R ⟶ R') (j : S ⟶ S')
    (h : i ≫ ψ = φ ≫ j) {M : ModuleCat.{u} R} {N : ModuleCat.{u} R'}

/-- A map out of a scalar extension is determined on the unit tensors. -/
theorem scalarExtension_hom_ext (φ : R ⟶ S) {M : ModuleCat.{u} R} {T : ModuleCat.{u} S}
    {f g : (ModuleCat.extendScalars φ.hom).obj M ⟶ T}
    (hf : ∀ m : M, f ((1 : S) ⊗ₜ[R,φ.hom] m) = g ((1 : S) ⊗ₜ[R,φ.hom] m)) : f = g := by
  apply ((ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv _ _).injective
  ext m
  exact hf m

/-- A commuting square of rings extends a semilinear chart map to a
semilinear map on actual tensor products. -/
def extendScalarSquare (l : M ⟶ (ModuleCat.restrictScalars i.hom).obj N) :
    (ModuleCat.extendScalars φ.hom).obj M ⟶
      (ModuleCat.restrictScalars j.hom).obj ((ModuleCat.extendScalars ψ.hom).obj N) :=
  ((ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv _ _).symm
    (l ≫ (ModuleCat.restrictScalars i.hom).map ((ModuleCat.extendRestrictScalarsAdj ψ.hom).unit.app N) ≫
      (ModuleCat.restrictScalarsComp' i.hom ψ.hom (ψ.hom.comp i.hom) rfl).inv.app _ ≫
      (ModuleCat.restrictScalarsComp' φ.hom j.hom (ψ.hom.comp i.hom)
        (congrArg CommRingCat.Hom.hom h)).hom.app _)

/-- There is no choice of basis in the transition: the image of
`1 ⊗ m` is `1 ⊗ l(m)`. -/
theorem extendScalarSquare_one (l : M ⟶ (ModuleCat.restrictScalars i.hom).obj N) (m : M) :
    extendScalarSquare φ ψ i j h l ((1 : S) ⊗ₜ[R,φ.hom] m) =
      (1 : S') ⊗ₜ[R',ψ.hom] (show N from l m) := by
  let g := l ≫ (ModuleCat.restrictScalars i.hom).map ((ModuleCat.extendRestrictScalarsAdj ψ.hom).unit.app N) ≫
    (ModuleCat.restrictScalarsComp' i.hom ψ.hom (ψ.hom.comp i.hom) rfl).inv.app _ ≫
    (ModuleCat.restrictScalarsComp' φ.hom j.hom (ψ.hom.comp i.hom) (congrArg CommRingCat.Hom.hom h)).hom.app _
  exact congrArg (fun a => (show M ⟶ (ModuleCat.restrictScalars φ.hom).obj
    ((ModuleCat.restrictScalars j.hom).obj ((ModuleCat.extendScalars ψ.hom).obj N)) from a) m)
      (((ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv _ _).apply_symm_apply g)

end Square

variable {C : Type v} [Category.{w} C] {R S : Cᵒᵖ ⥤ CommRingCat.{u}} (a : R ⟶ S)

namespace DiagramExtension

/-- Restrict along a chart after extending its coefficients. -/
abbrev transition (M : PresheafOfModulesOfCommRing.{u} R) {U V : Cᵒᵖ} (g : U ⟶ V) :=
  extendScalarSquare (a.app U) (a.app V) (R.map g) (S.map g) (a.naturality g) (M.map g)

/-- A pure tensor with leading coefficient one. -/
abbrev unitTensor (M : PresheafOfModulesOfCommRing.{u} R) (U : Cᵒᵖ) (x : M.obj U) :
    (ModuleCat.extendScalars (a.app U).hom).obj (M.obj U) :=
  (1 : S.obj U) ⊗ₜ[R.obj U,(a.app U).hom] x

/-- Chart compatibility on the generators supplied by the adjunction unit. -/
theorem transition_unit (M : PresheafOfModulesOfCommRing.{u} R) {U V : Cᵒᵖ}
    (g : U ⟶ V) (x : M.obj U) :
    transition a M g (unitTensor a M U x) = unitTensor a M V (M.map g x) :=
  extendScalarSquare_one ..

end DiagramExtension

open DiagramExtension

/-- The actual tensor extension at each chart, together with all restriction maps. -/
def diagramExtensionObj (M : PresheafOfModulesOfCommRing.{u} R) :
    PresheafOfModulesOfCommRing.{u} S := by
  refine PresheafOfModulesOfCommRing.mk
    (fun U => (ModuleCat.extendScalars (a.app U).hom).obj (M.obj U))
    (fun {_ _} g => transition a M g) ?_ ?_
  · intro U
    apply scalarExtension_hom_ext (a.app U)
    intro x
    exact (transition_unit a M (𝟙 U) x).trans
      (congrArg (unitTensor a M U) (ConcreteCategory.congr_hom (M.map_id U) x))
  · intro U V W f g
    apply scalarExtension_hom_ext (a.app U)
    intro x
    change transition a M (f ≫ g) (unitTensor a M U x) =
      transition a M g (transition a M f (unitTensor a M U x))
    rw [transition_unit, transition_unit, transition_unit]
    exact congrArg (unitTensor a M W) (M.map_comp_apply f g x)

/-- Pointwise tensor extension as a functor on the presheaf category. -/
def diagramExtension : PresheafOfModulesOfCommRing.{u} R ⥤ PresheafOfModulesOfCommRing.{u} S where
  obj := diagramExtensionObj a
  map {M N} t := PresheafOfModulesOfCommRing.homMk
    (fun U => (ModuleCat.extendScalars (a.app U).hom).map (t.app U)) (by
      intro U V g
      apply scalarExtension_hom_ext (a.app U)
      intro x
      change (ModuleCat.extendScalars (a.app V).hom).map (t.app V)
        (transition a M g (unitTensor a M U x)) =
        transition a N g ((ModuleCat.extendScalars (a.app U).hom).map (t.app U) (unitTensor a M U x))
      rw [transition_unit]
      change unitTensor a N V (t.app V (M.map g x)) = transition a N g (unitTensor a N U (t.app U x))
      rw [transition_unit]
      exact congrArg (unitTensor a N V) (PresheafOfModules.naturality_apply t g x))
  map_id M := by ext U : 1; exact (ModuleCat.extendScalars (a.app U).hom).map_id _
  map_comp l m := by ext U : 1; exact (ModuleCat.extendScalars (a.app U).hom).map_comp _ _

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
