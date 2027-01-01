/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineBundleFrames
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
public import Mathlib.LinearAlgebra.StdBasis

/-! # Finite frames on the actual Zariski site

An open frame is a sheaf isomorphism from a finite sum of copies of the structure
sheaf. Its evaluated bases restrict to one another on every smaller open. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite _root_.AlgebraicGeometry
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
universe u
variable {X : Scheme.{u}} {E : X.Modules} {U V W : X.Opens} {d : ℕ}
set_option backward.isDefEq.respectTransparency false
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

/-- A genuine trivialization by the rank-d free sheaf on an open. -/
abbrev OpenVectorFrame (E : X.Modules) (U : X.Opens) (d : ℕ) :=
  (⨁ fun _ : Fin d ↦ SheafOfModules.unit (X.ringCatSheaf.over U)) ≅
    (E : SheafOfModules X.ringCatSheaf).over U

/-- Coordinates of actual sections in a local sheaf frame. -/
def frameCoordinates (e : OpenVectorFrame E U d) (h : V ≤ U) :
    Γ(E,V) ≃ₗ[Γ(X,V)] (Fin d → Γ(X,V)) := by
  let F := SheafOfModules.evaluation (R := X.ringCatSheaf.over U) (op (Over.mk (homOfLE h)))
  let f := fun _ : Fin d ↦ SheafOfModules.unit (X.ringCatSheaf.over U)
  have : F.Additive := by dsimp [F,SheafOfModules.evaluation]; infer_instance
  exact (F.mapIso e.symm ≪≫ Functor.mapBiproduct F f ≪≫ ModuleCat.biproductIsoPi (F.obj ∘ f)).toLinearEquiv

/-- A sheaf frame induces a basis of actual sections, even on a nonaffine open. -/
def sectionBasis (e : OpenVectorFrame E U d) (h : V ≤ U) : Module.Basis (Fin d) Γ(X,V) Γ(E,V) :=
  (Pi.basisFun Γ(X,V) (Fin d)).map (frameCoordinates e h).symm

private theorem biproductIsoPi_coord {R : Type u} [Ring R] (f : Fin d → ModuleCat.{u} R)
    (y : (⨁ f : ModuleCat R)) (i : Fin d) :
    (ModuleCat.biproductIsoPi f).hom y i = biproduct.π f i y := by
  obtain ⟨z,rfl⟩ := (ModuleCat.biproductIsoPi f).symm.toLinearEquiv.surjective y
  change (ModuleCat.biproductIsoPi f).hom ((ModuleCat.biproductIsoPi f).inv z) i = _
  rw [← ModuleCat.comp_apply,Iso.inv_hom_id]
  exact (ModuleCat.biproductIsoPi_inv_comp_π_apply f i z).symm

theorem coordinates_apply (e : OpenVectorFrame E U d) (h : V ≤ U) (v : Γ(E,V)) (i : Fin d) :
    frameCoordinates e h v i = (e.inv ≫ biproduct.π _ i).val.app (op (Over.mk (homOfLE h))) v := by
  let F := SheafOfModules.evaluation (R := X.ringCatSheaf.over U) (op (Over.mk (homOfLE h)))
  let f := fun _ : Fin d ↦ SheafOfModules.unit (X.ringCatSheaf.over U)
  have : F.Additive := by dsimp [F,SheafOfModules.evaluation]; infer_instance
  change (ModuleCat.biproductIsoPi (F.obj ∘ f)).hom
    ((Functor.mapBiproduct F f).hom ((F.map e.inv) v)) i = _
  rw [biproductIsoPi_coord,← ModuleCat.comp_apply]
  exact congrArg (fun z : F.obj (⨁ f) ⟶ F.obj (f i) ↦ z ((F.map e.inv) v))
    (Functor.biproductComparison_π F f i)

theorem sectionBasis_restrict (e : OpenVectorFrame E U d) (h : V ≤ U) (g : W ≤ V) (i : Fin d) :
    E.presheaf.map (homOfLE g).op (sectionBasis e h i) = sectionBasis e (g.trans h) i := by
  apply (frameCoordinates e (g.trans h)).injective
  ext t
  let α := e.inv ≫ biproduct.π _ t
  let a : Over.mk (homOfLE (g.trans h)) ⟶ Over.mk (homOfLE h) :=
    Over.homMk (homOfLE g) (by subsingleton)
  have hn (v : Γ(E,V)) : frameCoordinates e (g.trans h) (E.presheaf.map (homOfLE g).op v) t =
      X.presheaf.map (homOfLE g).op (frameCoordinates e h v t) := by
    rw [coordinates_apply,coordinates_apply]
    exact PresheafOfModules.naturality_apply α.val a.op v
  rw [hn]
  by_cases hi : i = t <;> simp [sectionBasis,Pi.basisFun_apply,Pi.single_apply]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
