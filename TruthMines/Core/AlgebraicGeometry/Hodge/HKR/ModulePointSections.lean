module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.OfCommRing
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Point modules with actual sheaf coefficients

An arbitrary module over the stalk ring gives a skyscraper sheaf of
modules. On a neighbourhood of the point the sheaf of rings acts through
the actual germ map. This gives the adjunction needed to commute scalar
extension with passage to stalks for arbitrary, not just coherent, modules.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open TopCat.Presheaf

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : TopCat.{u}} (R : X.Presheaf CommRingCat.{u}) (x : X)
  (N : ModuleCat.{u} (R.stalk x))

/-- Sections of the point module: one value in N for each witness
that the open contains the point, and the unique empty function otherwise. -/
def pointSections (U : Opens X) : ModuleCat.{u} (R.obj (op U)) := by
  letI (h : PLift (x ∈ U)) : Module (R.obj (op U)) N :=
    Module.compHom N (R.germ U x h.down).hom
  exact ModuleCat.of _ (PLift (x ∈ U) → N)

def pointRestriction {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) :
    pointSections R x N U.unop ⟶
      (ModuleCat.restrictScalars (R.map i).hom).obj (pointSections R x N V.unop) where
  hom' :=
    { toFun := fun t h => t ⟨i.unop.le h.down⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun r t => by
        funext h
        change R.germ U.unop x (i.unop.le h.down) r • t ⟨i.unop.le h.down⟩ =
          R.germ V.unop x h.down (R.map i r) • t ⟨i.unop.le h.down⟩
        rw [← ConcreteCategory.comp_apply, TopCat.Presheaf.germ_res'] }

/-- Native presheaf of modules of a skyscraper, including its
coefficient action and semilinear restriction maps. -/
def modulePointPresheaf : PresheafOfModulesOfCommRing.{u} R :=
  PresheafOfModulesOfCommRing.mk (fun U => pointSections R x N U.unop)
    (fun i => pointRestriction R x N i) (fun _ => by ext t; rfl) (fun _ _ => by ext t; rfl)

/-- Compatibility on overlaps glues a point value uniquely, including
when the open union does not contain the point. -/
theorem modulePointPresheaf_isSheaf :
    TopCat.Presheaf.IsSheaf (X := X) (modulePointPresheaf R x N).presheaf := by
  classical
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).2
  intro I U a ha
  have chosen (h : x ∈ iSup U) : ∃ i, x ∈ U i := Opens.mem_iSup.mp h
  let t : PLift (x ∈ iSup U) → N := fun h => a (chosen h.down).choose ⟨(chosen h.down).choose_spec⟩
  refine ⟨t, ?_, ?_⟩
  · intro i
    funext hi
    let h : x ∈ iSup U := le_iSup U i hi.down
    exact congrFun (ha (chosen h).choose i) ⟨⟨(chosen h).choose_spec, hi.down⟩⟩
  · intro v hv
    funext h
    exact congrFun (hv (chosen h.down).choose) ⟨(chosen h.down).choose_spec⟩

/-- The point module as a genuine sheaf of modules on the whole space. -/
def modulePointSheaf (S : X.Sheaf CommRingCat.{u}) (N : ModuleCat.{u} (stalk (C := CommRingCat.{u}) (X := X) S.obj x)) :
    SheafOfModules.{u} ((sheafCompose (Opens.grothendieckTopology X) (forget₂ _ RingCat)).obj S) :=
  ⟨modulePointPresheaf S.obj x N, modulePointPresheaf_isSheaf S.obj x N⟩

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
