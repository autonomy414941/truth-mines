/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpaceUniversal


/-! # Universal linear forms on test schemes

Restriction of the classifying linear form commutes with composition of test morphisms. -/

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open TruthMines.Core.Algebra.SymmetricGrading
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace.Universal
open Projectivization
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X : Scheme.{u}} {E F : X.Modules} {e f : ℕ}
variable (he : HasLocalFrames E e) (hf : HasLocalFrames F f) (q : E ⟶ F)
/-- Change of the test scheme for a linear form on an abelian cone. -/
def onTest {Y Z : Scheme.{u}} {p : Y ⟶ X} (t : Z ⟶ Y) (a : E ⟶ directStructure p) :
    E ⟶ directStructure (t ≫ p) :=
  a ≫ (Scheme.Modules.pushforward p).map
    (SheafOfModules.unitToPushforwardObjUnit t.toRingCatSheafHom) ≫
    (Scheme.Modules.pushforwardComp t p).hom.app _

theorem onTest_comp_form {Y Z : Scheme.{u}} {p : Y ⟶ X} (t : Z ⟶ Y)
    (a : F ⟶ directStructure p) : onTest t (q ≫ a) = q ≫ onTest t a := by
  simp only [onTest,Category.assoc]

theorem restrictForm_comp_test {Y Z : Scheme.{u}} {p : Y ⟶ X}
    (g : Y ⟶ total E e he) (hg : g ≫ projection E e he = p) (t : Z ⟶ Y) :
    restrictForm he (t ≫ g) (by simpa only [Category.assoc] using congrArg (t ≫ ·) hg) =
      onTest t (restrictForm he g hg) := by
  subst p
  apply Scheme.Modules.hom_ext
  intro W
  ext v
  change (t ≫ g).app _ _ = t.app _ (g.app _ _)
  rw [Scheme.Hom.comp_app,CommRingCat.comp_apply]
  rfl

/-- Change of the test together with the specified structure morphism. -/
def onTestOver {Y Z : Scheme.{u}} {p : Y ⟶ X} (t : Z ⟶ Y) {p' : Z ⟶ X}
    (w : t ≫ p = p') (a : E ⟶ directStructure p) : E ⟶ directStructure p' := w ▸ onTest t a

theorem onTestOver_on {Y Z : Scheme.{u}} {p : Y ⟶ X} (t : Z ⟶ Y) {p' : Z ⟶ X}
    (w : t ≫ p = p') (a : E ⟶ directStructure p) (U : X.Opens) (V : Z.Opens)
    (hv : V ≤ p' ⁻¹ᵁ U) (hv' : V ≤ t ⁻¹ᵁ (p ⁻¹ᵁ U)) (v : Γ(E,U)) :
    Z.presheaf.map (homOfLE hv).op ((onTestOver t w a).app U v) =
      t.appLE (p ⁻¹ᵁ U) V hv' (a.app U v) := by
  subst p'
  rfl

theorem restrictForm_test_over {Y Z : Scheme.{u}} {p : Y ⟶ X} (g : Y ⟶ total E e he)
    (hg : g ≫ projection E e he = p) (t : Z ⟶ Y) {p' : Z ⟶ X} (w : t ≫ p = p') :
    restrictForm he (t ≫ g) ((Category.assoc ..).trans ((congrArg (t ≫ ·) hg).trans w)) =
      onTestOver t w (restrictForm he g hg) := by
  subst p'
  exact restrictForm_comp_test he g hg t

theorem restrictForm_congr {T : Scheme.{u}} {p : T ⟶ X} {a b : T ⟶ total E e he}
    (w : a = b) (ha : a ≫ projection E e he = p) (hb : b ≫ projection E e he = p) :
    restrictForm he a ha = restrictForm he b hb := by subst b; rfl

theorem eq_of_restrictForm_eq {T : Scheme.{u}} {p : T ⟶ X} {a b : T ⟶ total E e he}
    (ha : a ≫ projection E e he = p) (hb : b ≫ projection E e he = p)
    (w : restrictForm he a ha = restrictForm he b hb) : a = b :=
  (lift_restrictForm he a ha).symm.trans ((congrArg (fun z ↦ lift z he) w).trans (lift_restrictForm he b hb))

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace.Universal
