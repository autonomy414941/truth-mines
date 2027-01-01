/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RestrictedVectorFrame
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Algebra.Group.Units.Equiv

/-! # Rank of the kernel of a locally surjective line quotient

The kernel below is the actual abelian-category kernel, rather than
a new sheaf manufactured with a preferred presentation. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
universe u
variable {X : Scheme.{u}} {E L : X.Modules} {d : ℕ}
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem unitEndIso {U : X.Opens}
    (f : SheafOfModules.unit (X.ringCatSheaf.over U) ⟶ SheafOfModules.unit (X.ringCatSheaf.over U))
    (h : ∀ (V : X.Opens) (hv : V ≤ U),
      IsUnit (show Γ(X,V) from f.val.app (op (Over.mk (homOfLE hv))) (1 : Γ(X,V)))) :
    IsIso f := by
  rw [← isIso_iff_of_reflects_iso f (SheafOfModules.toSheaf (X.ringCatSheaf.over U))]
  rw [← ObjectProperty.isIso_hom_iff, NatTrans.isIso_iff_isIso_app]
  intro T
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  let V := T.unop.left
  let t := f.val.app T
  let c : Γ(X,V) := t (1 : Γ(X,V))
  have hc : IsUnit c := h V T.unop.hom.le
  change Function.Bijective (fun r : Γ(X,V) ↦ (t r : Γ(X,V)))
  have ht (r : Γ(X,V)) : (t r : Γ(X,V)) = r * c := by
    calc (t r : Γ(X,V)) = t (r • (1 : Γ(X,V))) := by rw [smul_eq_mul,mul_one]
         _ = _ := t.hom.map_smul r (1 : Γ(X,V))
  simpa only [ht] using (IsUnit.isUnit_iff_mulRight_bijective.mp hc)

def framedRow {U : X.Opens} (q : E ⟶ L) (e : OpenVectorFrame E U d)
    (l : OpenModuleFrame L U) :=
  e.hom ≫ q.over U ≫ l.inv

theorem framedRow_pivot {U : X.Opens} (q : E ⟶ L) (e : OpenVectorFrame E U d)
    (l : OpenModuleFrame L U) (i : Fin d)
    (h : ∀ (V : X.Opens) (hv : V ≤ U), IsUnit (quotientCoordinate q e l hv hv i)) :
    IsIso (biproduct.ι _ i ≫ framedRow q e l) := by
  apply unitEndIso
  intro V hv
  change IsUnit ((openFrameEquiv l hv).symm (q.app V
    ((biproduct.ι _ i ≫ e.hom).val.app (op (Over.mk (homOfLE hv))) (1 : Γ(X,V)))))
  rw [column_at_one]
  exact h V hv

def kernelOnOpen (q : E ⟶ L) (U : X.Opens) :
    (kernel q).over U ≅ kernel (q.over U) := by
  let F := SheafOfModules.overFunctor X.ringCatSheaf U
  have : F.IsRightAdjoint := by dsimp [F,SheafOfModules.overFunctor]; infer_instance
  exact PreservesKernel.iso F q

/-- A unit column in a rank-(d+1) frame gives a rank-d frame of
the actual kernel on the entire pivot open. -/
def kernelFrameOfPivot {U : X.Opens} (q : E ⟶ L) (e : OpenVectorFrame E U (d+1))
    (l : OpenModuleFrame L U) (i : Fin (d+1))
    (h : ∀ (V : X.Opens) (hv : V ≤ U), IsUnit (quotientCoordinate q e l hv hv i)) :
    OpenVectorFrame (kernel q : X.Modules) U d := by
  let F := fun _ : Fin (d+1) ↦ SheafOfModules.unit (X.ringCatSheaf.over U)
  let b := framedRow q e l
  have : IsIso (biproduct.ι F i ≫ b) := framedRow_pivot q e l i h
  let k := kernelOfUnitCoordinate F i b
  let z := kernel.mapIso b (q.over U) e l (by simp [b,framedRow])
  exact biproduct.whiskerEquiv (f := fun _ : Fin d ↦ SheafOfModules.unit (X.ringCatSheaf.over U)) (g := Subtype.restrict (fun j ↦ j ≠ i) F) (finSuccAboveEquiv i) (fun _ ↦ Iso.refl _) ≪≫
    k.symm ≪≫ z ≪≫ (kernelOnOpen q U).symm
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
