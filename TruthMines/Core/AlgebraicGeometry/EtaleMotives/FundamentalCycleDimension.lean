/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FundamentalChowCap


/-! # Dimension components of fundamental cycles

The component in a specified dimension keeps the full generic length,
without requiring that all irreducible components have that dimension. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {X Y : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]

/-- The degree-n part of a cycle without any equidimensionality hypothesis. -/
def cycleDimensionPart (δ : CycleDimensionFunction X) (n : ℤ) : AlgebraicCycle X ℤ →+ degreeCycles δ n := by
  classical
  let f := (cycleFiniteEquiv X).symm.toAddMonoidHom.comp
    ((Finsupp.filterAddHom (M := ℤ) (fun x : X ↦ δ.dim x = n)).comp (cycleFiniteEquiv X).toAddMonoidHom)
  refine f.codRestrict _ ?_
  intro a x hx
  by_contra h
  apply hx
  change ((cycleFiniteEquiv X a).filter (fun y : X ↦ δ.dim y = n) x) = 0
  exact Finsupp.filter_apply_neg _ _ h

@[simp] theorem cycleDimensionPart_apply (δ : CycleDimensionFunction X) (n : ℤ) (a : AlgebraicCycle X ℤ) (x : X) :
    ((cycleDimensionPart δ n a).val) x = if δ.dim x = n then a x else 0 := by
  classical
  change ((cycleFiniteEquiv X a).filter (fun y : X ↦ δ.dim y = n)) x = _
  simp [Finsupp.filter_apply, cycleFiniteEquiv]

theorem cycleDimensionPart_of_homogeneous (δ : CycleDimensionFunction X) (n : ℤ) (a : degreeCycles δ n) :
    cycleDimensionPart δ n a.val = a := by
  apply Subtype.ext
  ext x
  rw [cycleDimensionPart_apply]
  split_ifs with h
  · rfl
  · exact (not_ne_iff.mp (fun hx ↦ h ((mem_degreeCycles δ n _).mp a.prop x hx))).symm

theorem fundamentalComponent_apply (δ : CycleDimensionFunction X) (n : ℤ) (x : X) :
    (cycleDimensionPart δ n (fundamentalCycle X)).val x =
      if δ.dim x=n then (Module.length (X.presheaf.stalk x) (X.presheaf.stalk x)).toNat else 0 := by
  rw [cycleDimensionPart_apply,fundamentalCycle_length]
  split_ifs <;> rfl

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
