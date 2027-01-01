/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ConeFundamental
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ReesRegularStep
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PureScalarFundamental
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CartierScalarRegularity

/-! # The actual deformation parameter is regular in every local ring
This holds before any reducedness, purity, or absolute field assumption:
on each extended Rees chart the parameter is a Laurent monomial. -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData)
local notation "T" => globalDeformation I
local notation "t" => timeSection I

open SingularTame

/-- Regularity in the stalk is stronger than avoiding generic points. -/
theorem timeSection_germ_regular (x : T) :
    (T).presheaf.germ ⊤ x trivial t ∈ nonZeroDivisors ((T).presheaf.stalk x) := by
  let U := (gluing I).cover.idx x
  obtain ⟨y,hy⟩ := (gluing I).cover.covers x
  let j := (gluing I).cover.f U
  have h : j y = x := hy
  let : IsAffine ((gluing I).cover.X U) := by change IsAffine (Spec _); infer_instance
  let a := j.appTop t
  let e := Scheme.ΓSpecIso (CommRingCat.of (extendedRees (I.ideal U)))
  have hre : e.hom a ∈ nonZeroDivisors (extendedRees (I.ideal U)) := by
    rw [show e.hom a = parameter (I.ideal U) from timeSection_chart I U]
    exact isRegular_iff_mem_nonZeroDivisors.mp (parameter_regular _)
  have ha : a ∈ nonZeroDivisors Γ(((gluing I).cover.X U : Scheme.{u}),⊤) :=
    mem_nonZeroDivisors_of_injective (f := e.hom.hom) e.commRingCatIsoToRingEquiv.injective hre
  have hh := affine_germ_regular a ha y
  have H : (j.stalkMap y) ((T).presheaf.germ ⊤ (j y) trivial t) ∈ nonZeroDivisors (((gluing I).cover.X U).presheaf.stalk y) := by
    rw [Scheme.Hom.germ_stalkMap_apply]
    exact hh
  have hr := mem_nonZeroDivisors_of_injective (f := (j.stalkMap y).hom) (asIso (j.stalkMap y)).commRingCatIsoToRingEquiv.injective H
  exact h ▸ hr

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation