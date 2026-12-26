/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.ConeFundamental
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.ReesRegularStep
public import TruthMines.Core.Geometry.EtaleMotives.PureScalarFundamental
public import Mathlib.RingTheory.Flat.Localization

/-! # The actual deformation parameter is regular in every local ring
This holds before any reducedness, purity, or absolute field assumption:
on each extended Rees chart the parameter is a Laurent monomial. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order
open scoped Classical
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData)
local notation "T" => globalDeformation I
local notation "t" => timeSection I

private theorem regular_of_injective {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) (x : R) (hr : f x ∈ nonZeroDivisors S) : x ∈ nonZeroDivisors R := by
  constructor
  · intro y hy
    apply hf
    rw [map_zero]
    apply hr.1
    rw [←map_mul,hy,map_zero]
  · intro y hy
    apply hf
    rw [map_zero]
    apply hr.2
    rw [←map_mul,hy,map_zero]

private theorem affine_germ_regular {Y : Scheme.{u}} [IsAffine Y] (a : Γ(Y,⊤))
    (ha : a ∈ nonZeroDivisors Γ(Y,⊤)) (x : Y) :
    Y.presheaf.germ ⊤ x trivial a ∈ nonZeroDivisors (Y.presheaf.stalk x) := by
  let y : (⊤ : Y.Opens) := ⟨x,trivial⟩
  let U := isAffineOpen_top Y
  letI := TopCat.Presheaf.algebra_section_stalk Y.presheaf y
  let p := (U.primeIdealOf y).asIdeal.primeCompl
  letI : IsLocalization p (Y.presheaf.stalk x) := U.isLocalization_stalk y
  have h : IsSMulRegular Γ(Y,⊤) a := (isRegular_iff_mem_nonZeroDivisors.mpr ha).left
  have hh := h.of_isLocalization (Y.presheaf.stalk x) p
  apply isRegular_iff_mem_nonZeroDivisors.mp
  exact (Commute.isRegular_iff (Commute.all _)).mpr hh

/-- Regularity in the stalk is stronger than avoiding generic points. -/
theorem timeSection_germ_regular (x : T) :
    (T).presheaf.germ ⊤ x trivial t ∈ nonZeroDivisors ((T).presheaf.stalk x) := by
  let U := (gluing I).cover.idx x
  obtain ⟨y,hy⟩ := (gluing I).cover.covers x
  let j := (gluing I).cover.f U
  have h : j y = x := hy
  letI : IsAffine ((gluing I).cover.X U) := by change IsAffine (Spec _); infer_instance
  let a := j.appTop t
  let e := Scheme.ΓSpecIso (CommRingCat.of (extendedRees (I.ideal U)))
  have ha : a ∈ nonZeroDivisors Γ(((gluing I).cover.X U : Scheme.{u}),⊤) :=
    regular_of_injective e.hom.hom e.commRingCatIsoToRingEquiv.injective a
      (by rw [show e.hom a = parameter (I.ideal U) from timeSection_chart I U]
          exact isRegular_iff_mem_nonZeroDivisors.mp (parameter_regular _))
  have hh := affine_germ_regular a ha y
  have H : (j.stalkMap y) ((T).presheaf.germ ⊤ (j y) trivial t) ∈ nonZeroDivisors (((gluing I).cover.X U).presheaf.stalk y) := by
    rw [Scheme.Hom.germ_stalkMap_apply]
    exact hh
  have hr := regular_of_injective (j.stalkMap y).hom (asIso (j.stalkMap y)).commRingCatIsoToRingEquiv.injective _ H
  exact h ▸ hr

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation