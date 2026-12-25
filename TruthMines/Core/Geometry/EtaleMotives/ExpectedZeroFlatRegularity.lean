/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.SectionZeroStalkBaseChange
public import TruthMines.Core.Geometry.EtaleMotives.SectionZeroFlatComparison
public import Mathlib.RingTheory.Regular.Flat

/-! # Flat transport of the generic condition in the expected zero theorem

Only the defining ideal at generic points of the designated dimension on the
base is assumed to be a complete intersection. Lower-dimensional embedded
components are unrestricted. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Order
namespace TruthMines.Core.Geometry.EtaleMotives
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Existence of an honest regular sequence of the given length cutting
out the closed subscheme at this point of the ambient scheme. -/
def HasRegularEquationsAt (I : X.IdealSheafData) (x : X) (r : ℕ) : Prop :=
  ∃ l : List (X.presheaf.stalk x), l.length = r ∧
    RingTheory.Sequence.IsRegular (X.presheaf.stalk x) l ∧ Ideal.ofList l = definingIdealAt I x

theorem HasRegularEquationsAt.flat {I : Y.IdealSheafData} (j : X ⟶ Y) [AlgebraicGeometry.Flat j]
    [NoetherianSpace X] (x : X) {r : ℕ} (hr : HasRegularEquationsAt I (j x) r) :
    HasRegularEquationsAt (I.comap j) x r := by
  let A := Y.presheaf.stalk (j x)
  let B := X.presheaf.stalk x
  let u := (j.stalkMap x).hom
  let := u.toAlgebra
  let : IsLocalHom (algebraMap A B) := j.toLRSHom.prop x
  let : Module.Flat A B := AlgebraicGeometry.Flat.stalkMap j x
  let : Module.FaithfullyFlat A B := .of_flat_of_isLocalHom
  obtain ⟨l,hl,hreg,hi⟩ := hr
  refine ⟨l.map u,by simpa using hl,hreg.of_faithfullyFlat,?_⟩
  rw [← Ideal.map_ofList,hi,definingIdealAt_comap]

private theorem range_comap {I : Y.IdealSheafData} (j : X ⟶ Y)
    {x : X} (hx : x ∈ Set.range (I.comap j).subschemeι) :
    j x ∈ Set.range I.subschemeι := by
  rw [Scheme.IdealSheafData.range_subschemeι,Scheme.IdealSheafData.support_comap] at hx
  exact I.range_subschemeι.ge hx

theorem fieldDimension_bound_comap (j : X ⟶ Y) [LocallyOfFiniteType j]
    (s : Y ⟶ Spec (.of K)) [LocallyOfFiniteType s] {I : Y.IdealSheafData} {k : ℤ} {e : ℕ}
    (he : FibersOfPureDimension j e)
    (hZ : ∀ z : I.subscheme, (CycleDimensionFunction.ofField s).dim (I.subschemeι z) ≤ k)
    (z : (I.comap j).subscheme) :
    (CycleDimensionFunction.ofField (j ≫ s)).dim ((I.comap j).subschemeι z) ≤ k+e := by
  obtain ⟨y,hy⟩ := range_comap (I:=I) j (Set.mem_range_self z)
  exact (fieldDimension_le_base_add s he _).trans (add_le_add_left (hy ▸ hZ y) _)

theorem expectedRegular_flat (j : X ⟶ Y) [LocallyOfFiniteType j] [AlgebraicGeometry.Flat j]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    (s : Y ⟶ Spec (.of K)) [LocallyOfFiniteType s] {I : Y.IdealSheafData} {k : ℤ} {r e : ℕ}
    (he : FibersOfPureDimension j e)
    (hZ : ∀ z : I.subscheme, (CycleDimensionFunction.ofField s).dim (I.subschemeι z) ≤ k)
    (hr : RegularZeroAtExpectedPoints (.ofField s) k r I) :
    RegularZeroAtExpectedPoints (.ofField (j ≫ s)) (k+e) r (I.comap j) := by
  intro z _ hz
  let x := (I.comap j).subschemeι z
  obtain ⟨y,hy⟩ := range_comap (I:=I) j (Set.mem_range_self z)
  change I.subschemeι y = j x at hy
  have hb := fieldDimension_le_base_add s he x
  change (CycleDimensionFunction.ofField (j ≫ s)).dim x = k + e at hz
  have hd := hZ y
  have hyk : (CycleDimensionFunction.ofField s).dim (I.subschemeι y) = k := by
    rw [←hy] at hb; omega
  let δ := (CycleDimensionFunction.ofField s).onClosed I.subschemeι
  have hgen : y ∈ genericPoints I.subscheme := by
    apply (mem_genericPoints_iff_coheight_zero y).mpr
    apply IsMax.coheight_eq_zero
    apply isMax_iff_forall_not_lt.mpr
    intro t hyt
    have hh := δ.strictMono hyt
    change (CycleDimensionFunction.ofField s).dim (I.subschemeι y) <
      (CycleDimensionFunction.ofField s).dim (I.subschemeι t) at hh
    have ht := hZ t
    omega
  have hlocal : HasRegularEquationsAt I (j x) r := by
    rw [←hy]
    simpa only [HasRegularEquationsAt,definingIdealAt_subscheme] using hr y hgen hyk
  simpa only [HasRegularEquationsAt,x,definingIdealAt_subscheme] using hlocal.flat j x

end TruthMines.Core.Geometry.EtaleMotives
