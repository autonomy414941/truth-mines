/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.SimultaneousMeromorphicFrame
public import TruthMines.Core.Geometry.EtaleMotives.CartierAssociatedCycle
public import Mathlib.AlgebraicGeometry.FunctionField

/-! # Moving prescribed Cartier germs in one affine chart
The rational multiplier belongs to the function field of the entire scheme;
the chart only separates the finitely many height-one local rings. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme Order TopCat
open scoped Classical
namespace TruthMines.Core.Geometry.EtaleMotives
universe u
variable {X : Scheme.{u}} [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem inChart_unit {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] [IsFractionRing Γ(X,U) X.functionField] (x : U)
    (q : X.functionFieldˣ)
    (hq : isLocalFractionUnit (hU.primeIdealOf x) q.val) : q ∈ stalkRationalUnits X x.val := by
  let R := Γ(X,U)
  let A := X.presheaf.stalk x.val
  let p := hU.primeIdealOf x
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U,hU⟩
  letI := Presheaf.algebra_section_stalk X.presheaf x
  have := hU.isLocalization_stalk x
  obtain ⟨a,b,_,_,he,hp⟩ := avoid_primes_fraction q.val q.ne_zero {p} (Set.finite_singleton p)
    (by simpa [p] using hq)
  have ha := (IsLocalization.AtPrime.isUnit_to_map_iff A p.asIdeal a).mpr (hp p (by simp)).1
  have hb := (IsLocalization.AtPrime.isUnit_to_map_iff A p.asIdeal b).mpr (hp p (by simp)).2
  refine ⟨ha.unit / hb.unit,?_⟩
  change Units.map (algebraMap A X.functionField).toMonoidHom (ha.unit/hb.unit) = q
  rw [map_div]
  apply Units.ext
  rw [Units.val_div_eq_div_val]
  change (algebraMap A X.functionField) ha.unit.val / (algebraMap A X.functionField) hb.unit.val = q.val
  rw [ha.unit_spec,hb.unit_spec,← IsScalarTower.algebraMap_apply R A X.functionField,
    ← IsScalarTower.algebraMap_apply R A X.functionField]
  exact he

/-- One rational multiplier simultaneously makes all prescribed Cartier germs
trivial, whenever those finitely many codimension-one points occur in one
affine chart. No regularity, normality or infinite-field assumption is used. -/
theorem cartier_moveAway_on_commonAffine (D : cartierDivisors X) (P : Finset X)
    (hcodim : ∀ x ∈ P, coheight x = 1) {U : X.Opens} (hU : IsAffineOpen U)
    (hcover : ∀ x ∈ P, x ∈ U) :
    ∃ q : X.functionFieldˣ, ∀ x ∈ P, (D / principalCartier X q).val x = 1 := by
  classical
  rcases P.eq_empty_or_nonempty with rfl | hNE
  · exact ⟨1,by simp⟩
  obtain ⟨x₀,h₀⟩ := hNE
  letI : Nonempty U := ⟨⟨x₀,hcover _ h₀⟩⟩
  let R := Γ(X,U)
  letI : IsFractionRing R X.functionField := functionField_isFractionRing_of_isAffineOpen X U hU
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U,hU⟩
  let ix (x : P) : U := ⟨x.val,hcover _ x.prop⟩
  let p (x : P) := hU.primeIdealOf (ix x)
  let S := P.attach.image p
  have hs (j) (hj : j ∈ S) : j.asIdeal.height = 1 := by
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hj
    letI := Presheaf.algebra_section_stalk X.presheaf (ix x)
    have := hU.isLocalization_stalk (ix x)
    have he := IsLocalization.AtPrime.ringKrullDim_eq_height (p x).asIdeal (X.presheaf.stalk (ix x))
    rw [ringKrullDim_stalk_eq_coheight] at he
    have hc : coheight ((ix x).val) = 1 := hcodim x.val x.prop
    rw [hc] at he
    exact_mod_cast he.symm
  have hh (j : S) : ∃ g, D.val (hU.fromSpec j.val) = principalCartierGerm X (hU.fromSpec j.val) g := by
    obtain ⟨V,hV,g,hg⟩ := D.prop (hU.fromSpec j.val)
    exact ⟨g,hg _ hV⟩
  choose g hg using hh
  obtain ⟨q,hq⟩ := exists_common_meromorphic_frame (R := R) S hs g
  refine ⟨q,fun x hx ↦ ?_⟩
  let i : P := ⟨x,hx⟩
  let j : S := ⟨p i,Finset.mem_image.mpr ⟨i,Finset.mem_attach _ _,rfl⟩⟩
  have hm := inChart_unit hU (ix i) (q/g j)
    (by simpa only [div_eq_mul_inv,Units.val_mul,Units.val_inv_eq_inv_val] using hq j)
  have hqg : principalCartierGerm X x (q/g j) = 1 := (QuotientGroup.eq_one_iff _).mpr hm
  rw [map_div,div_eq_one] at hqg
  have hloc := hg j
  have he : hU.fromSpec j.val = x := hU.fromSpec_primeIdealOf (ix i)
  rw [he] at hloc
  exact div_eq_one.mpr (hloc.trans hqg.symm)

end TruthMines.Core.Geometry.EtaleMotives
