/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.ProperCartierProjection
public import TruthMines.Core.Geometry.EtaleMotives.CartierZeroFundamental
public import TruthMines.Core.Geometry.EtaleMotives.AffineIdealSheafPullback
public import TruthMines.Core.Geometry.EtaleMotives.ProperCycleRestriction
public import TruthMines.Core.AlgebraicGeometry.Blowup.Effective

/-! # The proper projection formula on the actual effective Cartier scheme -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TruthMines.Core.Geometry.EtaleMotives
open TruthMines.Core.Geometry.EtaleMotives.ChowPush
namespace TruthMines.Core.AlgebraicGeometry.Blowup
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
  [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]

/-- Recover each coefficient of the fundamental cycle, including multiplicity,
from any regular local equation on an affine neighbourhood. -/
private theorem closedCoefficient {T : Scheme.{u}} [IsIntegral T] [AlgebraicGeometry.IsNoetherian T]
    (I : T.IdealSheafData) (x : T) (U : T.affineOpens) (hx : x ∈ U.val) (a : Γ(T,U.val))
    (ea : I.ideal U = Ideal.span {a}) (u : T.functionFieldˣ)
    (hu : algebraMap (T.presheaf.stalk x) T.functionField (T.presheaf.germ U x hx a) = u.val) :
    closedSubschemeCycle I x = principalCycle u.val x := by
  rw [closedSubschemeCycle_local_eq I x U hx a ea]
  change _ = T.ord u.val x
  rw [← hu]
  have hn : T.presheaf.germ U x hx a ≠ 0 := by
    intro hz; rw [hz,map_zero] at hu; exact u.ne_zero hu.symm
  by_cases hc : Order.coheight x = 1
  · exact (ord_of_local_equation hc hn).symm
  · rw [T.ord_eq_zero_of_coheight_neq_one hc]
    suffices e : (Module.length (T.presheaf.stalk x)
        (T.presheaf.stalk x ⧸ Ideal.span {T.presheaf.germ U x hx a})).toNat = 0 by simp [e]
    by_contra h
    have hd := principal_finite_multiplicity_dimension hn h
    rw [ringKrullDim_stalk_eq_coheight] at hd
    exact hc (by exact_mod_cast hd)

omit [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y] in
private theorem pullLocal {f : Y ⟶ X} (hf : f (genericPoint Y) = genericPoint X)
    (y : Y) (U : X.Opens) (V : Y.Opens) (h : V ≤ f ⁻¹ᵁ U) (hy : y ∈ V) (a : Γ(X,U)) :
    functionFieldMapOfGeneric f hf
      (algebraMap (X.presheaf.stalk (f y)) X.functionField (X.presheaf.germ U (f y) (h hy) a)) =
    algebraMap (Y.presheaf.stalk y) Y.functionField (Y.presheaf.germ V y hy (f.appLE U V h a)) := by
  rw [functionFieldMapOfGeneric_algebraMap,Scheme.Hom.germ_stalkMap_apply]
  apply congrArg (@algebraMap (Y.presheaf.stalk y) Y.functionField _ _ (stalkFunctionFieldAlgebra Y y))
  exact (Y.presheaf.germ_res_apply (homOfLE h) y hy (f.app U a)).symm

variable {k : Type u} [Field k] (f : Y ⟶ X) [IsProper f] [IsDominant f]
  (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]

theorem proper_closedCartierCycle (I : X.IdealSheafData)
    (hI : ∀ x : X, ∃ (U : X.affineOpens) (_ : x ∈ U.val) (a : Γ(X,U.val)),
      I.ideal U = Ideal.span {a} ∧ a ≠ 0) :
    overPush f s (closedSubschemeCycle (I.comap f)) =
      f.residueDegree (genericPoint Y) • closedSubschemeCycle I := by
  classical
  let hf := map_generic_of_dominant f
  ext x
  obtain ⟨U,hx,a,ea,ha⟩ := hI x
  let : Nonempty U.val := ⟨⟨x,hx⟩⟩
  let q : X.functionFieldˣ := Units.mk0 (X.germToFunctionField U.val a)
    ((map_ne_zero_iff _ (X.germToFunctionField_injective U.val)).mpr ha)
  have hy : closedSubschemeCycle I x = principalCycle q.val x :=
    closedCoefficient I x U hx a ea q (X.algebraMap_germ_eq_germToFunctionField hx a)
  let F := functionFieldMapOfGeneric f hf
  let v := rationalUnitPull f hf q
  have hY (y : Y) (e : f y = x) : closedSubschemeCycle (I.comap f) y = principalCycle v.val y := by
    have hxy : y ∈ f ⁻¹ᵁ U.val := by change f y ∈ U.val; simpa only [e] using hx
    obtain ⟨V,hV,hyV,hle⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens hxy
    let b := f.appLE U.val V hle a
    refine closedCoefficient (I.comap f) y ⟨V,hV⟩ hyV b ?_ v ?_
    · rw [ideal_comap_chart f I U ⟨V,hV⟩ hle,ea,Ideal.map_span,Set.image_singleton]
    · change _ = F (X.germToFunctionField U.val a)
      rw [← X.algebraMap_germ_eq_germToFunctionField (U := U.val) (x := f y) (hle hyV) a]
      exact (pullLocal hf y U.val V hle hyV a).symm
  have H := proper_cartierWeil_pull f s (principalCartier X q)
  rw [pullCartierDivisor_principal,cartierWeilCycle_principal,cartierWeilCycle_principal,
    field_mapCoeff_eq_residueDegree] at H
  let d := f.residueDegree (genericPoint Y)
  let m := AlgebraicCycle.mapCoeff f (CycleDimensionFunction.ofField (f ≫ s)).dim
    (CycleDimensionFunction.ofField s).dim
  change (∑ᶠ y ∈ f ⁻¹' {x}, closedSubschemeCycle (I.comap f) y * (m y : ℤ)) = d • closedSubschemeCycle I x
  rw [hy]
  have HH := congrArg (fun c : AlgebraicCycle X ℤ ↦ c x) H
  change (∑ᶠ y ∈ f ⁻¹' {x}, principalCycle v.val y * (m y : ℤ)) = d • principalCycle q.val x at HH
  rw [←HH,← finsum_set_coe_eq_finsum_mem,← finsum_set_coe_eq_finsum_mem]
  exact finsum_congr fun y ↦ congrArg (fun z : ℤ ↦ z * (m y.val : ℤ)) (hY y.val y.prop)

omit [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] in
/-- An effective Cartier ideal as given by an arbitrary affine presentation
has ordinary affine-open local equations for its actual ideal sheaf. -/
private theorem localEquation (I : X.IdealSheafData) (hI : IsEffectiveCartierIdeal I) (x : X) :
    ∃ (U : X.affineOpens) (_ : x ∈ U.val) (a : Γ(X,U.val)), I.ideal U = Ideal.span {a} ∧ a ≠ 0 := by
  obtain ⟨A,hA⟩ := hI
  let i := A.idx x
  let j := A.f i
  have hx : x ∈ j.opensRange := A.covers x
  obtain ⟨t,ht,et⟩ := hA i
  let U : X.affineOpens := ⟨j.opensRange,isAffineOpen_opensRange j⟩
  let e : Spec Γ(X,U.val) ≅ Spec (A.X i) := U.prop.isoSpec.symm ≪≫ j.isoOpensRange.symm
  have ej : e.hom ≫ j = U.prop.fromSpec := by
    change (U.prop.isoSpec.inv ≫ j.isoOpensRange.inv) ≫ j = U.prop.fromSpec
    rw [Category.assoc,j.isoOpensRange_inv_comp]
    rfl
  let φ := Spec.preimage e.hom
  let ψ := Spec.preimage e.inv
  have inv : φ ≫ ψ = 𝟙 _ := by simp [φ,ψ,←Spec.preimage_comp]
  have hi : Function.Injective φ := by
    intro a b he
    have hh := congrArg (fun c ↦ ψ c) he
    change (φ ≫ ψ) a = (φ ≫ ψ) b at hh
    simpa only [inv,CommRingCat.id_apply] using hh
  obtain ⟨w,ew⟩ := (show x ∈ Set.range j from hx)
  have : Nontrivial (A.X i) := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨w⟩
  refine ⟨U,⟨w,ew⟩,φ t,?_,(map_ne_zero_iff φ.hom hi).mpr (nonZeroDivisors.ne_zero ht)⟩
  rw [← centerOnSpec_fromSpec I U,←ej,centerOnSpec_comp,et,Ideal.map_span,Set.image_singleton]
/-- The proper transform formula for the effective Cartier ideal at the level
of the scheme-theoretic zero cycle, before imposing rational equivalence. -/
theorem proper_effectiveCartierCycle (I : X.IdealSheafData) (hI : IsEffectiveCartierIdeal I) :
    overPush f s (closedSubschemeCycle (I.comap f)) =
      f.residueDegree (genericPoint Y) • closedSubschemeCycle I :=
  proper_closedCartierCycle f s I (localEquation I hI)

end TruthMines.Core.AlgebraicGeometry.Blowup
end
