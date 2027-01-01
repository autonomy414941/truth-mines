/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveLineParameterIdeal
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! The stalk ideal of the chart parameter is exactly the maximal ideal of the rational mark, and the quotient length giving its divisor multiplicity is one in every characteristic. -/

open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace HomogeneousLocalization IsLocalRing Order
open scoped Polynomial
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush.ProjectiveLine
universe u
variable (K : Type u) [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

def chartParamEquiv (b : Bool) : K[X] ≃+* Γ(lineScheme K,openOfChart K b) :=
  (chartEquiv K b).symm.trans (Proj.basicOpenIsoAway (grading K) _
    (MvPolynomial.isHomogeneous_X K b) zero_lt_one).commRingCatIsoToRingEquiv

theorem chartParamEquiv_apply (b : Bool) (a : K[X]) : chartParamEquiv K b a = chartParamMap K b a := rfl

theorem openChartIso_origin (b : Bool) :
    (openChartIso K b).hom (⟨mark K b,mark_in_chart K b⟩ : (openOfChart K b).toScheme) =
      originSection K default := by
  have h : (⟨mark K b,mark_in_chart K b⟩ : (openOfChart K b).toScheme) =
      (openChartIso K b).inv (originSection K default) := by
    apply Subtype.ext; rfl
  rw [h,← Scheme.Hom.comp_apply,Iso.inv_hom_id]; rfl

theorem chartIsAffine (b : Bool) : IsAffineOpen (openOfChart K b) :=
  Proj.isAffineOpen_basicOpen (grading K) _ (MvPolynomial.isHomogeneous_X K b) zero_lt_one

theorem origin_prime_chart (b : Bool) :
    ((chartIsAffine K b).primeIdealOf ⟨mark K b,mark_in_chart K b⟩).asIdeal =
      Ideal.span {chartParam K b} := by
  let p := (chartIsAffine K b).primeIdealOf ⟨mark K b,mark_in_chart K b⟩
  have hp : Ideal.comap (chartParamMap K b) p.asIdeal = Ideal.span {(Polynomial.X : K[X])} := by
    have h := openChartIso_origin K b
    rw [openChartIso_param] at h
    have h' := congrArg PrimeSpectrum.asIdeal h
    change Ideal.comap (chartParamMap K b) p.asIdeal = Ideal.comap (Polynomial.evalRingHom 0) (default : Spec (.of K)).asIdeal at h'
    rw [Scheme.default_asIdeal,← RingHom.ker_eq_comap_bot, Polynomial.ker_evalRingHom, map_zero,sub_zero] at h'
    exact h'
  have e := congrArg (Ideal.map (chartParamMap K b)) hp
  rw [Ideal.map_comap_of_surjective (chartParamMap K b) (chartParamEquiv K b).surjective,Ideal.map_span,Set.image_singleton] at e
  exact e

theorem originParameterIdeal_eq_maximal (b : Bool) :
    originParameterIdeal K b = maximalIdeal ((lineScheme K).presheaf.stalk (mark K b)) := by
  let U := openOfChart K b
  let p : U := ⟨mark K b,mark_in_chart K b⟩
  let T := (lineScheme K).presheaf.stalk (mark K b)
  let j := (lineScheme K).presheaf.germ U (mark K b) p.prop
  let : Algebra Γ(lineScheme K,U) T := j.hom.toAlgebra
  let : IsLocalization.AtPrime T ((chartIsAffine K b).primeIdealOf p).asIdeal :=
    (chartIsAffine K b).isLocalization_stalk p
  have h := IsLocalization.AtPrime.map_eq_maximalIdeal ((chartIsAffine K b).primeIdealOf p).asIdeal T
  rw [origin_prime_chart,Ideal.map_span,Set.image_singleton] at h
  exact h

/-- The coordinate section used in the parameter ideal gives exactly the
existing projective-line rational coordinate, not a second normalization. -/
theorem chartParam_genericGerm (b : Bool) :
    letI : Nonempty (openOfChart K b) := ⟨⟨mark K b,mark_in_chart K b⟩⟩
    (lineScheme K).germToFunctionField (openOfChart K b) (chartParam K b) = parameter K b := by
  let U := openOfChart K b
  let : Nonempty U := ⟨⟨mark K b,mark_in_chart K b⟩⟩
  let E := openChartIso K b
  let A := CommRingCat.of K[X]
  let v := CommRingCat.ofHom (chartParamMap K b)
  let j := chartMap K b
  have hc : (Scheme.ΓSpecIso A).inv ≫ E.hom.appTop = v ≫ U.topIso.inv := by
    change (Scheme.ΓSpecIso A).inv ≫ (openChartIso K b).hom.appTop = _
    rw [openChartIso_param, Scheme.Hom.comp_appTop, Scheme.Opens.toSpecΓ_appTop]
    simp only [A,v,U,Scheme.ΓSpecIso_naturality_assoc, Iso.inv_hom_id_assoc]
  have hf : v ≫ U.topIso.inv ≫ E.inv.appTop = (Scheme.ΓSpecIso A).inv := by
    rw [← Category.assoc, ← hc, Category.assoc, ← Scheme.Hom.comp_appTop, E.inv_hom_id]
    simp [A,affineScheme]
  have hU : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := fun x _ ↦ x.property
  have hι : U.ι.appLE U ⊤ hU = U.topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    rfl
  have hx : (⊤ : (affineScheme K).Opens) ≤ E.inv ⁻¹ᵁ ⊤ := by simp
  have hi : E.inv.appLE ⊤ ⊤ hx = E.inv.appTop := by simp [Scheme.Hom.appLE]
  have hj : (⊤ : (affineScheme K).Opens) ≤ j ⁻¹ᵁ U := fun x _ ↦ (E.inv x).property
  have hr : j.appLE U ⊤ hj = U.topIso.inv ≫ E.inv.appTop := by
    change (E.inv ≫ U.ι).appLE U ⊤ _ = _
    have he := Scheme.Hom.appLE_comp_appLE E.inv U.ι U ⊤ ⊤ hU hx
    rw [hι,hi] at he
    exact he.symm
  have hval : j.appLE U ⊤ hj (chartParam K b) = (Scheme.ΓSpecIso A).inv Polynomial.X := by
    rw [hr]
    exact congrArg (fun f : A ⟶ Γ(affineScheme K, ⊤) ↦ f Polynomial.X) hf
  apply (openFunctionFieldIso j).hom.hom.injective
  rw [restrict_parameter]
  let : Nonempty (⊤ : (affineScheme K).Opens) := ⟨⟨affineOrigin K,trivial⟩⟩
  let x := affineOrigin K
  have hy : j x ∈ U := hj (x := x) trivial
  have hv := (affineScheme K).presheaf.germ_res_apply (homOfLE hj) x trivial (j.app U (chartParam K b))
  change functionFieldMapOfGeneric j (genericPoint_eq_of_isOpenImmersion j) ((lineScheme K).germToFunctionField U (chartParam K b)) = affineParameter K
  rw [← (lineScheme K).algebraMap_germ_eq_germToFunctionField hy, functionFieldMapOfGeneric_algebraMap,
    Scheme.Hom.germ_stalkMap_apply]
  change (affineScheme K).presheaf.germ ⊤ x trivial (j.appLE U ⊤ hj (chartParam K b)) = _ at hv
  rw [← hv,hval]
  exact (affineScheme K).algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := x) trivial _

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush.ProjectiveLine
