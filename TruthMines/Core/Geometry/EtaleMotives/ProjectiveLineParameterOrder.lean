/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveLineParameterIdeal
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! The stalk ideal of the chart parameter is exactly the maximal ideal of the rational mark, and the quotient length giving its divisor multiplicity is one in every characteristic. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace HomogeneousLocalization IsLocalRing Order
open scoped Polynomial
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
@[expose] public noncomputable section
namespace TruthMines.Core.Geometry.EtaleMotives.ChowPush.ProjectiveLine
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

theorem mark_coheight_one (b : Bool) : coheight (mark K b) = 1 := by
  by_contra h
  have hh := order_own_chart K b (affineOrigin K)
  rw [(lineScheme K).ord_eq_zero_of_coheight_neq_one h] at hh
  simp at hh

theorem chartParam_stalk_order_one (b : Bool) :
    Ring.ord ((lineScheme K).presheaf.stalk (mark K b))
      ((lineScheme K).presheaf.germ _ (mark K b) (mark_in_chart K b) (chartParam K b)) = 1 := by
  rw [Ring.ord,show Ideal.span {_} = maximalIdeal _ from originParameterIdeal_eq_maximal K b]
  rw [Module.length_eq_one_iff,isSimpleModule_iff_isCoatom,← Ideal.isMaximal_def]
  infer_instance

def chartParamFunction (b : Bool) : (lineScheme K).functionField := by
  letI : Nonempty (openOfChart K b) := ⟨⟨mark K b,mark_in_chart K b⟩⟩
  exact (lineScheme K).germToFunctionField (openOfChart K b) (chartParam K b)

theorem chartParamFunction_order_one (b : Bool) :
    (lineScheme K).ord (chartParamFunction K b) (mark K b) = 1 := by
  let U := openOfChart K b
  let P := mark K b
  let T := (lineScheme K).presheaf.stalk P
  let v : T := (lineScheme K).presheaf.germ U P (mark_in_chart K b) (chartParam K b)
  let : Nonempty U := ⟨⟨P,mark_in_chart K b⟩⟩
  have hv : v ≠ 0 := (map_ne_zero_iff _ (germ_injective_of_isIntegral _ P (mark_in_chart K b))).mpr (chartParam_ne_zero K b)
  have hf : chartParamFunction K b ≠ 0 := (map_ne_zero_iff _ ((lineScheme K).germToFunctionField_injective U)).mpr (chartParam_ne_zero K b)
  have h1 := mark_coheight_one K b
  let : Ring.KrullDimLE 1 T := krullDimLE_of_coheight_le h1.le
  apply ((lineScheme K).ord_eq_iff h1 hf).mpr
  have he : chartParamFunction K b = algebraMap T (lineScheme K).functionField v :=
    ((lineScheme K).algebraMap_germ_eq_germToFunctionField (x := P) (mark_in_chart K b) (chartParam K b)).symm
  change Ring.ordFrac T (chartParamFunction K b) = WithZero.exp 1
  rw [he,Ring.ordFrac_eq_ord _ hv]
  have hv' : v ∈ nonZeroDivisors T := mem_nonZeroDivisors_of_ne_zero hv
  simp [Ring.ordMonoidWithZeroHom,hv',show Ring.ord T v = 1 from chartParam_stalk_order_one K b]
  rfl

end TruthMines.Core.Geometry.EtaleMotives.ChowPush.ProjectiveLine
