/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.CuspidalModel
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalSummand
public import TruthMines.Core.NumberTheory.Automorphic.Spherical.AdelicParameter
public import TruthMines.Core.NumberTheory.Automorphic.Spherical.MinusculeCharacter
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.CasselmanShalika

/-! # True spherical Hecke equations on global Whittaker periods -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Set NumberField _root_.MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.CompactOpenHecke
open TruthMines.Core.NumberTheory.Automorphic.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open scoped Classical BigOperators

namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- An element with trivial component at a given place commutes with
the actual single-place image, including noncompact matrices. -/
theorem placeGLEmbed_commutes_of_eval_one (v : Place K) (g : (AdelicGL (n+1) K))
    (hg : adelicGLEval (n+1) v g=1) (x : PlaceGL (n+1) v) :
    Commute (placeGLEmbed (n+1) v x) g := by
  apply (adelicGLRestrictedProductEquiv (n+1) K).injective
  apply Subtype.ext
  funext w
  change adelicGLEval (n+1) w (placeGLEmbed (n+1) v x*g)=
    adelicGLEval (n+1) w (g*placeGLEmbed (n+1) v x)
  rw [map_mul,map_mul]
  rcases eq_or_ne w v with rfl | h
  · rw [adelicGLEval_placeGLEmbed_same,hg,one_mul,mul_one]
  · rw [adelicGLEval_placeGLEmbed_ne (n+1) h,one_mul,mul_one]

namespace FixedCusp
variable {n : ℕ} (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (χ : Multiplicative ℝ→*Circle)

/-- Evaluation of the actual Whittaker transform is linear on the genuine
square-integrable fixed-character space, with no continuity premise on
the corresponding Hilbert functional. -/
def whittakerAt (g : (AdelicGL (n+1) K)) : (squareCuspWithCharacter χ μ)→ₗ[ℂ] ℂ :=
  (LinearMap.proj g).comp
    ((globalWhittakerFunctionSubmodule (n+1) K).subtype.comp
      ((cuspidalWhittakerTransform (n+1) K).comp
        ((squareIntegrableCusp μ).subtype.comp (squareCuspWithCharacter χ μ).subtype)))

omit [μ.IsHaarMeasure] in
@[simp] theorem whittakerAt_apply (g : (AdelicGL (n+1) K)) (f : (squareCuspWithCharacter χ μ)) :
    whittakerAt μ χ g f=globalWhittakerCoeff f.val.val.val g := rfl

/-- Actual hyperspecial invariance on the Petersson vector implies the
pointwise right invariance of the original global cusp function. -/
theorem function_right_fixed (f : (squareCuspWithCharacter χ μ)) (a : (AdelicGL (n+1) K))
    (ha : (cuspHilbertAction μ (Nat.succ_pos n) χ) a (cuspidalPeterssonVector χ μ f)=cuspidalPeterssonVector χ μ f) :
    ∀ g, f.val.val.val (g*a)=f.val.val.val g := by
  obtain ⟨h,hh,hvec⟩ := cuspHilbertAction_intertwines (Nat.succ_pos n) χ μ f a
  have hhf : h=f :=
    centralCuspToL2_injective (Nat.succ_pos n) χ μ (congrArg Subtype.val (hvec.trans ha))
  simpa only [hhf] using fun g=>(hh g).symm

theorem whittaker_right_fixed (f : (squareCuspWithCharacter χ μ)) (a : (AdelicGL (n+1) K))
    (ha : (cuspHilbertAction μ (Nat.succ_pos n) χ) a (cuspidalPeterssonVector χ μ f)=cuspidalPeterssonVector χ μ f) :
    ∀ g,globalWhittakerCoeff f.val.val.val (g*a)=globalWhittakerCoeff f.val.val.val g := by
  intro g
  rw [←globalWhittakerCoeff_mulRight,show (fun x=>f.val.val.val (x*a))=f.val.val.val
    from funext (function_right_fixed μ χ f a ha)]

variable (S : ClosedSubmodule ℂ (cuspHilbert μ))
variable (hS : ∀ g x,x∈S→(cuspHilbertAction μ (Nat.succ_pos n) χ) g x∈S)

/-- Read the finite minuscule Hecke coset sum on the actual Whittaker
period of the smooth representative of a Petersson vector. -/
theorem minusculeWhittaker_cosetSum (v : FinPlace K) (α : Fin (n+1)→ℂˣ)
    (ha : IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S) (cuspidalSummandAction μ χ S hS) v (SatakeParameter.ofInducingValues α))
    (f : (squareCuspWithCharacter χ μ)) (hf : cuspidalPeterssonVector χ μ f∈S)
    (hfixed : ∀ k : Hyperspecial (n+1) v,
      (cuspHilbertAction μ (Nat.succ_pos n) χ) (placeGLEmbed (n+1) (.fin v) k) (cuspidalPeterssonVector χ μ f)=cuspidalPeterssonVector χ μ f)
    (g : (AdelicGL (n+1) K)) (I : Finset (Fin (n+1))) :
    (∑ c ∈ (sphericalCosetSupport_finite v (minusculeDiagonal v I)).toFinset,
      globalWhittakerCoeff f.val.val.val (g*placeGLEmbed (n+1) (.fin v) (Quotient.out c))) =
      ((residueCardSqrt v : ℂ)^(I.card*((n+1)-I.card))*minusculeEulerCoefficient α I.card)*
        globalWhittakerCoeff f.val.val.val g := by
  classical
  let x : S := ⟨cuspidalPeterssonVector χ μ f,hf⟩
  let xf : hilbertFixed ((cuspidalSummandAction μ χ S hS).comp (placeGLEmbed (n+1) (.fin v))) (Hyperspecial (n+1) v) :=
    ⟨x,fun k=>Subtype.ext (hfixed k)⟩
  let a := minusculeDiagonal v I
  let D := (sphericalCosetSupport_finite v a).toFinset
  let e : ℂ := (residueCardSqrt v : ℂ)^(I.card*((n+1)-I.card))*minusculeEulerCoefficient α I.card
  have hcos := ha.cosetSum a xf
  rw [parameterCharacter_minuscule] at hcos
  choose ft hfun hvec using fun h : (AdelicGL (n+1) K)=>cuspHilbertAction_intertwines (Nat.succ_pos n) χ μ f h
  have hsum : (∑ c ∈ D,ft (placeGLEmbed (n+1) (.fin v) (Quotient.out c)))=e • f := by
    apply centralCuspToL2_injective (Nat.succ_pos n) χ μ
    rw [map_sum,map_smul]
    have h := congrArg (fun y : S=>y.val.val) hcos
    simp only [Submodule.coe_sum,Submodule.coe_smul] at h
    change (∑ c ∈ D,((cuspHilbertAction μ (Nat.succ_pos n) χ) (placeGLEmbed (n+1) (.fin v) (Quotient.out c))
        (cuspidalPeterssonVector χ μ f)).val)=e • (cuspidalPeterssonVector χ μ f).val at h
    simp_rw [←hvec,cuspidalPeterssonVector] at h
    exact h
  have hw := congrArg (whittakerAt μ χ g) hsum
  rw [map_sum,map_smul] at hw
  simp only [whittakerAt_apply,smul_eq_mul] at hw
  have hterm (h : (AdelicGL (n+1) K)) : globalWhittakerCoeff (ft h).val.val.val g=
      globalWhittakerCoeff f.val.val.val (g*h) := by
    rw [show (ft h).val.val.val=(fun x=>f.val.val.val (x*h)) from funext (hfun h),
      globalWhittakerCoeff_mulRight]
  simp_rw [hterm] at hw
  exact hw

/-- The actual one-place slice of a global cuspidal Whittaker function. -/
def localWhittakerSlice (v : FinPlace K) (f : (squareCuspWithCharacter χ μ)) (g : (AdelicGL (n+1) K)) (x : FinitePlaceGL (n+1) v) : ℂ :=
  globalWhittakerCoeff f.val.val.val (g*placeGLEmbed (n+1) (.fin v) x)

/-- At a genuine unramified place, the slice is a real spherical
Whittaker Hecke eigenfunction with the intrinsic Satake parameter;
the conclusion does not depend on a chosen principal series model. -/
theorem localWhittakerSlice_spherical (v : FinPlace K) (α : Fin (n+1)→ℂˣ)
    (ha : IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S) (cuspidalSummandAction μ χ S hS) v (SatakeParameter.ofInducingValues α))
    (f : (squareCuspWithCharacter χ μ)) (hf : cuspidalPeterssonVector χ μ f∈S)
    (hfixed : ∀ k : Hyperspecial (n+1) v,
      (cuspHilbertAction μ (Nat.succ_pos n) χ) (placeGLEmbed (n+1) (.fin v) k) (cuspidalPeterssonVector χ μ f)=cuspidalPeterssonVector χ μ f)
    (g : (AdelicGL (n+1) K)) (hg : adelicGLEval (n+1) (.fin v) g=1) :
    IsSphericalWhittaker v (StandardCharacter.standardGenericCharacter v)
      (localWhittakerSlice μ χ v f g) ∧
      HasMinusculeEigenvalues v α (localWhittakerSlice μ χ v f g) := by
  constructor
  · constructor
    · intro u x
      let j := finitePlaceInversionEmbed (n+1) v u
      change globalWhittakerCoeff f.val.val.val (g*placeGLEmbed (n+1) (.fin v) (u.val*x))=_
      rw [map_mul,←mul_assoc,
        (placeGLEmbed_commutes_of_eval_one (.fin v) g hg u.val).eq.symm,mul_assoc]
      have hleft := (cuspidalWhittakerTransform (n+1) K f.val.val).property.2 j
        (g*placeGLEmbed (n+1) (.fin v) x)
      change globalWhittakerCoeff f.val.val.val (j.val*(g*placeGLEmbed (n+1) (.fin v) x)) =
        (globalGenericChar (n+1) K j : ℂ)*globalWhittakerCoeff f.val.val.val (g*placeGLEmbed (n+1) (.fin v) x) at hleft
      have hchar := DFunLike.congr_fun (globalGenericChar_comp_finitePlaceInversionEmbed (n+1) v) u
      change globalGenericChar (n+1) K j=StandardCharacter.standardGenericCharacter v u at hchar
      rw [hchar] at hleft
      exact hleft
    · intro k x
      change globalWhittakerCoeff f.val.val.val (g*placeGLEmbed (n+1) (.fin v) (x*k.val))=_
      rw [map_mul,←mul_assoc]
      exact whittaker_right_fixed μ χ f _ (hfixed k) _
  · intro I x
    unfold localWhittakerSlice
    simp_rw [map_mul,←mul_assoc]
    exact minusculeWhittaker_cosetSum μ χ S hS v α ha f hf hfixed (g*placeGLEmbed (n+1) (.fin v) x) I

end FixedCusp
end TruthMines.Core.NumberTheory.Automorphic.Global
end
