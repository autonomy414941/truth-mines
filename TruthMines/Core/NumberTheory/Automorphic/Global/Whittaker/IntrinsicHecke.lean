/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.IntrinsicHeckeBasic
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalSummand
public import TruthMines.Core.NumberTheory.Automorphic.Spherical.AdelicParameter
public import TruthMines.Core.NumberTheory.Automorphic.Spherical.MinusculeCharacter
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.SchurShape

/-! # True spherical Hecke equations on global Whittaker periods -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000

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

/-- Lift the minuscule identity from the invariant closed subspace to
the ambient Hilbert representation. Work with an abstract ambient space
before specializing to the nested Petersson quotient. -/
private theorem closedAction_minuscule_sum
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (R : AdelicGL (n+1) K→*(V→L[ℂ] V)) (S : ClosedSubmodule ℂ V)
    (hS : ∀ g x,x∈S→R g x∈S)
    (v : FinPlace K) (α : Fin (n+1)→ℂˣ)
    (ha : IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S) (closedAction R S hS) v
      (SatakeParameter.ofInducingValues α))
    (x : V) (hxS : x∈S)
    (hxK : ∀ k : Hyperspecial (n+1) v,R (placeGLEmbed (n+1) (.fin v) k.val) x=x)
    (I : Finset (Fin (n+1))) :
    (∑ c∈(sphericalCosetSupport_finite v (minusculeDiagonal v I)).toFinset,
      R (placeGLEmbed (n+1) (.fin v) (Quotient.out c)) x)=
      ((residueCardSqrt v : ℂ)^(I.card*((n+1)-I.card))*minusculeEulerCoefficient α I.card) • x := by
  classical
  let σ : AdelicGL (n+1) K→*(S→L[ℂ] S) := closedAction R S hS
  let x' : S := ⟨x,hxS⟩
  let j := placeGLEmbed (n+1) (.fin v)
  let H := Hyperspecial (n+1) v
  let P : Submodule ℂ S := hilbertFixed (E:=S) (G:=FinitePlaceGL (n+1) v) (σ.comp j) H
  have hxP : x'∈P := by
    change ∀ k : H,σ (j k.val) x'=x'
    exact fun k=>Subtype.ext (hxK k)
  let y : P := ⟨x',hxP⟩
  have hcos := IsAdelicSatakeParameter.cosetSum (K:=K) (n:=n) (E:=S) (ρ:=σ)
    (v:=v) (a:=SatakeParameter.ofInducingValues α) ha (minusculeDiagonal v I) y
  rw [parameterCharacter_minuscule] at hcos
  have h := congrArg S.toSubmodule.subtype hcos
  rw [map_sum,map_smul] at h
  exact h

namespace FixedCusp
variable {n : ℕ} (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (χ : Multiplicative ℝ→*Circle)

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
  let D := (sphericalCosetSupport_finite v (minusculeDiagonal v I)).toFinset
  let h := fun c : FinitePlaceGL (n+1) v ⧸ Hyperspecial (n+1) v=>
    placeGLEmbed (n+1) (.fin v) (Quotient.out c)
  let e : ℂ := (residueCardSqrt v : ℂ)^(I.card*((n+1)-I.card))*minusculeEulerCoefficient α I.card
  have hp : (∑ c∈D,cuspHilbertAction μ (Nat.succ_pos n) χ (h c)
      (cuspidalPeterssonVector χ μ f))=e • cuspidalPeterssonVector χ μ f :=
    closedAction_minuscule_sum (K:=K) (n:=n) (V:=cuspHilbert μ)
      (cuspHilbertAction μ (Nat.succ_pos n) χ) S hS v α ha
      (cuspidalPeterssonVector χ μ f) hf hfixed I
  exact whittaker_sum_of_petersson_sum μ χ f D h e hp g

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
