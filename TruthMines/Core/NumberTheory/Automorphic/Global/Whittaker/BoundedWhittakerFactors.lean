/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.BoundedCuspidalSeeds
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.IntrinsicFactorization

/-! # Intrinsic good-place factors in the genuine Banach constituent

Normalize intrinsic spherical factors in the bounded cuspidal realization.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField Set Filter Topology _root_.MeasureTheory
open scoped Classical BoundedContinuousFunction ENNReal
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.RepresentationTheory
open TruthMines.Core.NumberTheory.Automorphic.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "G" => AdelicGL (n+1) K
variable (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (χ : Multiplicative ℝ→*Circle) (S : ClosedSubmodule ℂ (cuspHilbert μ))
local notation "B" => boundedConstituent χ μ S
variable (hS : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ) S)
local notation "ρ" => boundedConstituentAction χ μ (Nat.succ_pos n) S hS

/-- Genuinely bounded evaluation, now on the actual chosen constituent. -/
def boundedWhittakerAt (g : G) : B→L[ℂ] ℂ :=
  (BoundedContinuousFunction.evalCLM (β:=ℂ) ℂ g).comp
    (boundedWhittakerTransform.comp (boundedConstituent χ μ S).toSubmodule.subtypeL)

@[simp] theorem boundedWhittakerAt_apply (g : G) (f : B) :
    boundedWhittakerAt μ χ S g f=globalWhittakerCoeff f.val.val g := rfl

theorem boundedWhittakerAt_translate (g a : G) (f : B) :
    boundedWhittakerAt μ χ S g (ρ a f)=boundedWhittakerAt μ χ S (g*a) f :=
  globalWhittakerCoeff_mulRight f.val.val a g

variable (good : Set (FinPlace K))
variable (U : (v : good)→FinitePlaceGL (n+1) v.val→ℂ)

/-- Local multipliers are intersections of kernels of bounded evaluation differences. -/
def whittakerFactorClosed : ClosedSubmodule ℂ B :=
  ⨅ (v : good) (g : G) (_ : adelicGLEval (n+1) (.fin v.val) g=1)
    (x : FinitePlaceGL (n+1) v.val),
    ClosedSubmodule.comap
      (boundedWhittakerAt μ χ S (g*placeGLEmbed (n+1) (.fin v.val) x) -
        U v x • boundedWhittakerAt μ χ S g) ⊥

theorem mem_whittakerFactorClosed_iff (f : B) :
    f∈whittakerFactorClosed μ χ S good U ↔
      ∀ (v : good) (g : G),adelicGLEval (n+1) (.fin v.val) g=1→
        ∀ x : FinitePlaceGL (n+1) v.val,
          boundedWhittakerAt μ χ S (g*placeGLEmbed (n+1) (.fin v.val) x) f =
            boundedWhittakerAt μ χ S g f*U v x := by
  simp only [whittakerFactorClosed,ClosedSubmodule.mem_iInf,ClosedSubmodule.mem_comap,
    ClosedSubmodule.mem_bot,_root_.sub_apply,_root_.smul_apply,
    smul_eq_mul,sub_eq_zero,mul_comm]

set_option maxHeartbeats 900000 in
theorem whittakerFactorClosed_translate (a : G)
    (ha : ∀ v : good,adelicGLEval (n+1) (.fin v.val) a=1)
    (f : B) (hf : f∈whittakerFactorClosed μ χ S good U) :
    ρ a f∈whittakerFactorClosed μ χ S good U := by
  apply (mem_whittakerFactorClosed_iff μ χ S good U _).mpr
  intro v g hg x
  rw [boundedWhittakerAt_translate,boundedWhittakerAt_translate,mul_assoc,
    (placeGLEmbed_commutes_of_eval_one (.fin v.val) a (ha v) x).eq,←mul_assoc]
  exact (mem_whittakerFactorClosed_iff μ χ S good U f).mp hf v (g*a)
    (by rw [map_mul,hg,ha,one_mul]) x

set_option maxHeartbeats 1000000 in
/-- Normalize a genuine cofinite fixed Whittaker vector and its spherical factors at one. -/
theorem exists_boundedConstituent_normalizedFactors_of_seed
    (hχ : Continuous fun t : ℝ=>χ (Multiplicative.ofAdd t))
    (hmin : ∀ R : ClosedSubmodule ℂ (cuspHilbert μ),
      IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ) R → R≤S → R≠⊥ → R=S)
    (hS₀ : S≠⊥) (seed : B)
    (hfixed : ∀ᶠ v : FinPlace K in cofinite,∀ k : finitePlaceIntegralSubgroup (n+1) v,
      ρ (placeGLEmbed (n+1) (.fin v) k.val) seed=seed)
    (hnon : ∃ g,globalWhittakerCoeff seed.val.val g≠0) :
    ∃ (good : Set (FinPlace K)),good∈cofinite ∧
      ∃ (α : (v : good)→Fin (n+1)→ℂˣ)
        (U : (v : good)→FinitePlaceGL (n+1) v.val→ℂ),
        (∀ v : good,
          IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S)
            (cuspidalSummandAction μ χ S hS) v.val (SatakeParameter.ofInducingValues (α v)) ∧
          IsConductorZero v.val (StandardCharacter.standardGenericCharacter (n:=n+1) v.val) ∧
          U v 1=1 ∧ IsSphericalWhittaker v.val (StandardCharacter.standardGenericCharacter v.val) (U v) ∧
          HasMinusculeEigenvalues v.val (α v) (U v)) ∧
        ∃ f : B,f∈whittakerFactorClosed μ χ S good U ∧ boundedWhittakerAt μ χ S 1 f=1 ∧
          ∃ (c : ℂ) (a : G),f=c•ρ a seed := by
  let f := seed
  let F := boundedConstituentToActual χ μ S f
  have hF : cuspidalPeterssonVector χ μ F∈S := f.property.1.2
  have hfix : ∀ᶠ v : FinPlace K in cofinite,∀ k : finitePlaceIntegralSubgroup (n+1) v,
      cuspHilbertAction μ (Nat.succ_pos n) χ (placeGLEmbed (n+1) (.fin v) k.val)
        (cuspidalPeterssonVector χ μ F)=cuspidalPeterssonVector χ μ F := by
    filter_upwards [hfixed] with v hv k
    change cuspHilbertAction μ (Nat.succ_pos n) χ (placeGLEmbed (n+1) (.fin v) k.val)
      (boundedCuspToPetersson μ f.val)=boundedCuspToPetersson μ f.val
    rw [←boundedCuspToPetersson_intertwines_fixed χ μ (Nat.succ_pos n) f.val f.property.1.1]
    exact congrArg (fun y : B=>boundedCuspToPetersson μ y.val) (hv k)
  obtain ⟨good,hgood,α,U,hU,hfac,hprod⟩ :=
    fixedCusp_intrinsicWhittakerFactorization μ χ hχ S hS hmin hS₀ F hF hfix hnon
  have hf : f∈whittakerFactorClosed μ χ S good U :=
    (mem_whittakerFactorClosed_iff μ χ S good U f).mpr hfac
  obtain ⟨g,hg⟩ := hnon
  let a := clearFinitePlaces good g
  have h₀ : boundedWhittakerAt μ χ S a f≠0 := by
    intro hzero
    change globalWhittakerCoeff F.val.val.val g≠0 at hg
    apply hg
    rw [hprod g]
    change globalWhittakerCoeff F.val.val.val a=0 at hzero
    rw [hzero,zero_mul]
  have ha (v : good) : adelicGLEval (n+1) (.fin v.val) a=1 := by
    simp [a,v.property]
  let y := ρ a f
  have hy : y∈whittakerFactorClosed μ χ S good U :=
    whittakerFactorClosed_translate μ χ S hS good U a ha f hf
  have hy₀ : boundedWhittakerAt μ χ S 1 y=boundedWhittakerAt μ χ S a f := by
    rw [boundedWhittakerAt_translate,one_mul]
  refine ⟨good,hgood,α,U,hU,(boundedWhittakerAt μ χ S a f)⁻¹•y,
    (whittakerFactorClosed μ χ S good U).smul_mem _ hy,?_,⟨_,a,rfl⟩⟩
  rw [map_smul,hy₀,smul_eq_mul,inv_mul_cancel₀ h₀]

set_option maxHeartbeats 500000 in
/-- Normalize the ordinary bounded generic seed. -/
theorem exists_boundedConstituent_normalizedFactors
    (hχ : Continuous fun t : ℝ=>χ (Multiplicative.ofAdd t))
    (hmin : ∀ R : ClosedSubmodule ℂ (cuspHilbert μ),
      IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ) R → R≤S → R≠⊥ → R=S)
    (hS₀ : S≠⊥) :
    ∃ (good : Set (FinPlace K)),good∈cofinite ∧
      ∃ (α : (v : good)→Fin (n+1)→ℂˣ)
        (U : (v : good)→FinitePlaceGL (n+1) v.val→ℂ),
        (∀ v : good,
          IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S)
            (cuspidalSummandAction μ χ S hS) v.val (SatakeParameter.ofInducingValues (α v)) ∧
          IsConductorZero v.val (StandardCharacter.standardGenericCharacter (n:=n+1) v.val) ∧
          U v 1=1 ∧ IsSphericalWhittaker v.val (StandardCharacter.standardGenericCharacter v.val) (U v) ∧
          HasMinusculeEigenvalues v.val (α v) (U v)) ∧
        ∃ f : B,f∈whittakerFactorClosed μ χ S good U ∧ boundedWhittakerAt μ χ S 1 f=1 := by
  obtain ⟨f,hfixed,hnon⟩ := exists_boundedConstituent_cofiniteFixed_seed μ
    (Nat.succ_pos n) χ hχ S hS hS₀
  obtain ⟨good,hgood,α,U,hU,y,hy,hy₁,_⟩ :=
    exists_boundedConstituent_normalizedFactors_of_seed μ χ S hS hχ hmin hS₀ f hfixed hnon
  exact ⟨good,hgood,α,U,hU,y,hy,hy₁⟩

end TruthMines.Core.NumberTheory.Automorphic.Global
end
