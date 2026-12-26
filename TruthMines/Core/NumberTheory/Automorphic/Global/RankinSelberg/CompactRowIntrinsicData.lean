/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.CompactRowEulerData
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.CuspidalCompactMirabolicTests

/-! # Genuine variable compact-row Euler integral for cuspidal GL

The finite set and test vectors are constructed from the actual
irreducible unitary cuspidal constituents; no analytic properties
of their Euler factors are stipulated.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 260000
open Matrix NumberField Set Filter Topology MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.RepresentationTheory
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Spherical
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical ENNReal BoundedContinuousFunction Matrix Matrix.Norms.Operator InnerProductSpace
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "G₁" => normOneGL (n+1) K
local notation "G" => AdelicGL (n+1) K
local notation "σ" => (((n+1)+(n+1)*(n+1)+1 : ℕ):ℝ)
variable (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (μC : Measure (GeneralLinearGroup (Fin (n+1)) ℂ)) [μC.IsHaarMeasure]
variable (χ₁ χ₂ : Multiplicative ℝ→*Circle)
variable (S₁ S₂ : ClosedSubmodule ℂ (cuspHilbert μ))
variable (hS₁ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) S₁)
variable (hS₂ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) S₂)
local notation "π₁" => cuspidalSummandAction μ χ₁ S₁ hS₁
local notation "π₂" => cuspidalSummandAction μ χ₂ S₂ hS₂

section Pair
variable {F : Finset (FinPlace K)}
variable {f : boundedConstituent χ₁ μ S₁}
variable {g : boundedConstituent χ₂ μ S₂}
local notation "I" => {v : FinPlace K//v∉F}
variable (D₀ : CompactCuspRowFamily μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ F f g)
include D₀

/-- Assemble the actual Eulerian identity using the intrinsic Satake
Euler integrals of the two unitary adelic representations. -/
theorem CompactCuspRowFamily.exists_intrinsicEulerData
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    {ρ₁ : G→*(E₁→L[ℂ]E₁)} {ρ₂ : G→*(E₂→L[ℂ]E₂)}
    (hu₁ : ∀ z,(ρ₁ z).adjoint=ρ₁ z⁻¹) (hu₂ : ∀ z,(ρ₂ z).adjoint=ρ₂ z⁻¹)
    (a b : FinPlace K→SatakeParameter (n+1)) (ω : CFT.Hecke K)
    (α β : I→Fin (n+1)→ℂˣ)
    (W V : (v : I)→FinitePlaceGL (n+1) v.val→ℂ)
    (hα : ∀ v,SatakeParameter.ofInducingValues (α v)=a v.val)
    (hβ : ∀ v,SatakeParameter.ofInducingValues (β v)=b v.val)
    (ha : ∀ v : I,IsAdelicSatakeParameter (K:=K) (n:=n) (E:=E₁) ρ₁ v.val (a v.val))
    (hb : ∀ v : I,IsAdelicSatakeParameter (K:=K) (n:=n) (E:=E₂) ρ₂ v.val (b v.val))
    (hψ : ∀ v : I,IsConductorZero v.val (StandardCharacter.standardGenericCharacter (n:=n+1) v.val))
    (hW : ∀ v,IsSphericalWhittaker v.val (StandardCharacter.standardGenericCharacter v.val) (W v))
    (hV : ∀ v,IsSphericalWhittaker v.val (StandardCharacter.standardGenericCharacter v.val) (V v))
    (hWE : ∀ v,HasMinusculeEigenvalues v.val (α v) (W v))
    (hVE : ∀ v,HasMinusculeEigenvalues v.val (β v) (V v))
    (hW1 : ∀ v,W v 1=1) (hV1 : ∀ v,V v 1=1)
    (hdx : ∀ v∉F,(Place.fin v).dx (Place.fin v).subring=1)
    (hWfac : f∈whittakerFactorClosed μ χ₁ S₁ {v|v∉F} W)
    (hVfac : g∈whittakerFactorClosed μ χ₂ S₂ {v|v∉F} V)
    (hf : IsArchRapidSmooth μ χ₁ S₁ hS₁ f)
    (hg : IsArchRapidSmooth μ χ₂ S₂ hS₂ g)
    (ω₁ ω₂ : Idele K→*Circle)
    (hc₁ : ∀ t z,f.val.val (scalarAdelicGL (n+1) t*z)=(ω₁ t:ℂ)*f.val.val z)
    (hc₂ : ∀ t z,g.val.val (scalarAdelicGL (n+1) t*z)=(ω₂ t:ℂ)*g.val.val z)
    (hω : ∀ t,(ω t:ℂ)=(ω₁ t:ℂ)*star (ω₂ t:ℂ))
    (hf1 : boundedWhittakerAt μ χ₁ S₁ 1 f=1)
    (hg1 : boundedWhittakerAt μ χ₂ S₂ 1 g=1)
    (hc : ∀ v : eulerExceptionalBlock F,
      ∃ φ : mirabolicSubgroup (n+1) v.val.Completion→ℂ,
        HasCompactSupportModulo (mirabolicUnipotentInclusion n v.val.Completion) φ ∧
        f∈whittakerPlaceFactorClosed μ χ₁ S₁ v.val φ ∧
        g∈whittakerPlaceFactorClosed μ χ₂ S₂ v.val φ) :
    ∃ J : CompactRowEulerData μ μC χ₁ χ₂ S₁ S₂ hS₁ hS₂ F a b ω,J.f=f ∧ J.g=g := by
  apply D₀.exists_eulerData μ μC χ₁ χ₂ S₁ S₂ hS₁ hS₂ a b ω W V hW hV hW1 hV1
    _ hdx hWfac hVfac hf hg ω₁ ω₂ hc₁ hc₂ hω hf1 hg1 hc
  intro s hs
  exact (partialRankinSelbergL_hasProd_intrinsicWhittaker (E:=E₁) (F:=E₂) F
    (ρ₁:=ρ₁) (ρ₂:=ρ₂) hu₁ hu₂ a b α β W V hα hβ ha hb hψ hW hV hWE hVE hW1 hV1 s hs).2.1

end Pair

end TruthMines.Core.NumberTheory.Automorphic.Global
end
