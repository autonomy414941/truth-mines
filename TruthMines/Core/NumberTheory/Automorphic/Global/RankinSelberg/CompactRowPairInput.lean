/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.CuspidalCompactMirabolicTests

/-! # Genuine variable compact-row Euler integral for cuspidal GL

The finite set and test vectors are constructed from the actual
irreducible unitary cuspidal constituents; no analytic properties
of their Euler factors are stipulated.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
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

/-- Simultaneous actual input from the compact mirabolic realization.
The good finite set and the original normalized representatives are
retained, allowing three separate Euler constructions on one set. -/
structure CompactRowPairInput where
  excluded : Finset (FinPlace K)
  a : FinPlace K→SatakeParameter (n+1)
  b : FinPlace K→SatakeParameter (n+1)
  α : {v : FinPlace K//v∉excluded}→Fin (n+1)→ℂˣ
  β : {v : FinPlace K//v∉excluded}→Fin (n+1)→ℂˣ
  W : (v : {v : FinPlace K//v∉excluded})→FinitePlaceGL (n+1) v.val→ℂ
  V : (v : {v : FinPlace K//v∉excluded})→FinitePlaceGL (n+1) v.val→ℂ
  hα : ∀ v : {v : FinPlace K//v∉excluded},SatakeParameter.ofInducingValues (α v)=a v.val
  hβ : ∀ v : {v : FinPlace K//v∉excluded},SatakeParameter.ofInducingValues (β v)=b v.val
  ha : ∀ v : {v : FinPlace K//v∉excluded},IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S₁) π₁ v.val (a v.val)
  hb : ∀ v : {v : FinPlace K//v∉excluded},IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S₂) π₂ v.val (b v.val)
  hψ : ∀ v : {v : FinPlace K//v∉excluded},IsConductorZero v.val
    (StandardCharacter.standardGenericCharacter (n:=n+1) v.val)
  hdx : ∀ v∉excluded,(Place.fin v).dx (Place.fin v).subring=1
  hW1 : ∀ v : {v : FinPlace K//v∉excluded},W v 1=1
  hV1 : ∀ v : {v : FinPlace K//v∉excluded},V v 1=1
  hW : ∀ v : {v : FinPlace K//v∉excluded},IsSphericalWhittaker v.val (StandardCharacter.standardGenericCharacter v.val) (W v)
  hV : ∀ v : {v : FinPlace K//v∉excluded},IsSphericalWhittaker v.val (StandardCharacter.standardGenericCharacter v.val) (V v)
  hWE : ∀ v : {v : FinPlace K//v∉excluded},HasMinusculeEigenvalues v.val (α v) (W v)
  hVE : ∀ v : {v : FinPlace K//v∉excluded},HasMinusculeEigenvalues v.val (β v) (V v)
  f : boundedConstituent χ₁ μ S₁
  g : boundedConstituent χ₂ μ S₂
  hf : IsArchRapidSmooth μ χ₁ S₁ hS₁ f
  hg : IsArchRapidSmooth μ χ₂ S₂ hS₂ g
  system : CompactMirabolicSystem μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ {v|v∉excluded} W V
    (eulerExceptionalBlock excluded:Set (Place K)) f g

set_option maxHeartbeats 700000 in
/-- Select the actual common normalized input from two irreducible
cuspidal constituents. -/
theorem exists_compactRowPairInput
    (hχ₁ : Continuous fun t : ℝ=>χ₁ (Multiplicative.ofAdd t))
    (hχ₂ : Continuous fun t : ℝ=>χ₂ (Multiplicative.ofAdd t))
    (hmin₁ : ∀ R : ClosedSubmodule ℂ (cuspHilbert μ),
      IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) R→R≤S₁→R≠⊥→R=S₁)
    (hmin₂ : ∀ R : ClosedSubmodule ℂ (cuspHilbert μ),
      IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) R→R≤S₂→R≠⊥→R=S₂)
    (hS₁₀ : S₁≠⊥) (hS₂₀ : S₂≠⊥) (F₀ : Finset (FinPlace K)) :
    ∃ Q : CompactRowPairInput μ χ₁ χ₂ S₁ S₂ hS₁ hS₂,F₀⊆Q.excluded := by
  obtain ⟨F,hF,α,β,W,V,hgood,f,g,hf,hg,_,_,hSys⟩ :=
    cuspidalConstituents_exists_compact_mirabolic_tests μ χ₁ χ₂ S₁ S₂ hS₁ hS₂
      hχ₁ hχ₂ hmin₁ hmin₂ hS₁₀ hS₂₀ F₀
  let I := {v : FinPlace K//v∉F}
  let a (v : FinPlace K) := if hv:v∉F then SatakeParameter.ofInducingValues (α ⟨v,hv⟩)
    else SatakeParameter.ofInducingValues (fun _ : Fin (n+1)=>1)
  let b (v : FinPlace K) := if hv:v∉F then SatakeParameter.ofInducingValues (β ⟨v,hv⟩)
    else SatakeParameter.ofInducingValues (fun _ : Fin (n+1)=>1)
  have hα (v : I) : SatakeParameter.ofInducingValues (α v)=a v.val := by simp [a,v.property]
  have hβ (v : I) : SatakeParameter.ofInducingValues (β v)=b v.val := by simp [b,v.property]
  have ha (v : I) : IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S₁) π₁ v.val (a v.val) := hα v▸(hgood v).1
  have hb (v : I) : IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S₂) π₂ v.val (b v.val) := hβ v▸(hgood v).2.1
  have hfdx (v : FinPlace K) (hv : v∉F) : (Place.fin v).dx (Place.fin v).subring=1 :=
    (hgood ⟨v,hv⟩).2.2.2.1
  exact ⟨⟨F,a,b,α,β,W,V,hα,hβ,ha,hb,fun v=>(hgood v).2.2.1,hfdx,
    fun v=>(hgood v).2.2.2.2.1,fun v=>(hgood v).2.2.2.2.2.1,
    fun v=>(hgood v).2.2.2.2.2.2.1,fun v=>(hgood v).2.2.2.2.2.2.2.1,
    fun v=>(hgood v).2.2.2.2.2.2.2.2.1,fun v=>(hgood v).2.2.2.2.2.2.2.2.2,
    f,g,hf,hg,hSys⟩,hF⟩

end TruthMines.Core.NumberTheory.Automorphic.Global
end
