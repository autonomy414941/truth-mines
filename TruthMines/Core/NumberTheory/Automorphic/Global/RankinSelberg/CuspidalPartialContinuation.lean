/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.CuspidalPartialCross
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.CuspidalCompactRowEuler
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.FullCenterCharacter

/-! # Genuine cuspidal equal-rank partial Rankin--Selberg continuation with finite central-character ratio

The finite set and test vectors are constructed from the actual
irreducible unitary cuspidal constituents with finite-order central-character ratio; no analytic properties
of their Euler factors are stipulated.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 320000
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
open TruthMines.Core.Analysis.Meromorphic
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

/-- The three genuine partial Rankin--Selberg continuations of two
cuspidal constituents on one common exclusion set. -/
structure CuspidalPartialRSSystems where
  excluded : Finset (FinPlace K)
  a : FinPlace K→SatakeParameter (n+1)
  b : FinPlace K→SatakeParameter (n+1)
  satake₁ : ∀ v∉excluded,IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S₁) π₁ v (a v)
  satake₂ : ∀ v∉excluded,IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S₂) π₂ v (b v)
  cross : IntrinsicPartialRS excluded a b
  cross_regular : χ₁≠χ₂∨S₁≠S₂→AnalyticAt ℂ cross.value 1
  self₁ : IntrinsicPartialRS excluded a a
  self₂ : IntrinsicPartialRS excluded b b
  self₁_simple : meromorphicOrderAt self₁.value 1=(-1:ℤ)
  self₂_simple : meromorphicOrderAt self₂.value 1=(-1:ℤ)

include μC in
/-- The three true partial L-functions on the same exclusion set:
both self-pairs have simple poles at one, and the cross-pair is
holomorphic there for distinct cuspidal constituents. All three
continue meromorphically and are regular on the real axis off
zero and one. -/
theorem cuspidalConstituents_exists_partialLContinuations_on_cofinal
    (hχ₁ : Continuous fun t : ℝ=>χ₁ (Multiplicative.ofAdd t))
    (hχ₂ : Continuous fun t : ℝ=>χ₂ (Multiplicative.ofAdd t))
    (hmin₁ : ∀ R : ClosedSubmodule ℂ (cuspHilbert μ),
      IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) R→R≤S₁→R≠⊥→R=S₁)
    (hmin₂ : ∀ R : ClosedSubmodule ℂ (cuspHilbert μ),
      IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) R→R≤S₂→R≠⊥→R=S₂)
    (hS₁₀ : S₁≠⊥) (hS₂₀ : S₂≠⊥) (F₀ : Finset (FinPlace K))
    (ω : CFT.Hecke K) (ω₁ ω₂ : Idele K→*Circle)
    (hω₁ : HasCentralAction (E:=S₁) π₁ (scalarAdelicGL (n+1)) ω₁)
    (hω₂ : HasCentralAction (E:=S₂) π₂ (scalarAdelicGL (n+1)) ω₂)
    (hω : ∀ t,(ω t:ℂ)=(ω₁ t:ℂ)*star (ω₂ t:ℂ)) :
    ∃ F₁ : Finset (FinPlace K),F₀⊆F₁ ∧
      ∀ F : Finset (FinPlace K),F₁⊆F →
        ∃ R : CuspidalPartialRSSystems μ χ₁ χ₂ S₁ S₂ hS₁ hS₂,R.excluded=F := by
  obtain ⟨F₁,hF₁,h⟩ := cuspidalConstituents_exists_compactRowEulerSystems_on_cofinal
    μ μC χ₁ χ₂ S₁ S₂ hS₁ hS₂ hχ₁ hχ₂ hmin₁ hmin₂ hS₁₀ hS₂₀ F₀ ω ω₁ ω₂ hω₁ hω₂ hω
  refine ⟨F₁,hF₁,?_⟩
  intro F hF
  obtain ⟨J,hJ⟩ := h F hF
  obtain ⟨M₁,hM₁⟩ := J.self₁.exists_self_simplePole μ μC χ₁ S₁ hS₁ J.a J.self₁_same J.satake₁
  obtain ⟨M₂,hM₂⟩ := J.self₂.exists_self_simplePole μ μC χ₂ S₂ hS₂ J.b J.self₂_same J.satake₂
  obtain ⟨M,hM⟩ := J.cross.exists_cross_continuation μ μC χ₁ χ₂ S₁ S₂ hS₁ hS₂ J.a J.b ω
    hχ₁ hχ₂ hmin₁ hmin₂ hS₁₀ hS₂₀ ω₁ ω₂ hω₁ hω₂ hω J.satake₁ J.satake₂
  exact ⟨⟨J.excluded,J.a,J.b,J.satake₁,J.satake₂,M,hM,M₁,M₂,hM₁,hM₂⟩,hJ⟩

include μC in
/-- The three true partial L-functions on one common finite exception set. -/
theorem cuspidalConstituents_exists_partialLContinuations
    (hχ₁ : Continuous fun t : ℝ=>χ₁ (Multiplicative.ofAdd t))
    (hχ₂ : Continuous fun t : ℝ=>χ₂ (Multiplicative.ofAdd t))
    (hmin₁ : ∀ R : ClosedSubmodule ℂ (cuspHilbert μ),
      IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) R→R≤S₁→R≠⊥→R=S₁)
    (hmin₂ : ∀ R : ClosedSubmodule ℂ (cuspHilbert μ),
      IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) R→R≤S₂→R≠⊥→R=S₂)
    (hS₁₀ : S₁≠⊥) (hS₂₀ : S₂≠⊥) (F₀ : Finset (FinPlace K))
    (ω : CFT.Hecke K) (ω₁ ω₂ : Idele K→*Circle)
    (hω₁ : HasCentralAction (E:=S₁) π₁ (scalarAdelicGL (n+1)) ω₁)
    (hω₂ : HasCentralAction (E:=S₂) π₂ (scalarAdelicGL (n+1)) ω₂)
    (hω : ∀ t,(ω t:ℂ)=(ω₁ t:ℂ)*star (ω₂ t:ℂ)) :
    ∃ R : CuspidalPartialRSSystems μ χ₁ χ₂ S₁ S₂ hS₁ hS₂,F₀⊆R.excluded := by
  obtain ⟨F,hF,h⟩ := cuspidalConstituents_exists_partialLContinuations_on_cofinal μ μC
    χ₁ χ₂ S₁ S₂ hS₁ hS₂ hχ₁ hχ₂ hmin₁ hmin₂ hS₁₀ hS₂₀ F₀ ω ω₁ ω₂ hω₁ hω₂ hω
  obtain ⟨R,hR⟩ := h F (Finset.Subset.refl _)
  refine ⟨R,?_⟩
  rw [hR]
  exact hF

end TruthMines.Core.NumberTheory.Automorphic.Global
end
