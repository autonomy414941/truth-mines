/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.CompactRowCrossData
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.CompactRowSelfData
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.CompactRowPairInput
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.StrongMultiplicityOne
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.FullCenterCharacter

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

/-- The two genuine Satake systems and their three actual Eulerian
integrals, all on one common finite exclusion set. The two self-pairs
use the identical actual vector, not merely the same representation. -/
structure CuspidalRowEulerSystems (ω : CFT.Hecke K) where
  excluded : Finset (FinPlace K)
  a : FinPlace K→SatakeParameter (n+1)
  b : FinPlace K→SatakeParameter (n+1)
  satake₁ : ∀ v∉excluded,IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S₁) π₁ v (a v)
  satake₂ : ∀ v∉excluded,IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S₂) π₂ v (b v)
  cross : CompactRowEulerData μ μC χ₁ χ₂ S₁ S₂ hS₁ hS₂ excluded a b ω
  self₁ : CompactRowEulerData μ μC χ₁ χ₁ S₁ S₁ hS₁ hS₁ excluded a a 1
  self₂ : CompactRowEulerData μ μC χ₂ χ₂ S₂ S₂ hS₂ hS₂ excluded b b 1
  self₁_same : self₁.f=self₁.g
  self₂_same : self₂.f=self₂.g

/-- One common finite set suffices for the cross-pair and both
self-pairs of two genuine irreducible cuspidal constituents. All
three local products are the intrinsic Euler factors on that same
set, avoiding any later removal of potentially singular factors. -/
theorem cuspidalConstituents_exists_compactRowEulerSystems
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
    ∃ J : CuspidalRowEulerSystems μ μC χ₁ χ₂ S₁ S₂ hS₁ hS₂ ω,F₀⊆J.excluded := by
  obtain ⟨Q,hF⟩ := exists_compactRowPairInput μ χ₁ χ₂ S₁ S₂ hS₁ hS₂
    hχ₁ hχ₂ hmin₁ hmin₂ hS₁₀ hS₂₀ F₀
  obtain ⟨J,_,_⟩ := Q.exists_cross μ μC χ₁ χ₂ S₁ S₂ hS₁ hS₂ ω ω₁ ω₂ hω₁ hω₂ hω
  obtain ⟨J₁,hJ₁⟩ := Q.exists_self₁ μ μC χ₁ χ₂ S₁ S₂ hS₁ hS₂ ω₁ hω₁
  obtain ⟨J₂,hJ₂⟩ := Q.exists_self₂ μ μC χ₁ χ₂ S₁ S₂ hS₁ hS₂ ω₂ hω₂
  exact ⟨⟨Q.excluded,Q.a,Q.b,fun v hv=>Q.ha ⟨v,hv⟩,fun v hv=>Q.hb ⟨v,hv⟩,
    J,J₁,J₂,hJ₁,hJ₂⟩,hF⟩

end TruthMines.Core.NumberTheory.Automorphic.Global
end
