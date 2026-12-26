/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.HermitianCombinedEuler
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

include μC in
/-- The genuine equal-rank partial Rankin--Selberg continuations
of two irreducible unitary cuspidal constituents with finite-order central-character ratio, on a single
finite exclusion set, with the diagonal poles and the holomorphic
nonzero off-diagonal value at one. -/
theorem cuspidalConstituents_partialL_poles_and_nonvanishing_on_cofinal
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
        ∃ R : CuspidalPartialRSSystems μ χ₁ χ₂ S₁ S₂ hS₁ hS₂,R.excluded=F ∧
          (χ₁≠χ₂∨S₁≠S₂→meromorphicOrderAt R.cross.value 1=0) := by
  obtain ⟨F₁,hF₁,h⟩ := cuspidalConstituents_exists_partialLContinuations_on_cofinal
    μ μC χ₁ χ₂ S₁ S₂ hS₁ hS₂ hχ₁ hχ₂ hmin₁ hmin₂ hS₁₀ hS₂₀ F₀ ω ω₁ ω₂ hω₁ hω₂ hω
  refine ⟨F₁,hF₁,?_⟩
  intro F hF
  obtain ⟨R,hR⟩ := h F hF
  exact ⟨R,hR,fun hdiff=>
    (R.cross.nf (mem_univ 1)).meromorphicOrderAt_eq_zero_iff.mpr
      (R.cross_ne_zero μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ hdiff)⟩

include μC in
/-- The three continuations and their true pole/nonvanishing orders
on a common finite exclusion set. -/
theorem cuspidalConstituents_exists_partialL_poles_and_nonvanishing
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
    ∃ R : CuspidalPartialRSSystems μ χ₁ χ₂ S₁ S₂ hS₁ hS₂,F₀⊆R.excluded ∧
      (χ₁≠χ₂∨S₁≠S₂→meromorphicOrderAt R.cross.value 1=0) := by
  obtain ⟨F,hF,h⟩ := cuspidalConstituents_partialL_poles_and_nonvanishing_on_cofinal
    μ μC χ₁ χ₂ S₁ S₂ hS₁ hS₂ hχ₁ hχ₂ hmin₁ hmin₂ hS₁₀ hS₂₀ F₀ ω ω₁ ω₂ hω₁ hω₂ hω
  obtain ⟨R,hR,horder⟩ := h F (Finset.Subset.refl _)
  refine ⟨R,?_,horder⟩
  rw [hR]
  exact hF

end TruthMines.Core.NumberTheory.Automorphic.Global
end
