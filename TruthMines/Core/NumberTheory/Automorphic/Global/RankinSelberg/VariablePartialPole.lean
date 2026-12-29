/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.VariableEulerContinuation
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.VariablePeterssonResidue

/-! # Local pole criterion for the actual partial Euler product -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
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
variable (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (μC : Measure (GeneralLinearGroup (Fin (n+1)) ℂ)) [μC.IsHaarMeasure]
variable (χ : Multiplicative ℝ→*Circle)
variable (S₁ S₂ : ClosedSubmodule ℂ (cuspHilbert μ))
variable (hS₁ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ) S₁)
variable (hS₂ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ) S₂)
variable {F : Finset (FinPlace K)} {f₁ : boundedConstituent χ μ S₁} {f₂ : boundedConstituent χ μ S₂}
variable (D : CompactCuspRowFamily μ χ χ S₁ S₂ hS₁ hS₂ F f₁ f₂)

/-- The kernel residue is not lost on passing to the true partial
Euler product: the exceptional denominator is analytic and nonzero
at one. For the actual equal-center pair nonorthogonality detects
the simple pole, while orthogonality gives a removable singularity. -/
theorem CompactCuspRowFamily.partialL_pole_criterion
    (C : ℂ) (hC : C≠0) (M : ℂ→ℂ) (hM : MeromorphicNFAt M 1)
    (hE : AnalyticAt ℂ (D.exceptionalMellin μ χ χ S₁ S₂ hS₁ hS₂ μC) 1)
    (hE1 : D.exceptionalMellin μ χ χ S₁ S₂ hS₁ hS₂ μC 1≠0)
    (hg : M=ᶠ[𝓝[≠] (1:ℂ)] fun s=>D.globalRaw μ χ χ S₁ S₂ hS₁ hS₂ 1 (mirabolicBaseIdele K) s/
      (C*D.exceptionalMellin μ χ χ S₁ S₂ hS₁ hS₂ μC s)) :
    (meromorphicOrderAt M 1=(-1:ℤ) ↔
      ⟪boundedCuspToPetersson μ f₂.val,boundedCuspToPetersson μ f₁.val⟫_ℂ≠0) ∧
    (⟪boundedCuspToPetersson μ f₂.val,boundedCuspToPetersson μ f₁.val⟫_ℂ=0→
      AnalyticAt ℂ M 1) := by
  let E := D.exceptionalMellin μ χ χ S₁ S₂ hS₁ hS₂ μC
  let N := D.globalNum μ χ χ S₁ S₂ hS₁ hS₂ 1 (mirabolicBaseIdele K)
  let P (s : ℂ) := N s/(C*E s)
  have hPa : AnalyticAt ℂ P 1 :=
    (D.analyticAt_globalNum μ χ χ S₁ S₂ hS₁ hS₂ 1 (mirabolicBaseIdele K) 1).div
      (analyticAt_const.mul hE) (mul_ne_zero hC hE1)
  obtain ⟨hD,hD'⟩ := hasDerivAt_mirabolicDenom_one_at_one (K:=K) (n+1)
  let d : ℂ := (1-((Real.exp 1^(n+1):ℝ):ℂ)⁻¹)*((n+1:ℕ):ℂ)
  have hd : d≠0 := by
    have h1 : 1<Real.exp 1^(n+1) := one_lt_pow₀ (Real.one_lt_exp_iff.mpr zero_lt_one) (Nat.succ_ne_zero n)
    have h2 : (1 : ℂ)-((Real.exp 1^(n+1):ℝ):ℂ)⁻¹≠0 := by
      rw [←Complex.ofReal_inv,←Complex.ofReal_one,←Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ h1).ne')
    exact mul_ne_zero h2 (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  have hg' : M=ᶠ[𝓝[≠] (1:ℂ)] fun s=>P s/mirabolicDenom (n+1) 1 (mirabolicBaseIdele K) s := by
    refine hg.trans (.of_forall fun s=>?_ )
    change N s/mirabolicDenom (n+1) 1 (mirabolicBaseIdele K) s/(C*E s)=
      N s/(C*E s)/mirabolicDenom (n+1) 1 (mirabolicBaseIdele K) s
    rw [div_div,div_div,mul_comm]
  have hl := tendsto_residue_of_quotient_germ hPa.continuousAt hD' hD hd hg'
  obtain ⟨c,hc,he⟩ := D.globalNum_one_eq_petersson μ χ S₁ S₂ hS₁ hS₂
  have hiff : P 1/d≠0 ↔ ⟪boundedCuspToPetersson μ f₂.val,boundedCuspToPetersson μ f₁.val⟫_ℂ≠0 := by
    unfold P N
    rw [he,div_ne_zero_iff,div_ne_zero_iff,mul_ne_zero_iff]
    simp [hc,hC,hE1,hd,E]
  refine ⟨(order_eq_neg_one_iff_residue_ne_zero hM hl).trans hiff,fun hz=>?_⟩
  have hzero : P 1/d=0 := by by_contra hn; exact (hiff.mp hn) hz
  rw [hzero] at hl
  exact analyticAt_of_zero_residue hM hl

end TruthMines.Core.NumberTheory.Automorphic.Global
end
