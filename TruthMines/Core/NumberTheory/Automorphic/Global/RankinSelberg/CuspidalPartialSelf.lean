/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.VariablePartialPole
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.StrongMultiplicityOne
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.FullCenterCharacter

/-! # Genuine cuspidal equal-rank partial Rankin--Selberg continuation

The finite set and test vectors are constructed from the actual
irreducible unitary cuspidal constituents; no analytic properties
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

/-- The genuine meromorphic continuation with no possible positive
real singularity away from one. The values on the actual half-plane
of absolute convergence are fixed, rather than chosen abstractly. -/
structure IntrinsicPartialRS (F : Finset (FinPlace K))
    (a b : FinPlace K→SatakeParameter (n+1)) where
  value : ℂ→ℂ
  nf : MeromorphicNFOn value univ
  agrees : ∀ s,2*σ+1<s.re→value s=partialRankinSelbergL F a (fun v=>(b v).reciprocal) s
  regularReal : ∀ r : ℝ,r ≠ 0 → r ≠ 1 → AnalyticAt ℂ value (r:ℂ)

section Pole

variable {F : Finset (FinPlace K)}
variable (a b : FinPlace K→SatakeParameter (n+1))

/-- A self-pair on the common exclusion set has a simple pole.
The data are the genuine same normalized cusp vector in both slots,
so its actual Petersson norm is strictly nonzero. -/
theorem CompactRowEulerData.exists_self_simplePole
    (J : CompactRowEulerData μ μC χ₁ χ₁ S₁ S₁ hS₁ hS₁ F a a 1)
    (hJ : J.f=J.g)
    (ha : ∀ v∉F,IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S₁) π₁ v (a v)) :
    ∃ M : IntrinsicPartialRS F a a,meromorphicOrderAt M.value 1=(-1:ℤ) := by
  obtain ⟨M,hM,hML,hg,hE,hE1,hReal⟩ :=
    J.exists_meromorphic_partialL μ χ₁ χ₁ S₁ S₁ hS₁ hS₁ μC a a 1
      (fun v=>ha v.val v.property) (fun v=>ha v.val v.property)
      (mirabolicBaseIdele K) (one_lt_mirabolicBaseIdele_moduleCharacter K).ne'
  refine ⟨⟨M,hM,hML,fun r h0 h1=>hReal r (fun _=>⟨h0,h1⟩)⟩,?_⟩
  have hC : (J.scale.toReal:ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr ⟨J.scale_ne_zero,J.scale_finite.ne⟩)
  apply (J.family.partialL_pole_criterion μ μC χ₁ S₁ S₁ hS₁ hS₁
    (J.scale.toReal:ℂ) hC M (hM (mem_univ 1)) (hE 1) hE1 (hg 1)).1.mpr
  rw [←hJ]
  exact inner_self_ne_zero.mpr (boundedConstituent_petersson_ne_zero μ χ₁ S₁ J.f J.f_normalized)

end Pole


end TruthMines.Core.NumberTheory.Automorphic.Global
end
