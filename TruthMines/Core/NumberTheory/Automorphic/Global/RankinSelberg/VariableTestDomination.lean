/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.VariableTestMeasurability

/-! # Joint continuity of genuine variable vector tests and quotient invariance -/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField Set Filter Topology MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.RepresentationTheory
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical ENNReal BoundedContinuousFunction Matrix Matrix.Norms.Operator
open scoped ContDiff FourierTransform SchwartzMap
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "NormOneG" => normOneGL (n+1) K
local notation "Rows" => ArchVector (Fin (n+1)) K
local notation "Values" => lp (fun _ : normOneGL (n+1) K=>ℂ) ∞
local notation "H" => multiplicativeQuotientHeight

variable (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (χ₁ χ₂ : Multiplicative ℝ→*Circle)
variable (S₁ S₂ : ClosedSubmodule ℂ (cuspHilbert μ))
variable (hS₁ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) S₁)
variable (hS₂ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) S₂)
local notation "B₁" => boundedConstituent χ₁ μ S₁
local notation "B₂" => boundedConstituent χ₂ μ S₂
local notation "σ₁" => boundedArchAction μ χ₁ S₁ hS₁
local notation "σ₂" => boundedArchAction μ χ₂ S₂ hS₂

variable {F : Finset (FinPlace K)}
variable {f₁ : boundedConstituent χ₁ μ S₁} {f₂ : boundedConstituent χ₂ μ S₂}
variable (D : CompactCuspRowFamily μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ F f₁ f₂)

/-- The actual fixed restricted tensor with the unchanged finite
components and an archimedean bump equal to one on the entire
support of the original compact row cutoff. -/
theorem CompactCuspRowFamily.exists_cutoffTensor :
    ∃ T : RestrictedTest (Fin (n+1)) K,
      (∀ v,T.fin v=D.finiteTensor.fin v) ∧
      ∀ x∈tsupport D.bump,T.arch x=1 := by
  obtain ⟨r,hr⟩ := D.bump_compact.isBounded.subset_closedBall (0:Rows)
  let R := max 1 r
  let b : ContDiffBump (0:Rows) := ⟨R,R+1,lt_of_lt_of_le zero_lt_one (le_max_left _ _),lt_add_one _⟩
  let hcs : HasCompactSupport (fun x : Rows=>(b x:ℂ)) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  let hcd : ContDiff ℝ ∞ (fun x : Rows=>(b x:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  let T := D.finiteTensor.withArch (hcs.toSchwartzMap hcd)
  refine ⟨T,fun _=>rfl,fun x hx=>?_⟩
  change (b x:ℂ)=1
  rw [b.one_of_mem_closedBall (Metric.closedBall_subset_closedBall
    (le_max_right 1 r) (hr hx)),Complex.ofReal_one]

set_option maxHeartbeats 600000 in
/-- A single actual restricted tensor dominates the magnitudes of the
whole varying family at each chosen arithmetic weight. Its finite
components are exactly the original compact row indicators, and its
archimedean bump equals one on the original row support. -/
theorem CompactCuspRowFamily.exists_dominatingTest :
    ∃ T : RestrictedTest (Fin (n+1)) K,∀ k : ℕ,∃ C≥0,∀ (g : NormOneG) x,
      H g.val^(k+k)*‖(D.testAtWeight μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ 0 g).eval x‖≤C*‖T.eval x‖ := by
  obtain ⟨T,hfin,harch⟩ := D.exists_cutoffTensor μ χ₁ χ₂ S₁ S₂ hS₁ hS₂
  refine ⟨T,fun k=>?_⟩
  let C := SchwartzMap.seminorm ℝ 0 0 (D.weighted k)
  have hC : 0≤C := apply_nonneg _ _
  refine ⟨C,hC,fun g x=>?_⟩
  have hweight : H g.val^(k+k)*‖(D.testAtWeight μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ 0 g).eval x‖=
      ‖(D.testAtWeight μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ k g).eval x‖ := by
    conv_rhs => rw [D.testAtWeight_eval_eq,Pi.smul_apply,norm_smul,Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans (one_le_multiplicativeQuotientHeight _)) _)]
  rw [hweight]
  let y : Rows := fun w=>toLocal (Fin (n+1)) K x (.inf w)
  let Z := ∏ᶠ w : FinPlace K,D.finiteTensor.fin w (toLocal (Fin (n+1)) K x (.fin w))
  change ‖D.weighted k y g*Z‖≤C*‖T.arch y*(∏ᶠ w : FinPlace K,T.fin w (toLocal (Fin (n+1)) K x (.fin w)))‖
  simp_rw [hfin]
  change ‖D.weighted k y g*Z‖≤C*‖T.arch y*Z‖
  rw [norm_mul,norm_mul,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  by_cases hy : y∈tsupport D.bump
  · rw [harch y hy,norm_one,mul_one]
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (D.weighted k y) g).trans
      (by simpa [C] using SchwartzMap.le_seminorm ℝ 0 0 (D.weighted k) y)
  · have hz : D.bump y=0 := image_eq_zero_of_notMem_tsupport hy
    simp only [D.weighted_values,hz,zero_smul,zero_mul,norm_zero]
    exact mul_nonneg hC (norm_nonneg _)

end TruthMines.Core.NumberTheory.Automorphic.Global
end
