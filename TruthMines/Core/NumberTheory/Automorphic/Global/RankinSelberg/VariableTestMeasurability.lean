/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.VariableCuspTestFamily
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.SpectralMeasurability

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

private theorem weightedEval_rational_left
    (χ : Multiplicative ℝ→*Circle) (S : ClosedSubmodule ℂ (cuspHilbert μ))
    (k : ℕ) (f : boundedConstituent χ μ S) (g : NormOneG)
    (γ : GeneralLinearGroup (Fin (n+1)) K) :
    weightedCuspEval μ χ S k f (rationalNormOneGL (n+1) K γ*g)=
      weightedCuspEval μ χ S k f g := by
  unfold weightedCuspEval
  rw [Subgroup.coe_mul,rationalNormOneGL_apply_coe,multiplicativeQuotientHeight_rational_mul]
  have hf : IsCuspidalAutomorphicFunction f.val.val := f.val.property
  rw [hf.left_invariant γ g.val]

set_option maxHeartbeats 600000 in
theorem CompactCuspRowFamily.testAtWeight_rational_left
    (k : ℕ) (g : NormOneG) (γ : GeneralLinearGroup (Fin (n+1)) K) :
    (D.testAtWeight μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ k (rationalNormOneGL (n+1) K γ*g)).eval=
    (D.testAtWeight μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ k g).eval := by
  funext x
  unfold CompactCuspRowFamily.testAtWeight RestrictedTest.eval restrictedTensor RestrictedTest.withArch
  change D.weighted k _ (rationalNormOneGL (n+1) K γ*g)*_ = D.weighted k _ g*_
  simp only [D.weighted_values,weightedEval_rational_left]

private theorem continuous_joint_eval_lp
    (Z : Rows→Values) (hZ : Continuous Z) (hc : ∀ x,Continuous (fun g : NormOneG=>Z x g)) :
    Continuous (fun p : Rows×NormOneG=>Z p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h₁ : Tendsto (fun q : Rows×NormOneG=>‖Z q.1-Z p.1‖) (𝓝 p) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp ((hZ.comp continuous_fst).continuousAt)
  have h₂ : Tendsto (fun q : Rows×NormOneG=>‖Z p.1 q.2-Z p.1 p.2‖) (𝓝 p) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (((hc p.1).comp continuous_snd).continuousAt)
  refine squeeze_zero (fun _=>norm_nonneg _) (fun q=>?_) (by simpa using h₁.add h₂)
  calc
    ‖Z q.1 q.2-Z p.1 p.2‖ =
        ‖(Z q.1 q.2-Z p.1 q.2)+(Z p.1 q.2-Z p.1 p.2)‖ := by ring_nf
    _ ≤ ‖Z q.1 q.2-Z p.1 q.2‖+‖Z p.1 q.2-Z p.1 p.2‖ := norm_add_le _ _
    _ ≤ ‖Z q.1-Z p.1‖+_ :=
      add_le_add (lp.norm_apply_le_norm ENNReal.top_ne_zero (Z q.1-Z p.1) q.2) le_rfl

set_option maxHeartbeats 700000 in
theorem CompactCuspRowFamily.continuous_testAtWeight_zero_eval :
    Continuous (fun p : (Fin (n+1)→Adele K)×NormOneG=>
      (D.testAtWeight μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ 0 p.2).eval p.1) := by
  have hc (x : Rows) : Continuous (fun g : NormOneG=>D.weighted 0 x g) := by
    simp only [D.weighted_values,weightedCuspEval,pow_zero,one_smul]
    exact ((continuous_const : Continuous (fun _ : NormOneG=>D.bump x)).smul
      ((σ₁ (archMirabolicRowSection x)⁻¹ f₁).val.val.continuous.comp continuous_subtype_val)).mul
      (Complex.continuous_conj.comp
        ((continuous_const : Continuous (fun _ : NormOneG=>D.bump x)).smul
          ((σ₂ (archMirabolicRowSection x)⁻¹ f₂).val.val.continuous.comp continuous_subtype_val)))
  have harch : Continuous (fun p : (Fin (n+1)→Adele K)×NormOneG=>
      D.weighted 0 (fun w=>toLocal (Fin (n+1)) K p.1 (.inf w)) p.2) :=
    (continuous_joint_eval_lp _ (D.weighted 0).continuous hc).comp
      ((continuous_pi fun w=>(RestrictedProduct.continuous_eval (.inf w)).comp
        ((toLocal_continuous (Fin (n+1)) K).comp continuous_fst)).prodMk continuous_snd)
  have hfin : Continuous (fun x : (Fin (n+1)→Adele K)=>
      ∏ᶠ w : FinPlace K,D.finiteTensor.fin w (toLocal (Fin (n+1)) K x (.fin w))) := by
    have h := (restrictedTensor_continuous (fun _ : Rows=>(1:ℂ)) D.finiteTensor.fin
      continuous_const (fun w=>(D.finiteTensor.finite_test w).1.continuous)
      (D.finiteTensor.standard.mono fun w hw x hx=>by rw [hw,basicVec,indicator_of_mem hx])).comp
        (toLocal_continuous (Fin (n+1)) K)
    simpa only [Function.comp_def,restrictedTensor,one_mul] using h
  exact harch.mul (hfin.comp continuous_fst)

theorem CompactCuspRowFamily.testAtWeight_mem (k : ℕ) (g : NormOneG) :
    (D.testAtWeight μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ k g).eval∈SchwartzBruhat (Fin (n+1)) K :=
  Submodule.subset_span ⟨_,rfl⟩

end TruthMines.Core.NumberTheory.Automorphic.Global
end
