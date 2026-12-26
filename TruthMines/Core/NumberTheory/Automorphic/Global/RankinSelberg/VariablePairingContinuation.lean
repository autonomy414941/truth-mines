/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.VariableTestMeasurability
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.VariableSpectralMeasurability
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.UniformThetaMajorant
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.PairingContinuation

/-! # Entire norm-one integral of the compact row-dependent cuspidal test

Every closed spectral ball has one uniform majorant. The arithmetic
weight is chosen after the explicit polynomial exponent in the
Mellin bound, independently of the test family. This gives
differentiation under the integral over the true finite-covolume
automorphic quotient, not a bound that depends on a chosen orbit
representative.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField Set Filter Topology MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.RepresentationTheory
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.MeasureTheory.DiscreteQuotient TruthMines.Core.MeasureTheory.InverseCoset
open scoped Classical ENNReal BoundedContinuousFunction Matrix Matrix.Norms.Operator
open scoped ContDiff FourierTransform SchwartzMap
namespace TruthMines.Core.NumberTheory.Automorphic.Global

private theorem mirabolicCompletedNum_smul {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (Φ : (Fin n→Adele K)→ℂ) (c : ℂ) (η : CFT.Hecke K) (g : AdelicGL n K) (a : Idele K) :
    mirabolicCompletedNum (c • Φ) η g a = c • mirabolicCompletedNum Φ η g a := by
  have hθ (t : Idele K) : mirabolicTheta (c • Φ) g t=c*mirabolicTheta Φ g t := by
    simp only [mirabolicTheta,Pi.smul_apply,smul_eq_mul,tsum_mul_left]
  funext s
  unfold mirabolicCompletedNum mirabolicZeta Thesis.Tate.zeta
  have he : (fun t => Thesis.Tate.twist (mirabolicCentered n (mirabolicTheta (c • Φ) g) a)
        η (↑n*s) t) =
      fun t=>c * Thesis.Tate.twist (mirabolicCentered n (mirabolicTheta Φ g) a) η (↑n*s) t := by
    funext t
    simp only [Thesis.Tate.twist,mirabolicCentered,Thesis.Tate.centeredWeight,Thesis.Tate.diff,hθ]
    ring
  rw [he,integral_const_mul,Pi.smul_apply,smul_eq_mul]
  ring

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "NormOneG" => normOneGL (n+1) K
local notation "H" => multiplicativeQuotientHeight

variable (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (χ₁ χ₂ : Multiplicative ℝ→*Circle)
variable (S₁ S₂ : ClosedSubmodule ℂ (cuspHilbert μ))
variable (hS₁ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) S₁)
variable (hS₂ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) S₂)
local notation "B₁" => boundedConstituent χ₁ μ S₁
local notation "B₂" => boundedConstituent χ₂ μ S₂

variable {F : Finset (FinPlace K)}
variable {f₁ : boundedConstituent χ₁ μ S₁} {f₂ : boundedConstituent χ₂ μ S₂}
variable (D : CompactCuspRowFamily μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ F f₁ f₂)
local notation "test" => fun k g=>RestrictedTest.eval (D.testAtWeight μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ k g)
local notation "numerator" => fun g η a=>mirabolicCompletedNum (test 0 g) η (Subtype.val g) a

set_option maxHeartbeats 800000 in
theorem CompactCuspRowFamily.completedNum_uniform_ball_bound (a : Idele K) (s₀ : ℂ) :
    ∃ C≥0,∀ (η : CFT.Hecke K) (g : NormOneG) (s : ℂ),s∈Metric.ball s₀ 1→
      ‖numerator g η a s‖≤C ∧ ‖deriv (numerator g η a) s‖≤C := by
  obtain ⟨M,hM⟩ := exists_nat_gt ((n+1:ℝ)*(‖s₀‖+3)+1)
  let N := (n+1)*(M+3)
  let k := (n+1)*(n+1)*N
  let P : Set ((Fin (n+1)→Adele K)→ℂ) := Set.range (test k)
  have hmem : ∀ Φ∈P,Φ∈SchwartzBruhat (Fin (n+1)) K := by
    rintro Φ ⟨g,rfl⟩
    exact D.testAtWeight_mem μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ k g
  have hbound (m : ℕ) : ∃ C≥0,∀ g x,
      (∏ i,(x i).height^m)*‖test k g x‖≤C ∧
      (∏ i,(x i).height^m)*‖vecFourier (Fin (n+1)) K (test k g) x‖≤C := by
    obtain ⟨C,hC,h⟩ := D.uniform_weighted_height μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ k m
    refine ⟨C,hC,fun g x=>?_⟩
    dsimp only
    rw [D.testAtWeight_eval_eq,vecFourier_smul]
    simpa only [Pi.smul_apply,norm_smul,Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg ((zero_le_one:0≤(1:ℝ)).trans
        (one_le_multiplicativeQuotientHeight _)) _)] using h g x
  have hP : UniformVectorHeightBound P := by
    intro m
    obtain ⟨C,hC,h⟩ := hbound m
    exact ⟨C,hC,by rintro Φ ⟨g,rfl⟩ x; exact (h g x).1⟩
  have hdual : UniformVectorHeightBound (vecFourier (Fin (n+1)) K '' P) := by
    intro m
    obtain ⟨C,hC,h⟩ := hbound m
    exact ⟨C,hC,by rintro Φ ⟨Ψ,⟨g,rfl⟩,rfl⟩ x; exact (h g x).2⟩
  obtain ⟨C,hC,hbd⟩ := family_mirabolicCompletedNum_and_deriv_uniform_ball_bound
    P hmem hP hdual a s₀ zero_lt_one M (by push_cast; convert hM using 1 <;> ring)
  refine ⟨C,hC,fun η g s hs=>?_⟩
  let L := H g.val^(k+k)
  have hH : 1≤H g.val := one_le_multiplicativeQuotientHeight _
  have hL : 0<L := pow_pos (zero_lt_one.trans_le hH) _
  have hc : mirabolicCompletedNum (test k g) η g.val a =
      (L:ℂ) • numerator g η a := by
    dsimp only
    rw [D.testAtWeight_eval_eq,mirabolicCompletedNum_smul]
  have hd : deriv (mirabolicCompletedNum (test k g) η g.val a) s =
      (L:ℂ)*deriv (numerator g η a) s := by
    rw [hc]
    exact ((analyticAt_mirabolicCompletedNum
      (D.testAtWeight_mem μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ 0 g) η g.val a s).differentiableAt.hasDerivAt.const_mul
        (L:ℂ)).deriv
  have hboth (γ : GeneralLinearGroup (Fin (n+1)) K) :
      L*‖numerator g η a s‖≤C*adelicGLHeight (rationalGL (n+1) K γ*g.val)^N ∧
      L*‖deriv (numerator g η a) s‖≤C*adelicGLHeight (rationalGL (n+1) K γ*g.val)^N := by
    have h := hbd (test k g) ⟨g,rfl⟩ η (rationalGL (n+1) K γ*g.val)
      ((rationalNormOneGL (n+1) K γ*g).property) s hs
    rw [mirabolicCompletedNum_rationalGL_left,congrFun hc,hd] at h
    simpa only [Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg hL.le,
      norm_mul] using h
  have hpow : quotientGLHeight g.val^N≤L := by
    calc
      _ ≤ (H g.val^((n+1)*(n+1)))^N := pow_le_pow_left₀ (quotientGLHeight_pos _).le
        (quotientGLHeight_le_multiplicative _) _
      _ = H g.val^k := (pow_mul _ _ _).symm
      _ ≤ L := pow_le_pow_right₀ hH (Nat.le_add_right _ _)
  have hreduce {u : ℝ} (hu : ∀ γ : GeneralLinearGroup (Fin (n+1)) K,
      L*u≤C*adelicGLHeight (rationalGL (n+1) K γ*g.val)^N) : u≤C := by
    have hv := le_const_mul_quotientGLHeight_pow_of_rationalGL_le hC g.val hu
    have hv' := hv.trans (mul_le_mul_of_nonneg_left hpow hC)
    exact le_of_mul_le_mul_left (by simpa [mul_comm C L] using hv') hL
  exact ⟨hreduce (fun γ=>(hboth γ).1),hreduce (fun γ=>(hboth γ).2)⟩

/-- Actual integral on a rational fundamental domain of the variable
Mellin numerator, with the cuspidal values inside the vector test. -/
def CompactCuspRowFamily.globalNum (η : CFT.Hecke K) (a : Idele K) (s : ℂ) : ℂ :=
  ∫ g in exactDomain (rationalNormOneGL (n+1) K).range,numerator g η a s ∂μ

private theorem isFiniteMeasure_normOne_exactDomain :
    IsFiniteMeasure (μ.restrict (exactDomain (rationalNormOneGL (n+1) K).range)) := by
  have h := Reduction.normOneAutomorphicMeasure_finite (n+1) μ
  rw [normOneAutomorphicMeasure,leftQuotientMeasure,
    Measure.map_apply (measurable_inverseCoset _) MeasurableSet.univ,Set.preimage_univ] at h
  exact ⟨h⟩

set_option maxHeartbeats 800000 in
theorem CompactCuspRowFamily.hasDerivAt_globalNum
    (η : CFT.Hecke K) (a : Idele K) (s₀ : ℂ) :
    HasDerivAt (D.globalNum μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ η a)
      (∫ g in exactDomain (rationalNormOneGL (n+1) K).range,
        deriv (numerator g η a) s₀ ∂μ) s₀ := by
  let ν := μ.restrict (exactDomain (rationalNormOneGL (n+1) K).range)
  let : IsFiniteMeasure ν := isFiniteMeasure_normOne_exactDomain μ
  have hcon : Continuous (fun p : NormOneG×(Fin (n+1)→Adele K)=>test 0 p.1 p.2) := by
    dsimp only
    exact (D.continuous_testAtWeight_zero_eval μ χ₁ χ₂ S₁ S₂ hS₁ hS₂).comp continuous_swap
  have hm := hcon.measurable
  have hmemb (g : NormOneG) := D.testAtWeight_mem μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ 0 g
  have hmeas (s : ℂ) : Measurable (fun g : NormOneG=>numerator g η a s) :=
    measurable_family_mirabolicCompletedNum measurable_subtype_coe hm η a s
  have hdmeas : Measurable (fun g : NormOneG=>deriv (numerator g η a) s₀) :=
    measurable_family_deriv_mirabolicCompletedNum measurable_subtype_coe hm hmemb η a s₀
  obtain ⟨C,hC,hbd⟩ := D.completedNum_uniform_ball_bound μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ a s₀
  have hbound : Integrable (fun _ : NormOneG=>C) ν := integrable_const _
  have hF0 : Integrable (fun g : NormOneG=>numerator g η a s₀) ν :=
    hbound.mono' (hmeas s₀).aestronglyMeasurable
      (.of_forall fun g=>(hbd η g s₀ (Metric.mem_ball_self zero_lt_one)).1)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun s g=>numerator g η a s) (F':=fun s g=>deriv (numerator g η a) s)
    (Metric.ball_mem_nhds s₀ zero_lt_one)
    (.of_forall fun s=>(hmeas s).aestronglyMeasurable) hF0 hdmeas.aestronglyMeasurable
    (.of_forall fun g s hs=>(hbd η g s hs).2) hbound
    (.of_forall fun g s _=>(analyticAt_mirabolicCompletedNum (hmemb g) η g.val a s).differentiableAt.hasDerivAt)).2

theorem CompactCuspRowFamily.analyticAt_globalNum
    (η : CFT.Hecke K) (a : Idele K) (s : ℂ) :
    AnalyticAt ℂ (D.globalNum μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ η a) s :=
  (show Differentiable ℂ _ from fun z=>
    (D.hasDerivAt_globalNum μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ η a z).differentiableAt).analyticAt s

end TruthMines.Core.NumberTheory.Automorphic.Global
end
