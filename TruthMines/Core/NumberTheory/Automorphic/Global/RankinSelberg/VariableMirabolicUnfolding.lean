/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.VariableAbsoluteConvergence
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.VariableMirabolicFold
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.VariablePairingContinuation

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
open TruthMines.Core.MeasureTheory.DiscreteQuotient TruthMines.Core.MeasureTheory.InverseCoset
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

local notation "test" => fun g=>RestrictedTest.eval (D.testAtWeight μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ 0 g)

/-- The raw meromorphic quotient of the genuine variable pairing
numerator, on the same base idele as the fixed-test pairing. -/
def CompactCuspRowFamily.globalRaw (η : CFT.Hecke K) (a : Idele K) (s : ℂ) : ℂ :=
  D.globalNum μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ η a s / mirabolicDenom (n+1) η a s

set_option maxHeartbeats 900000 in
theorem CompactCuspRowFamily.mirabolic_unfolding_and_integrable
    (η : CFT.Hecke K) {a : Idele K} (ha : Idele.moduleCharacter a≠1)
    {s : ℂ} (hs : 3<s.re) :
    Integrable (fun p : NormOneG×Idele K=>
      test p.1 (rowScaleRight p.2 p.1.val (diagVec (Fin (n+1)) K (lastMatrixRow 1)))*
        η.zetaTwist (((n+1:ℕ):ℂ)*s) p.2)
      ((μ.restrict (mirabolicDomain n K)).prod (Idele.classSlice K)) ∧
    D.globalRaw μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ η a s =
      ∫ t,(∫ g in mirabolicDomain n K,
          test g (rowScaleRight t g.val (diagVec (Fin (n+1)) K (lastMatrixRow 1))) ∂μ)*
        η.zetaTwist (((n+1:ℕ):ℂ)*s) t ∂Idele.classSlice K := by
  let N := n+1
  let e₀ := diagVec (Fin N) K (lastMatrixRow 1)
  let C := GeneralLinearGroup (Fin N) K ⧸ mirabolicSubgroup N K
  let eC := mirabolicCosetEquivNonzeroRow n K
  let Q (g : NormOneG) (t : Idele K) :=
    test g (rowScaleRight t g.val e₀)*η.zetaTwist ((N:ℂ)*s) t
  have hQ : Measurable (Function.uncurry Q) := by
    have hm := (continuous_rowScaleRight_normOne_prod (K:=K) (n:=N) e₀).prodMk continuous_fst
    have htest := (D.continuous_testAtWeight_zero_eval μ χ₁ χ₂ S₁ S₂ hS₁ hS₂).comp hm
    exact htest.measurable.mul ((η.continuous_zetaTwist ((N:ℂ)*s)).measurable.comp measurable_snd)
  have he (g : NormOneG) (t : Idele K) (c : C) :
      Q (rationalNormOneGL N K c.out⁻¹*g) t=
        test g (rowScaleRight t g.val (diagVec (Fin N) K (eC c).val))*
          η.zetaTwist ((N:ℂ)*s) t := by
    have hrow : (eC c).val=lastMatrixRow c.out⁻¹ := by
      simpa [eC,inverseCoset_out_inv] using mirabolicCosetEquivNonzeroRow_apply c.out⁻¹
    dsimp only [Q]
    rw [D.testAtWeight_rational_left,hrow,rowScaleRight_diagVec_lastMatrixRow t g.val c.out⁻¹]
    rfl
  obtain ⟨B,hB,hB₀,hBd⟩ := D.exists_mirabolicTheta_abs_majorant μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ η hs
  have hμ : μ (exactDomain (rationalNormOneGL N K).range)<⊤ := by
    have hm := Reduction.normOneAutomorphicMeasure_finite N μ
    rw [normOneAutomorphicMeasure,leftQuotientMeasure,Measure.map_apply (measurable_inverseCoset _) MeasurableSet.univ,
      Set.preimage_univ,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] at hm
    exact hm
  have hBt : (∫⁻ t,ENNReal.ofReal (B t) ∂Idele.classSlice K)<⊤ := by
    have h := hB.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (.of_forall hB₀)] at h
    exact h
  have hfin : (∫⁻ g in exactDomain (rationalNormOneGL N K).range,∫⁻ t,
      ∑' c : C,‖Q (rationalNormOneGL N K c.out⁻¹*g) t‖ₑ ∂Idele.classSlice K ∂μ)<⊤ := by
    calc
      _ ≤ ∫⁻ _g in exactDomain (rationalNormOneGL N K).range,
          ∫⁻ t,ENNReal.ofReal (B t) ∂Idele.classSlice K ∂μ := by
        apply lintegral_mono
        intro g
        apply lintegral_mono
        intro t
        simp_rw [he g t]
        exact (eC.tsum_eq (fun ξ : {x : Fin N→K // x≠0}=>
          ‖test g (rowScaleRight t g.val (diagVec (Fin N) K ξ.val))*
            η.zetaTwist ((N:ℂ)*s) t‖ₑ)).le.trans (hBd g t)
      _ < ⊤ := by
        rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
        exact ENNReal.mul_lt_top hBt hμ
  refine ⟨integrable_mirabolicDomain_prod_of_rational_sum μ Q hQ hfin,?_⟩
  unfold CompactCuspRowFamily.globalRaw CompactCuspRowFamily.globalNum
  rw [←integral_div]
  have hraw :
      (∫ g in exactDomain (rationalNormOneGL N K).range,
        mirabolicCompletedNum (test g) η g.val a s / mirabolicDenom N η a s ∂μ)=
      ∫ g in exactDomain (rationalNormOneGL N K).range,∫ t,
        ∑' c : C,Q (rationalNormOneGL N K c.out⁻¹*g) t ∂Idele.classSlice K ∂μ := by
    apply integral_congr_ae
    filter_upwards [] with g
    change mirabolicRaw (test g) η g.val a s=_
    rw [mirabolicRaw_eq_zeta (Nat.succ_pos n)
      (D.testAtWeight_mem μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ 0 g) η g.val ha (by linarith),
      show determinantModulus N K g.val=1 from g.property,Complex.ofReal_one,Complex.one_cpow,one_mul]
    unfold mirabolicZeta Thesis.Tate.zeta Thesis.Tate.twist
    apply integral_congr_ae
    filter_upwards [] with t
    simp_rw [he g t]
    have ht := eC.tsum_eq (fun ξ : {x : Fin N→K // x≠0}=>
      test g (rowScaleRight t g.val (diagVec (Fin N) K ξ.val))*η.zetaTwist ((N:ℂ)*s) t)
    rw [mirabolicTheta,←tsum_mul_right]
    exact ht.symm
  rw [hraw,integral_tsum_mirabolicDomain μ Q hQ hfin]
  apply integral_congr_ae
  filter_upwards [] with t
  exact integral_mul_const _ _

end TruthMines.Core.NumberTheory.Automorphic.Global
end
