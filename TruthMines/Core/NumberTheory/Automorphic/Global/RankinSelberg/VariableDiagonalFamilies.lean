/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.VariableCuspRepresentatives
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

/-- The unchanged finite tensor evaluated at a genuine adelic row. -/
def CompactCuspRowFamily.finiteRowWeight (x : Fin (n+1)→Adele K) : ℂ :=
  ∏ᶠ v : FinPlace K,D.finiteTensor.fin v (toLocal (Fin (n+1)) K x (.fin v))

theorem CompactCuspRowFamily.continuous_finiteRowWeight :
    Continuous (D.finiteRowWeight μ χ₁ χ₂ S₁ S₂ hS₁ hS₂) := by
  have h := (restrictedTensor_continuous (fun _ : Rows=>(1:ℂ)) D.finiteTensor.fin
    continuous_const (fun v=>(D.finiteTensor.finite_test v).1.continuous)
    (D.finiteTensor.standard.mono fun v hv x hx=>by rw [hv,basicVec,indicator_of_mem hx])).comp
      (toLocal_continuous (Fin (n+1)) K)
  change Continuous (fun x : Fin (n+1)→Adele K=>∏ᶠ v : FinPlace K,D.finiteTensor.fin v (toLocal (Fin (n+1)) K x (.fin v)))
  simpa only [Function.comp_def,restrictedTensor,one_mul] using h

/-- The two actual cusp representatives at a row, using the same
compact cutoffs that define the variable tensor. -/
theorem CompactCuspRowFamily.test_zero_eq_cusp_pair
    (g : NormOneG) (x : Fin (n+1)→Adele K) :
    (D.testAtWeight μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ 0 g).eval x=
      ((compactArchCuspFamily μ χ₁ S₁ hS₁ D.bump f₁
        (fun w=>toLocal (Fin (n+1)) K x (.inf w))).val.val g.val*
        starRingEnd ℂ ((compactArchCuspFamily μ χ₂ S₂ hS₂ D.bump f₂
          (fun w=>toLocal (Fin (n+1)) K x (.inf w))).val.val g.val))*
      D.finiteRowWeight μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ x := by
  unfold CompactCuspRowFamily.testAtWeight RestrictedTest.eval restrictedTensor RestrictedTest.withArch
  change D.weighted 0 _ g * _ = _
  rw [D.weighted_values]
  simp only [weightedCuspEval,pow_zero,one_smul]
  rfl

set_option maxHeartbeats 600000 in
theorem CompactCuspRowFamily.exists_left_diagonal
    (hf : IsArchRapidSmooth μ χ₁ S₁ hS₁ f₁) :
    ∃ E : CompactCuspRowFamily μ χ₁ χ₁ S₁ S₁ hS₁ hS₁ F f₁ f₁,
      E.bump=D.bump ∧ E.finiteTensor=D.finiteTensor := by
  choose Z hZ using fun k : ℕ=>exists_weightedSchwartz_orbit_pair
    μ χ₁ χ₁ S₁ S₁ hS₁ hS₁ k f₁ f₁ hf hf
      D.bump D.bump_smooth D.bump_compact isOpen_archMirabolicRowDomain D.bump_domain
        (fun x : Rows=>(archMirabolicRowSection x)⁻¹) contDiffOn_archMirabolicRowSection_inv_val
  refine ⟨⟨D.bump,D.bump_smooth,D.bump_compact,D.bump_domain,D.bump_one,
      D.finiteTensor,D.finite_good,?_,Z,hZ⟩,rfl,rfl⟩
  intro v hv
  obtain ⟨h₁,h₂,h₃⟩ := D.finite_bad v hv
  refine ⟨h₁,h₂,fun x hx=>?_⟩
  obtain ⟨h,hf₁,_⟩ := h₃ x hx
  exact ⟨h,hf₁,hf₁⟩

set_option maxHeartbeats 600000 in
theorem CompactCuspRowFamily.exists_right_diagonal
    (hf : IsArchRapidSmooth μ χ₂ S₂ hS₂ f₂) :
    ∃ E : CompactCuspRowFamily μ χ₂ χ₂ S₂ S₂ hS₂ hS₂ F f₂ f₂,
      E.bump=D.bump ∧ E.finiteTensor=D.finiteTensor := by
  choose Z hZ using fun k : ℕ=>exists_weightedSchwartz_orbit_pair
    μ χ₂ χ₂ S₂ S₂ hS₂ hS₂ k f₂ f₂ hf hf
      D.bump D.bump_smooth D.bump_compact isOpen_archMirabolicRowDomain D.bump_domain
        (fun x : Rows=>(archMirabolicRowSection x)⁻¹) contDiffOn_archMirabolicRowSection_inv_val
  refine ⟨⟨D.bump,D.bump_smooth,D.bump_compact,D.bump_domain,D.bump_one,
      D.finiteTensor,D.finite_good,?_,Z,hZ⟩,rfl,rfl⟩
  intro v hv
  obtain ⟨h₁,h₂,h₃⟩ := D.finite_bad v hv
  refine ⟨h₁,h₂,fun x hx=>?_⟩
  obtain ⟨h,_,hf₂⟩ := h₃ x hx
  exact ⟨h,hf₂,hf₂⟩

end TruthMines.Core.NumberTheory.Automorphic.Global
end
