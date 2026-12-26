module

public import TruthMines.Results.AlphabetReduction.MeasuredEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The two child information costs add to twice the entropy drop. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.AlphabetReduction

open Finset Matrix TruthMines.Core TruthMines.Core.InformationTheory
open TruthMines.Core.InformationTheory.Quantum
open scoped Classical MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

def cost (ρ σ : DensityMatrix I) : ℝ := posDefRelativeEntropy ρ.mat σ.mat

private theorem trace_log (ρ : DensityMatrix I) :
    (ρ.mat * CFC.log ρ.mat).trace.re = -ρ.vonNeumannEntropy := by
  rw [mul_cfc_log_eq_neg_cfc_negMulLog ρ.isHermitian, trace_neg, Complex.neg_re]
  exact congrArg Neg.neg ρ.matrixVonNeumannTraceEntropy_mat

def fair : Law Bool := Law.uniform Bool

theorem fair_mean (f : Bool → ℝ) : fair.mean f = (f false + f true) / 2 := by
  simp [Law.mean, fair, Law.uniform]
  ring

omit [DecidableEq I] in
theorem mean_mat (ρ : Bool → DensityMatrix I) :
    (meanState fair ρ).mat = (2⁻¹ : ℝ) • ((ρ false).mat + (ρ true).mat) := by
  simp [meanState, fair, Law.uniform, smul_add, add_comm]

theorem sum_cost (ρ : Bool → DensityMatrix I) (σ : DensityMatrix I)
    (hs : σ = meanState fair ρ) :
    cost (ρ false) σ + cost (ρ true) σ =
      2 * σ.vonNeumannEntropy - (ρ false).vonNeumannEntropy -
        (ρ true).vonNeumannEntropy := by
  have hm : (ρ false).mat + (ρ true).mat = (2:ℝ) • σ.mat := by
    rw [hs, mean_mat, smul_smul, mul_inv_cancel₀ (two_ne_zero (α := ℝ)), one_smul]
  have ht := trace_log σ
  have h := congrArg (fun M : Matrix I I ℂ => (M * CFC.log σ.mat).trace.re) hm
  simp only [Matrix.add_mul, Matrix.smul_mul, trace_add, Complex.add_re, trace_smul,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, ht] at h
  simp only [cost, posDefRelativeEntropy, Matrix.mul_sub, trace_sub, Complex.sub_re, trace_log]
  linarith

private theorem measure_mean (ρ : Bool → DensityMatrix I) (M : FinitePOVM Bool I) :
    M.channel.applyDensity (meanState fair ρ) =
      meanState fair (fun i => M.channel.applyDensity (ρ i)) := by
  apply DensityMatrix.ext
  simp only [QuantumChannel.applyDensity_mat, mean_mat]
  exact (map_smul M.channel.map (↑(2⁻¹ : ℝ) : ℂ) ((ρ false).mat + (ρ true).mat)).trans
    (congrArg ((↑(2⁻¹ : ℝ) : ℂ) • ·) (map_add M.channel.map (ρ false).mat (ρ true).mat))

private theorem fair_positive (b : Bool) : 0 < fair.w b := by
  simp [fair, Law.uniform]

private theorem born_mean (ρ : Bool → DensityMatrix I) (M : FinitePOVM Bool I) (i : Bool) :
    (M.outcomeLaw (meanState fair ρ)).w i =
    ((M.outcomeLaw (ρ false)).w i + (M.outcomeLaw (ρ true)).w i) / 2 := by
  simp only [FinitePOVM.outcomeLaw, mean_mat, Matrix.mul_smul, Matrix.mul_add, trace_smul,
    trace_add, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.add_re]
  ring

theorem test_cost (ρ : Bool → DensityMatrix I) (b : Bool) (σ : DensityMatrix I)
    (hs : σ = meanState fair ρ) (M : FinitePOVM Bool I) :
    (Real.sqrt ((M.outcomeLaw (ρ b)).w true) - Real.sqrt ((M.outcomeLaw σ).w true))^2 ≤
      cost (ρ b) σ := by
  subst σ
  have hin := component_supportedOn_mean fair ρ b (fair_positive b)
  have hout := component_supportedOn_mean fair (fun i => M.channel.applyDensity (ρ i))
    b (fair_positive b)
  rw [← measure_mean] at hout
  have hd := M.channel.matrixUmegakiRelativeEntropy_le (ρ b).posSemidef
    (meanState fair ρ).posSemidef
  change matrixUmegakiRelativeEntropy (M.channel.applyDensity (ρ b)).mat
      (M.channel.applyDensity (meanState fair ρ)).mat ≤ _ at hd
  rw [matrixUmegakiRelativeEntropy_of_supported hout, matrixUmegakiRelativeEntropy_of_supported hin,
    M.applyDensity_channel, M.applyDensity_channel] at hd
  refine (measured_root _ _ ?_ true).trans (EReal.coe_le_coe_iff.mp hd)
  intro i hi
  rw [born_mean] at hi
  have hf := (M.outcomeLaw (ρ false)).nonneg i
  have ht := (M.outcomeLaw (ρ true)).nonneg i
  cases b <;> linarith

end TruthMines.Results.AlphabetReduction
