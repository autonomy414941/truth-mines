module
public import TruthMines.Results.DistributedReadoutBarrier.Statement
public import TruthMines.Results.DistributedReadoutBarrier.ReportBias
public import TruthMines.Results.DistributedReadoutBarrier.Completeness
public import TruthMines.Results.DistributedReadoutBarrier.Energy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The vertex and output penalties force a constant cost on every physical state. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α : Type} [Fintype α] {G : Op α} {s k : ℕ} {w : α → ℕ}
  {r a : ℝ} {D : Decoder α}


private theorem report_cost (D : Decoder α) (v : α → ℂ) :
    energy D.report v = ∑ x, if D.threshold < D.weight x then ‖v x‖^2 else 0 := by
  classical
  unfold energy overlap dotProduct Decoder.report
  rw [Complex.re_sum]
  apply sum_congr rfl
  intro x _
  rw [Matrix.mulVec_diagonal, Pi.star_apply]
  split
  · rw [one_mul, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  · simp

private theorem cost_shift (D : Decoder α) (v u : α → ℂ) :
    2 * energy D.report (v-u) ≤ 6 * energy D.report v + 3 * vectorNormSq u := by
  rw [report_cost, report_cost]
  unfold vectorNormSq
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  split
  · rw [Pi.sub_apply]
    have h : ‖v i - u i‖^2 ≤ (‖v i‖ + ‖u i‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) _
    nlinarith [sq_nonneg (2*‖v i‖ - ‖u i‖)]
  · simp only [mul_zero, zero_add]
    positivity

public theorem decoder_single (hD : D.valid) (v : α → ℂ) :
    vectorNormSq v ≤ 4 * (energy D.vertex v + 2 * energy D.report v) := by
  have h : D.vertex *ᵥ (v - D.vertex *ᵥ v) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hD.2.1, sub_self]
  obtain ⟨he,hn⟩ := energy_proj hD.1 hD.2.1 v
  have hlo := tilted_kernel hD h
  rw [← report_cost, hn] at hlo
  have hhi := cost_shift D v (D.vertex *ᵥ v)
  rw [← he] at hhi
  have hr : 0 ≤ energy D.report v := by
    rw [report_cost]
    apply sum_nonneg
    intro i _
    split
    · exact sq_nonneg _
    · exact le_rfl
  linarith

private theorem elin (X Y : Op α) (v : α → ℂ) :
    energy (X+Y) v = energy X v + energy Y v := by
  unfold energy overlap
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]

private theorem escale (X : Op α) (v : α → ℂ) (t : ℝ) :
    energy ((t:ℂ) • X) v = t * energy X v := by
  unfold energy overlap
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

public theorem decoder_verified : Claim.open_decoder := by
  intro α inst m D p E hD hp ht he v hv
  let W := fun i => (D i).vertex + (2:ℂ) • (D i).report
  have hl (i : Fin m) : 1/4 ≤ energy (W i) v := by
    have hh := decoder_single (hD i) v
    rw [hv] at hh
    unfold W
    rw [elin, show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, escale]
    linarith
  have ha : 1/16 ≤ ∑ i, (p i / 4) * energy (W i) v := by
    apply le_trans (b := ∑ i, p i / 4 * (1/4))
    · rw [← sum_mul, ← sum_div, ht]
      norm_num
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hl i) (div_nonneg (hp i) (by norm_num))
  rw [decoderHamiltonian, elin, escale, energy_weighted W (fun i => p i / 4)]
  exact ha.trans (le_add_of_nonneg_left (mul_nonneg (by norm_num) (he.2 _).1))

end
end TruthMines.Results.DistributedReadoutBarrier
