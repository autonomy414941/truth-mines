module
public import TruthMines.Results.DistributedReadoutBarrier.KernelReadout
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Edge-plus-output energy for an arbitrary physical state. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {l : ℕ} {μ ρ : ℝ}


public theorem norm_self {α : Type} [Fintype α] (v : α → ℂ) : (overlap v v).re = vectorNormSq v := by
  unfold overlap dotProduct vectorNormSq
  simp only [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.re_sum, Complex.ofReal_re]

public theorem energy_proj {α : Type} [Fintype α] {G : Op α}
    (hh : G.IsHermitian) (hp : G * G = G) (v : α → ℂ) :
    energy G v = vectorNormSq (G *ᵥ v) ∧
    vectorNormSq (v - G *ᵥ v) = vectorNormSq v - energy G v := by
  have e : G *ᵥ (v - G *ᵥ v) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hp, sub_self]
  constructor
  · rw [← norm_self]
    unfold energy overlap
    rw [Matrix.star_mulVec, hh.eq, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hp]
  · rw [← norm_self, ← norm_self]
    unfold energy overlap
    rw [star_sub, sub_dotProduct, Matrix.star_mulVec, hh.eq, ← Matrix.dotProduct_mulVec, e,
      dotProduct_zero, sub_zero, dotProduct_sub, Complex.sub_re]

private theorem sector_sub (s : Fin l → Bool) (v w : Fin l → ℂ) :
    sector s (v-w) ≤ 2 * (sector s v + vectorNormSq w) := by
  unfold sector vectorNormSq
  rw [← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro p _
  split
  · rw [Pi.sub_apply]
    have h : ‖v p - w p‖^2 ≤ (‖v p‖ + ‖w p‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) _
    nlinarith [sq_nonneg (‖v p‖ - ‖w p‖)]
  · positivity

public theorem cost_bound {Y : EdgeRead l} (hY : Y.valid ρ μ) (hr : 0 < ρ)
    (hm : 0 ≤ μ) (hu : μ ≤ 1/8) (v : Fin l → ℂ) (hv : vectorNormSq v = 1) :
    (ρ^2 / (ρ^2 + μ))^2 ≤ 36 * Y.cost v := by
  have e : Y.edge *ᵥ (v - Y.edge *ᵥ v) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hY.2.1, sub_self]
  obtain ⟨he,hs⟩ := energy_proj hY.1 hY.2.1 v
  have lo := uniform_kernel hY hr hm hu e
  have hi := sector_sub Y.reject v (Y.edge *ᵥ v)
  have nn : 0 ≤ energy Y.edge v := he.symm ▸ sum_nonneg (fun _ _ => sq_nonneg _)
  have hu1 : (ρ^2 / (ρ^2 + μ))^2 ≤ 1 := by
    have h : ρ^2 / (ρ^2 + μ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    simpa using pow_le_pow_left₀ (by positivity) h 2
  rw [hs, hv] at lo
  rw [← he] at hi
  unfold EdgeRead.cost
  linarith [mul_le_mul_of_nonneg_right hu1 nn, terminal_nonneg Y.reject v]

public theorem weighted_cost_bound {t : ℕ} (Y : Fin t → EdgeRead l) (p : Fin t → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hY : ∀ i, (Y i).valid ρ μ)
    (hr : 0 < ρ) (hm : 0 ≤ μ) (hu : μ ≤ 1/8) (v : Fin l → ℂ) (hv : vectorNormSq v = 1) :
    (ρ^2 / (ρ^2 + μ))^2 ≤ 36 * ∑ i, p i * (Y i).cost v := by
  calc
    _ = ∑ i, p i * (ρ^2 / (ρ^2 + μ))^2 := by rw [← sum_mul, hs, one_mul]
    _ ≤ ∑ i, p i * (36 * (Y i).cost v) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (cost_bound (hY i) hr hm hu v hv) (hp i)
    _ = _ := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

end
end TruthMines.Results.DistributedReadoutBarrier
