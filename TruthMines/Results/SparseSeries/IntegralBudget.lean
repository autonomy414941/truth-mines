module

public import TruthMines.Core.NumberTheory.Arith.AlgHeight.TraceCoordinates

/-!
# Height and integral-coordinate budgets for products

Keep the original product of all reduced integral-basis coordinate
denominators, rather than changing the numerical budget of the sparse-series
proof to the potentially different canonical denominator. Uniform height
and coordinate estimates come from the shared arithmetic library.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseSeries

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.IntegralBasisHeight
open Filter Real Finset Module
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]

/-- Product of the reduced denominators of the actual integral-basis coordinates. -/
def clear (x : K) : ℕ := ∏ i, ((NumberField.integralBasis K).repr x i).den

theorem clear_pos (x : K) : 0 < clear x :=
  prod_pos fun _ _ => Rat.den_pos _

theorem integral_clear (x : K) : IsIntegral ℤ ((clear x : K) * x) := by
  have h : (clear x : K) * x =
      ∑ i, ((clear x : ℚ) * (NumberField.integralBasis K).repr x i) • NumberField.integralBasis K i := by
    conv_lhs => rhs; rw [← (NumberField.integralBasis K).sum_repr x]
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by simp [Rat.smul_def, mul_assoc]
  rw [h]
  apply IsIntegral.sum
  intro i hi
  obtain ⟨k, hk⟩ := dvd_prod_of_mem (fun j => ((NumberField.integralBasis K).repr x j).den) hi
  rw [show clear x = _ from hk, Nat.cast_mul, mul_comm _ (k : ℚ), mul_assoc,
    Rat.den_mul_eq_num, Rat.smul_def, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast,
    NumberField.integralBasis_apply]
  exact ((isIntegral_natCast _).mul (isIntegral_intCast _)).mul
    (NumberField.RingOfIntegers.isIntegral_coe ((NumberField.RingOfIntegers.basis K) i))

theorem integral_coord (x : K) (d : ℕ) (h : IsIntegral ℤ ((d : K) * x)) (i : Free.ChooseBasisIndex ℤ (𝓞 K)) :
    ∃ p : ℤ, (p : ℚ) = d * (NumberField.integralBasis K).repr x i := by
  let a : 𝓞 K := ⟨_, h⟩
  refine ⟨(NumberField.RingOfIntegers.basis K).repr a i, ?_⟩
  have he := NumberField.integralBasis_repr_apply K a i
  refine he.symm.trans ?_
  change ((NumberField.integralBasis K).repr ((d : K) * x)) i = _
  rw [← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul]

/-- Height budget for an element used as a factor, including a common
denominator for its coordinates. -/
def cost (x : K) : ℝ := height x + log (clear x : ℝ)

theorem height_le_cost (x : K) : height x ≤ cost x :=
  le_add_of_nonneg_right (log_natCast_nonneg _)

theorem cost_nonneg (x : K) : 0 ≤ cost x :=
  (height_nonneg x).trans (height_le_cost x)

theorem log_clear_le (x : K) : log (clear x : ℝ) ≤ cost x :=
  le_add_of_nonneg_left (height_nonneg x)

theorem cost_bound (K : Type) [Field K] [NumberField K] :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ x : K, cost x ≤ H * (1 + height x) := by
  obtain ⟨C, hC, hc⟩ := coord_height K
  refine ⟨1 + Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 K)) * C, by positivity, fun x => ?_⟩
  rw [cost, clear, Nat.cast_prod, log_prod
    (fun i _ => by exact_mod_cast ((NumberField.integralBasis K).repr x i).den_pos.ne' : ∀ i ∈ univ, (((NumberField.integralBasis K).repr x i).den : ℝ) ≠ 0)]
  have he : ∀ i : Free.ChooseBasisIndex ℤ (𝓞 K), log (((NumberField.integralBasis K).repr x i).den : ℝ) ≤ C * (1 + height x) := fun i =>
    (log_le_iff_le_exp (by exact_mod_cast ((NumberField.integralBasis K).repr x i).den_pos)).mpr
      ((height_rat_num_den_bounds _).2.trans (exp_le_exp.mpr (hc _ _)))
  refine (add_le_add le_rfl (sum_le_sum (fun i _ => he i))).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  linarith

variable {d e : ℕ} {H G : ℝ} {x y : K}

/-- A common integral multiple and an absolute height sharing one logarithmic budget. -/
structure Covers (d : ℕ) (H : ℝ) (x : K) : Prop where
  pos : 0 < d
  small : log d ≤ H
  integral : IsIntegral ℤ ((d : K) * x)
  ht : height x ≤ H

namespace Covers

theorem mono (h : Covers d H x) (hg : H ≤ G) : Covers d G x :=
  ⟨h.pos, h.small.trans hg, h.integral, h.ht.trans hg⟩

theorem mul (h : Covers d H x) (g : Covers e G y) : Covers (d*e) (H+G) (x*y) := by
  refine ⟨Nat.mul_pos h.pos g.pos, ?_, ?_, (height_mul_le ..).trans (add_le_add h.ht g.ht)⟩
  · rw [Nat.cast_mul, log_mul (by exact_mod_cast h.pos.ne') (by exact_mod_cast g.pos.ne')]
    exact add_le_add h.small g.small
  · rw [Nat.cast_mul, mul_mul_mul_comm]
    exact h.integral.mul g.integral

theorem conjugate (h : Covers d H x) (τ : K ≃ₐ[ℚ] K) : Covers d H (τ x) := by
  refine ⟨h.pos, h.small, ?_, by rw [height_map]; exact h.ht⟩
  simpa only [map_mul, map_natCast] using h.integral.map τ

theorem power (x : K) {p q : ℕ} (h : p ≤ q) :
    Covers (clear x ^ q) (q * cost x) (x ^ p) := by
  refine ⟨pow_pos (clear_pos x) _, ?_, ?_, ?_⟩
  · rw [Nat.cast_pow, log_pow]
    exact mul_le_mul_of_nonneg_left (log_clear_le _) (Nat.cast_nonneg _)
  · rw [Nat.cast_pow, ← Nat.sub_add_cancel h, pow_add, mul_assoc, ← mul_pow]
    exact (isIntegral_natCast _).pow _ |>.mul ((integral_clear _).pow _)
  · rw [height_pow]
    exact mul_le_mul (Nat.cast_le.mpr h) (height_le_cost _) (height_nonneg _) (Nat.cast_nonneg _)

theorem product {ι : Type} [Fintype ι] {d : ι → ℕ} {H : ι → ℝ} {x : ι → K}
    (h : ∀ i, Covers (d i) (H i) (x i)) :
    Covers (∏ i, d i) (∑ i, H i) (∏ i, x i) := by
  refine ⟨prod_pos fun i _ => (h i).pos, ?_, ?_,
    (height_prod_le ..).trans (sum_le_sum fun i _ => (h i).ht)⟩
  · rw [Nat.cast_prod, log_prod
      (show ∀ i ∈ univ, (d i : ℝ) ≠ 0 from fun i _ => by exact_mod_cast (h i).pos.ne')]
    exact sum_le_sum fun i _ => (h i).small
  · rw [Nat.cast_prod, ← prod_mul_distrib]
    exact IsIntegral.prod _ fun i _ => (h i).integral

end Covers

end TruthMines.SparseSeries
