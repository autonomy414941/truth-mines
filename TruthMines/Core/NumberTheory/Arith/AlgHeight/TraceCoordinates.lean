module

public import TruthMines.Core.NumberTheory.Arith.AlgHeight.Operations
public import TruthMines.Core.NumberTheory.Arith.AlgHeight.Rational
public import TruthMines.Core.NumberTheory.Transcendence.Basic
public import Mathlib.RingTheory.Trace.Basic

/-!
# Heights of traces and integral-basis coordinates

The absolute logarithmic height bounds the field trace via the sum of
embeddings. In a fixed number field the rational integral-basis coordinates
are controlled by the trace-dual basis; a single exponential scale
bounds all such coordinates when height grows linearly.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Arith

open Filter Real Finset Module TruthMines.Core.NumberTheory.Transcendence
open scoped Classical NumberField

/-- At most linear growth of absolute logarithmic height. -/
def LinearHeight {K : Type} [Field K] [CharZero K] (u : ℕ → K) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, height (u n) ≤ B * n

section Trace

variable {K : Type} [Field K] [NumberField K] {u : ℕ → K}

theorem height_trace_le (x : K) :
    height (Algebra.trace ℚ K x) ≤ Real.log (Fintype.card (K →ₐ[ℚ] qbar)) +
      Fintype.card (K →ₐ[ℚ] qbar) * height x := by
  rw [← height_map (algebraMap ℚ qbar), trace_eq_sum_embeddings]
  simpa only [height_map, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    height_sum_le Finset.univ (fun σ : K →ₐ[ℚ] qbar => σ x)

theorem LinearHeight.trace_mul (h : LinearHeight u) (b : K) :
    LinearHeight (fun n => Algebra.trace ℚ K (u n * b)) := by
  obtain ⟨B, hB, h⟩ := h
  let d := Fintype.card (K →ₐ[ℚ] qbar)
  have hc : 0 ≤ Real.log d + d * height b :=
    add_nonneg (Real.log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (height_nonneg _))
  refine ⟨Real.log d + d * height b + d * B,
    add_nonneg hc (mul_nonneg (Nat.cast_nonneg _) hB), ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with n hn h1
  refine (height_trace_le _).trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((height_mul_le _ _).trans (add_le_add hn le_rfl)) (Nat.cast_nonneg _))).trans ?_)
  have h1' : (1 : ℝ) ≤ n := by exact_mod_cast h1
  calc
    _ = (Real.log d + d * height b) + d * B * n := by dsimp [d]; ring
    _ ≤ _ := by rw [add_mul]; exact add_le_add (le_mul_of_one_le_right hc h1') le_rfl

end Trace

namespace IntegralBasisHeight

theorem coord_height (K : Type) [Field K] [NumberField K] :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (x : K) i, height ((NumberField.integralBasis K).repr x i) ≤ H * (1 + height x) := by
  let D := Fintype.card (K →ₐ[ℚ] qbar)
  let A (i : Free.ChooseBasisIndex ℤ (𝓞 K)) := height ((NumberField.integralBasis K).traceDual i)
  have hA (i : Free.ChooseBasisIndex ℤ (𝓞 K)) : 0 ≤ A i := height_nonneg _
  have hB := sum_nonneg (s := univ) (fun i _ => hA i)
  have hc : 0 ≤ log D + D * ∑ i, A i :=
    add_nonneg (log_natCast_nonneg _) (by positivity)
  refine ⟨log D + D * ∑ i, A i + D, by positivity, fun x i => ?_⟩
  rw [← (NumberField.integralBasis K).traceDual_traceDual,
    Basis.traceDual_repr_apply, Algebra.traceForm_apply]
  refine (height_trace_le _).trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((height_mul_le _ _).trans (add_le_add le_rfl
      (single_le_sum (f := A) (fun j _ => hA j) (mem_univ i)))) (Nat.cast_nonneg _))).trans ?_)
  change log D + D * (height x + ∑ j, A j) ≤ _
  nlinarith [height_nonneg x, mul_nonneg hc (height_nonneg x), (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]

/-- All rational coordinates can be bounded after a common scaling
chosen before the list of products is given. -/
theorem coordinate_scale (K : Type) [Field K] [NumberField K] (H : ℝ) :
    ∃ B : ℕ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n → ∀ x : K, height x ≤ H * n →
      ∀ i, ‖(NumberField.integralBasis K).repr x i‖ ≤ (B : ℝ) ^ n := by
  obtain ⟨A,hA,h⟩ := coord_height K
  obtain ⟨B,hB⟩ := exists_nat_gt (exp (A * (1 + H)))
  refine ⟨B, by exact_mod_cast ((exp_pos _).trans hB), fun n hn x hx i => ?_⟩
  refine (height_rat_norm_le _).trans ((exp_le_exp.mpr ((h x i).trans ?_)).trans
    ((exp_nat_mul _ n).le.trans (pow_le_pow_left₀ (exp_pos _).le hB.le n)))
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]) hA

end IntegralBasisHeight

end TruthMines.Core.NumberTheory.Arith
