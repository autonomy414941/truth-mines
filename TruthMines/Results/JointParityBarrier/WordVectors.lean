module
public import TruthMines.Results.JointParityBarrier.WordPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Features of an entire sum of words. The cost depends on the sum of norms, independent of the size of the index set. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

variable {n k : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {σ I : Type} [DecidableEq σ] [Fintype σ] [Fintype I]
local notation "EndE" => E →L[ℂ] E

private theorem weighted (a f : I → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∑ i, |f i| * a i)^2 ≤ (∑ i, a i) * ∑ i, (f i)^2 * a i := by
  have he (i : I) : Real.sqrt (a i) * (|f i| * Real.sqrt (a i)) = |f i| * a i := by
    rw [mul_left_comm, ← sq, Real.sq_sqrt (ha i)]
  have hr := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (a i))
    (fun i => |f i| * Real.sqrt (a i))
  simpa only [he, mul_pow, sq_abs, Real.sq_sqrt (ha _)] using hr

omit [CompleteSpace E] in
private theorem bound_features {k : ℕ} {c : ℝ} (A : I → E →L[ℂ] E) (X : I → Finset σ)
    (b : Bool) (hX : ∀ i, (X i).card ≤ k) (hc : ∑ i, ‖A i‖ ≤ c) {u : E} (hu : ‖u‖ ≤ 1) :
    ∑ q, ‖∑ i, feature b (X i) q • A i u‖^2 ≤ 3^k * c^2 := by
  have hn : 0 ≤ c := le_trans (by positivity) hc
  calc
    _ ≤ ∑ q, (∑ i, |feature b (X i) q| * ‖A i‖)^2 := by
      refine sum_le_sum fun q _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      apply (norm_sum_le _ _).trans
      refine sum_le_sum fun i _ => ?_
      rw [norm_smul, Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact ((A i).le_opNorm u).trans (mul_le_of_le_one_right (norm_nonneg _) hu)
    _ ≤ ∑ q, (∑ i, ‖A i‖) * ∑ i, feature b (X i) q ^ 2 * ‖A i‖ :=
      sum_le_sum fun q _ => weighted (fun i => ‖A i‖) (fun i => feature b (X i) q)
        (fun _ => norm_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum, sum_comm]
      simp only [← sum_mul, feature_sq]
      have h₁ : ∑ i, 3^(X i).card * ‖A i‖ ≤ 3^k*c := by
        calc
          _ ≤ ∑ i, 3^k * ‖A i‖ := sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hX i)) (norm_nonneg _)
          _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hc (by positivity)
      refine (mul_le_mul hc h₁ (by positivity) hn).trans_eq ?_
      ring

@[expose] public def Terms.vec (D : Terms n E I σ) (b : Bool)
    (u : Label n → E) (q : σ → Fin 3) (s : Label n) : E :=
  ∑ i, feature b (D.mark i s) q • D.op i s (u s)

@[expose] public def Terms.dual (D : Terms n E I σ)
    (u : Label n → E) (q : σ → Fin 3) (s : Label n) : E :=
  ∑ i, feature true (D.mark i s) q • (star (D.op i s)) (u s)

variable {D : Terms n E I σ} {G : Grading E σ} {side : Bool} {c : ℝ}

omit [CompleteSpace E] in
public theorem Terms.Bounded.vec (h : D.Bounded G side k c)
    {u : Label n → E} (hu : ∀ s, ‖u s‖ ≤ 1) :
    ∑ q, ∑ s, ‖D.vec side u q s‖^2 ≤ (3^k*c^2)*2^n := by
  rw [sum_comm]
  refine (sum_le_sum (s := univ) (fun s _ => bound_features
    (fun i => D.op i s) (fun i => D.mark i s) side (fun i => h.size i s) (h.cost s) (hu s))).trans_eq ?_
  simp [mul_comm]

public theorem Terms.Bounded.dual (h : D.Bounded G side k c)
    {u : Label n → E} (hu : ∀ s, ‖u s‖ ≤ 1) :
    ∑ q, ∑ s, ‖D.dual u q s‖^2 ≤ (3^k*c^2)*2^n := by
  have hc (s : Label n) : ∑ i, ‖star (D.op i s)‖ ≤ c := by
    simp only [ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.norm_map]
    exact h.cost s
  rw [sum_comm]
  refine (sum_le_sum (s := univ) (fun s _ => bound_features
    (fun i => star (D.op i s)) (fun i => D.mark i s) true (fun i => h.size i s) (hc s) (hu s))).trans_eq ?_
  simp [mul_comm]

end
end TruthMines.Results.JointParityBarrier
