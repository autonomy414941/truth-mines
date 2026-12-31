module
public import TruthMines.Results.JointParityBarrier.Statement.Logical
public import TruthMines.Results.JointParityBarrier.Phase
public import TruthMines.Results.JointParityBarrier.Polynomial
public import TruthMines.Results.JointParityBarrier.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! One-sided products have additive support and multiplicative sum of norms. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

variable {n k : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {σ I : Type} [DecidableEq σ] [Fintype σ] [Fintype I]
local notation "EndE" => E →L[ℂ] E

@[expose] public def Terms.double (D : Terms n E I σ) : Terms n E (I × I) σ where
  op p s := D.op p.1 s * D.op p.2 s
  mark p s := symmDiff (D.mark p.1 s) (D.mark p.2 s)

@[expose] public def Terms.shift (D : Terms n E I σ) (a r : ℝ) : Terms n E (Option I) σ where
  op i s := i.elim (a • (1 : EndE)) (fun h => r • D.op h s)
  mark i s := i.elim ∅ (fun h => D.mark h s)

variable {D : Terms n E I σ} {G : Grading E σ} {side : Bool} {c : ℝ}

omit [Fintype σ] [DecidableEq σ] in
public theorem Terms.shift_eval (D : Terms n E I σ) (a r : ℝ) (s : Label n) :
    (D.shift a r).value s = a • (1 : EndE) + r • D.value s := by
  simp only [Terms.value, Terms.shift, Fintype.sum_option, Option.elim, smul_sum]

omit [Fintype σ] in
public theorem Terms.double_eval (D : Terms n E I σ) (s : Label n) :
    D.double.value s = D.value s * D.value s := by
  rw [value, value, Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  rfl

public theorem Terms.Bounded.double (h : D.Bounded G side k c) :
    D.double.Bounded G side (2*k) (c^2) where
  words _ s := G.product (h.words _ s) (h.words _ s)
  size _ s := mark_size (h.size _ s) (h.size _ s)
  cost s := by
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ i, ∑ j, ‖D.op i s‖ * ‖D.op j s‖ :=
        sum_le_sum fun _ _ => sum_le_sum fun _ _ => norm_mul_le _ _
      _ = (∑ i, ‖D.op i s‖)^2 := by simp only [← mul_sum, ← sum_mul, sq]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (h.cost s) 2

public theorem Terms.Bounded.shift (h : D.Bounded G side k c) (a r : ℝ) :
    (D.shift a r).Bounded G side k (|a| + |r| * c) where
  words i s := by
    cases i with
    | none => exact G.scale _ (G.unit _)
    | some i => exact G.scale _ (h.words i s)
  size i s := by
    cases i with
    | none => simp [Terms.shift]
    | some i => exact h.size i s
  cost s := by
    simp only [Terms.shift, Fintype.sum_option, Option.elim, norm_smul, Real.norm_eq_abs, ← mul_sum]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by intro x; simp))) (mul_le_mul_of_nonneg_left (h.cost s) (abs_nonneg _))

variable {A : Label n → E →L[ℂ] E}

public theorem expands.shift (h : expands G side A k c) (a r : ℝ) {d : ℝ}
    (hd : |a| + |r| * c ≤ d) :
    expands G side (fun s => a • (1 : EndE) + r • A s) k d := by
  obtain ⟨ι, hi, D, hD, rfl⟩ := h
  have hz := hD.shift a r
  refine ⟨_, inferInstance, D.shift a r, ⟨hz.words, hz.size, fun s => (hz.cost s).trans hd⟩, ?_⟩
  exact funext (D.shift_eval a r)

public theorem expands.double (h : expands G side A k c) :
    expands G side (fun s => A s * A s) (2*k) (c^2) := by
  obtain ⟨ι, hi, D, hD, rfl⟩ := h
  exact ⟨_, inferInstance, _, hD.double, funext D.double_eval⟩

public theorem expands.filter (h : expands G side A k c) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (j : ℕ) :
    expands G side (fun s => test (A s) b j) (2^j*k) (budget 0 c j) := by
  induction j with
  | zero =>
    have h₀ := h.shift (1+b) (-1) (d := c+2) (by
      rw [abs_of_nonneg (by positivity : 0 ≤ 1+b), abs_neg, abs_one]; linarith)
    simpa only [test, add_smul, neg_smul, one_smul, zero_mul, pow_zero, one_mul, budget,
      sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h₀
  | succ j ih =>
    have h₁ := ih.double.shift (-1) 2 (d := budget 0 c (j+1)) (by
      rw [budget, mul_zero, pow_zero, mul_one]; norm_num; linarith)
    simpa only [test, neg_smul, one_smul, pow_succ', mul_assoc] using h₁

end
end TruthMines.Results.JointParityBarrier
