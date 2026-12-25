/-
Adapted from Danil Pokulevskii, E160Upper/CentreProbability.lean (Apache-2.0).
Source revision and changes are documented in NOTICE.md.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
Finite probability and the exponential moment bound used in the three-level
random centre construction. In particular no independence of distinct test
points is needed; only the independent draws are tensorized.
-/

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real
namespace TruthMines.Results.ProgressionColors.Centres

structure Law (α : Type) [Fintype α] where
  w : α → ℝ
  pos : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1

namespace Law

variable {α : Type} [Fintype α] (p : Law α)

def pr (A : α → Prop) : ℝ := ∑ a, p.w a * if A a then 1 else 0

lemma pr_nonneg (A : α → Prop) : 0 ≤ p.pr A := by
  refine sum_nonneg fun a _ => mul_nonneg (p.pos a) ?_
  split <;> simp

lemma pr_mono {A B : α → Prop} (h : ∀ a, A a → B a) : p.pr A ≤ p.pr B := by
  refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (p.pos a)
  by_cases ha : A a
  · simp [ha, h a ha]
  · simp [ha]; split <;> simp

lemma pr_neg (A : α → Prop) : p.pr (fun a => ¬ A a) = 1 - p.pr A := by
  unfold pr
  rw [← p.total, ← sum_sub_distrib]
  exact sum_congr rfl fun a _ => by by_cases h : A a <;> simp [h,p.total]

lemma pr_or (A B : α → Prop) :
    p.pr (fun a => A a ∨ B a) ≤ p.pr A + p.pr B := by
  unfold pr
  rw [← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (p.pos a)
  by_cases h : A a <;> by_cases k : B a <;> simp [h,k]

lemma pr_exists_le {ι : Type} [Fintype ι] (A : ι → α → Prop) :
    p.pr (fun a => ∃ i, A i a) ≤ ∑ i, p.pr (A i) := by
  unfold pr
  rw [sum_comm]
  refine sum_le_sum fun a _ => ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (p.pos a)
  by_cases h : ∃ i, A i a
  · rw [ite_eq_left h]
    obtain ⟨i,hi⟩ := h
    simpa [hi] using (single_le_sum (f := fun i => if A i a then (1:ℝ) else 0)
      (fun i _ => by split <;> simp) (mem_univ i))
  · simp [h]

lemma pr_exists_bound {n : ℕ} (A : Fin n → α → Prop) {b : ℝ}
    (h : ∀ i, p.pr (A i) ≤ b) :
    p.pr (fun a => ∃ i, A i a) ≤ n*b := by
  apply (p.pr_exists_le A).trans
  simpa using sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => h i)

lemma exists_avoiding {A : α → Prop} (h : p.pr A < 1) : ∃ a, ¬ A a := by
  by_contra! h'
  simp [pr,h',p.total] at h

def tensor (n : ℕ) : Law (Fin n → α) where
  w a := ∏ i, p.w (a i)
  pos a := prod_nonneg fun i _ => p.pos (a i)
  total := by rw [← Fintype.prod_sum (κ := fun _ : Fin n => α) (fun _ a => p.w a)]
              simp [p.total]

lemma pr_all {n : ℕ} (A : Fin n → α → Prop) :
    (p.tensor n).pr (fun f => ∀ i, A i (f i)) = ∏ i, p.pr (A i) := by
  unfold pr
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [prod_mul_distrib, prod_boole]
  simp [tensor]

lemma pr_one {n : ℕ} (A : α → Prop) (i : Fin n) :
    (p.tensor n).pr (fun f => A (f i)) = p.pr A := by
  have h := p.pr_all (n:=n) (fun j a => i = j → A a)
  have he : (fun f : Fin n → α => ∀ j, i = j → A (f j)) = fun f => A (f i) := by
    funext f
    simp
  rw [he, prod_eq_single i] at h
  · simpa using h
  · intro j _ hj
    simp [pr,Ne.symm hj,p.total]
  · simp

lemma pr_none {n : ℕ} (A : Fin n → α → Prop) {b : ℝ}
    (h : ∀ i, b ≤ p.pr (A i)) :
    (p.tensor n).pr (fun f => ¬ ∃ i, A i (f i)) ≤ exp (-(n:ℝ)*b) := by
  have he : (fun f : Fin n → α => ¬ ∃ i, A i (f i)) = fun f => ∀ i, ¬ A i (f i) := by
    funext f; simp
  rw [he, p.pr_all (fun i a => ¬ A i a)]
  calc
    _ ≤ ∏ _i : Fin n, exp (-b) := by
      refine prod_le_prod₀ (fun i _ => p.pr_nonneg _) fun i _ => ?_
      rw [p.pr_neg]
      linarith [h i,add_one_le_exp (-b)]
    _ = _ := by simp [← exp_nat_mul]

/-- The moment parameter may have either sign for the two selector tails. -/
lemma pr_moment {n : ℕ} (A : Fin n → α → Prop) {b y z : ℝ}
    (h : ∀ i, (exp z - 1) * p.pr (A i) ≤ b)
    (event : (Fin n → α) → Prop)
    (hy : ∀ f, event f → y ≤ z * (#{i | A i (f i)} : ℝ)) :
    (p.tensor n).pr event ≤ exp (n * b - y) := by
  let g (i : Fin n) (a : α) := exp (z * if A i a then 1 else 0)
  have hg (i : Fin n) : ∑ a, p.w a * g i a = 1 + (exp z - 1) * p.pr (A i) := by
    unfold pr
    rw [mul_sum, ← p.total, ← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    by_cases ha : A i a <;> simp [g,ha,p.total]; ring
  rw [exp_sub, le_div_iff₀ (exp_pos _)]
  unfold pr
  rw [sum_mul]
  calc
    _ ≤ ∑ f : Fin n → α, ∏ i, p.w (f i) * g i (f i) := by
      refine sum_le_sum fun f _ => ?_
      rw [prod_mul_distrib]
      change _ ≤ (p.tensor n).w f * ∏ i, g i (f i)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ ((p.tensor n).pos f)
      unfold g
      rw [← exp_sum, ← mul_sum, sum_boole]
      split
      · rename_i hf
        rw [one_mul]
        exact exp_le_exp.mpr (hy f hf)
      · rw [zero_mul]; positivity
    _ = ∏ i, ∑ a, p.w a * g i a := (Fintype.prod_sum (fun i a => p.w a * g i a)).symm
    _ ≤ ∏ _i : Fin n, exp b := by
      refine prod_le_prod₀ ?_ ?_
      · exact fun i _ => sum_nonneg fun a _ => mul_nonneg (p.pos a) (exp_pos _).le
      · intro i _
        rw [hg]
        have hl := h i
        linarith [add_one_le_exp b]
    _ = _ := by simp [exp_nat_mul]

lemma pr_tail {n : ℕ} (A : Fin n → α → Prop) {b y z : ℝ}
    (h : ∀ i, p.pr (A i) ≤ b) (hz : 0 ≤ z)
    (event : (Fin n → α) → Prop)
    (hy : ∀ f, event f → y ≤ (#{i | A i (f i)} : ℝ)) :
    (p.tensor n).pr event ≤ exp (n * ((exp z - 1) * b) - z*y) := by
  apply p.pr_moment A (z := z) _ event
  · exact fun f hf => mul_le_mul_of_nonneg_left (hy f hf) hz
  · exact fun i => mul_le_mul_of_nonneg_left (h i) (sub_nonneg.mpr (one_le_exp hz))

end Law
end TruthMines.Results.ProgressionColors.Centres
