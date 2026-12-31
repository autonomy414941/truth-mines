module

public import TruthMines.Results.AverageTrace.Events

/-!
# Exponential bounds for independent bounded scores
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests

variable {α β : Type} {P : Experiment α} {Q : Experiment β} {X : α → ℝ} {μ : ℝ} {n : ℕ}

lemma exp_small {x : ℝ} (h : |x| ≤ 1/2) : exp x ≤ 1 + x + 2*x^2 := by
  have hp : 0 < 1-x := by linarith [(abs_le.mp h).2]
  apply le_of_mul_le_mul_right _ hp
  have hm := mul_le_mul_of_nonneg_left (add_one_le_exp (-x)) (exp_pos x).le
  rw [← exp_add,add_neg_cancel,exp_zero] at hm
  nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2*x by linarith [(abs_le.mp h).2])]

/-- A bound on the moment generating function of a score, with variance
proxy proportional to the number of independent contributions. -/
def mgf (P : Experiment α) (X : α → ℝ) (μ : ℝ) (n : ℕ) :=
  ∀ t : ℝ, |t| ≤ 1/2 → P.E (fun x => exp (t * X x)) ≤ exp (t * μ + 2*t^2*n)

lemma mgf_one (P : Experiment α) (h : bounded X) : mgf P X (P.E X) 1 := by
  intro t ht
  calc
    _ ≤ P.E (fun a => 1 + t * X a + 2*t^2) := by
      apply P.mono
      intro a
      have hh := h a
      refine (exp_small (x := t * X a) ?_).trans ?_
      · rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) hh).trans ht
      rw [mul_pow]
      nlinarith [mul_le_of_le_one_right (sq_nonneg t)
        (show X a ^ 2 ≤ 1 by nlinarith [sq_abs (X a),abs_nonneg (X a)])]
    _ ≤ _ := by
      rw [P.add,P.add,P.const,P.const,P.mul,Nat.cast_one,mul_one]
      exact (by linarith [add_one_le_exp (t * P.E X + 2*t^2)])

/-- Independence with an explicit splitting formula on the sample space. -/
lemma mgf_split {γ : Type} {S : Experiment γ} {f : α → ℝ} {g : β → ℝ} {F : γ → ℝ}
    {a b : ℝ} {k l : ℕ}
    (h : ∀ H : ℝ → ℝ, S.E (fun z => H (F z)) =
       P.E (fun x => Q.E fun y => H (f x + g y)))
    (hf : mgf P f a k) (hg : mgf Q g b l) : mgf S F (a+b) (k+l) := by
  intro t ht
  rw [h (fun u => exp (t*u))]
  simp only [mul_add,exp_add,Q.mul,emul_right]
  refine (mul_le_mul (hf _ ht) (hg _ ht) (Q.nonneg fun _ => (exp_pos _).le)
    (exp_pos _).le).trans ?_
  simp only [← exp_add, Nat.cast_add]
  exact le_of_eq (congrArg exp (by ring))

lemma mgf_zero (P : Experiment α) (h : ∀ x, 0 < P.mass x → X x = 0) : mgf P X 0 0 := by
  intro t _
  norm_num
  have he : P.E (fun x => exp (t * X x)) = P.E (fun _ => 1) := by
    exact econgr fun x hx => by simp [h _ hx]
  exact le_of_eq (he.trans (P.const _))

lemma mgf.neg (h : mgf P X μ n) : mgf P (fun x => -X x) (-μ) n := by
  intro t ht
  simpa only [neg_mul,mul_neg,neg_sq] using h (-t) (by rwa [abs_neg])

lemma mgf.upper (h : mgf P X μ n) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 2)
    {N : ℕ} (hn : n ≤ N) :
    prob P (fun x => μ + a*N ≤ X x) ≤ exp (-(a^2)*N/8) := by
  let t := a / 4
  have ht : 0 ≤ t := by unfold t; positivity
  have hm := h t (by rw [abs_of_nonneg ht]; unfold t; linarith)
  refine (markov (f := fun x => exp (t * X x)) (fun _ _ => (exp_pos _).le)
    (exp_pos (t * (μ+a*N))) (fun x _ hx => exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hx ht))).trans ?_
  rw [div_le_iff₀ (exp_pos _),← exp_add]
  apply hm.trans
  rw [exp_le_exp]
  have hN : (n:ℝ) ≤ N := by exact_mod_cast hn
  unfold t
  nlinarith [mul_le_mul_of_nonneg_left hN (sq_nonneg a)]

lemma mgf.tail (h : mgf P X μ n) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 2)
    {N : ℕ} (hn : n ≤ N) :
    prob P (fun x => a*N ≤ |X x - μ|) ≤ 2*exp (-(a^2)*N/8) := by
  have hu := h.upper ha ha' hn
  have hl := h.neg.upper ha ha' hn
  rw [two_mul]
  refine (prob_mono ?_).trans ((prob_or _ _ _).trans (add_le_add hu hl))
  intro x _ hx
  rcases le_abs.mp hx with hx | hx
  · exact Or.inl (by linarith)
  exact Or.inr (by linarith)

end

end TruthMines.Results.AverageTrace
