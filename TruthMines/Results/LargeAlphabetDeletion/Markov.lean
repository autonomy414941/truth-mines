module

public import TruthMines.Results.LargeAlphabetDeletion.Swap

/-!
# A symmetric source tuned to deletion

Given a survival probability s and an excess weight u, give each next
letter mass s and the previous letter an additional mass u, then
normalize. Independent thinning changes the base weight to one. The
initial distribution is uniform.
-/

@[expose] public section

namespace TruthMines.Results.LargeAlphabetDeletion

noncomputable section

open TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real

variable {q n : ℕ} {d : ℝ}

/-- The state is the last letter, or none for the start of the word. -/
abbrev State (q : ℕ) := Option (Fin q)

def kernel (r u : ℝ) (z : State q) (b : Fin q) : ℝ :=
  match z with
  | none => 1/q
  | some a => (r + if a = b then u else 0)/(r*q+u)

lemma kernel_pos (hq : 0 < q) {r u : ℝ} (hr : 0 < r) (hu : 0 < u)
    (z : State q) (b : Fin q) : 0 < kernel r u z b := by
  cases z with
  | none => simp only [kernel]; positivity
  | some a => unfold kernel; split <;> positivity

lemma kernel_sum (hq : 0 < q) {r u : ℝ} (hr : 0 < r) (hu : 0 < u)
    (z : State q) : ∑ b : Fin q, kernel r u z b = 1 := by
  cases z with
  | none =>
    simp only [kernel, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  | some a =>
    simp only [kernel, div_eq_mul_inv, ← sum_mul, sum_add_distrib, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_eq, mem_univ, ite_true]
    rw [mul_comm (q : ℝ) r, mul_inv_cancel₀ (by positivity)]

def sourceK (d : ℝ) (z : State q) (b : Fin q) : ℝ := kernel (1-d) (tilt d) z b

def traceK (d : ℝ) (z : State q) (b : Fin q) : ℝ := kernel 1 (tilt d) z b

lemma sourceK_pos (hq : 0 < q) (hd : 0 < d) (hd' : d < 1) (z : State q) (b : Fin q) :
    0 < sourceK d z b := kernel_pos hq (sub_pos.mpr hd') (tilt_pos hd hd') z b

lemma sourceK_sum (hq : 0 < q) (hd : 0 < d) (hd' : d < 1) (z : State q) :
    ∑ b : Fin q, sourceK d z b = 1 := kernel_sum hq (sub_pos.mpr hd') (tilt_pos hd hd') z

lemma traceK_pos (hq : 0 < q) (hd : 0 < d) (hd' : d < 1) (z : State q) (b : Fin q) :
    0 < traceK d z b := kernel_pos hq one_pos (tilt_pos hd hd') z b

/-- Resolvent identity for the next surviving letter. -/
lemma thinning (hq : 0 < q) (hd : 0 < d) (hd' : d < 1) (z : State q) (b : Fin q) :
    d * (∑ a : Fin q, sourceK d z a * traceK d (some a) b) + (1-d)*sourceK d z b =
      traceK d z b := by
  have hs := sub_pos.mpr hd'
  have hu := tilt_pos hd hd'
  have e : ∑ a : Fin q, sourceK d z a * traceK d (some a) b =
      (1 + sourceK d z b * tilt d)/(q+tilt d) := by
    simp only [traceK, kernel, one_mul, div_eq_mul_inv, ← mul_assoc, ← sum_mul, mul_add,
      mul_one, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq', mem_univ, ite_true,
      sourceK_sum hq hd hd']
  rw [e]
  cases z with
  | none =>
    simp only [sourceK, traceK, kernel]
    field_simp
    ring
  | some a =>
    simp only [sourceK, traceK, kernel, one_mul]
    field_simp
    ring

/-- A common upper bound for transition probabilities. -/
def peak (q : ℕ) (d : ℝ) : ℝ := (1+tilt d)/((1-d)*q)

lemma peak_pos (hq : 0 < q) (hd : 0 < d) (hd' : d < 1) : 0 < peak q d := by
  have := tilt_pos hd hd'
  have := sub_pos.mpr hd'
  unfold peak
  positivity

lemma sourceK_le (hq : 0 < q) (hd : 0 < d) (hd' : d < 1) (z : State q) (a : Fin q) :
    sourceK d z a ≤ peak q d := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hs := sub_pos.mpr hd'
  have hu := tilt_pos hd hd'
  cases z with
  | none =>
    simp only [sourceK, kernel, peak]
    rw [div_le_div_iff₀ hq' (by positivity)]
    nlinarith
  | some b =>
    simp only [sourceK, kernel, peak]
    apply div_le_div₀
    · positivity
    · split <;> linarith
    · positivity
    · linarith

def weight (d : ℝ) : State q → Word q → ℝ
  | _, [] => 1
  | z, b::x => sourceK d z b * weight d (some b) x

lemma weight_pos (hq : 0 < q) (hd : 0 < d) (hd' : d < 1) (z : State q) (x : Word q) :
    0 < weight d z x := by
  induction x generalizing z with
  | nil => simp [weight]
  | cons a x ih => exact mul_pos (sourceK_pos hq hd hd' z a) (ih (some a))

/-- Average over a length-n Markov source with previous state z. -/
def sourceAvg (d : ℝ) (z : State q) (n : ℕ) (f : Word q → ℝ) : ℝ :=
  ∑ x ∈ words q n, weight d z x * f x

@[simp] lemma sourceAvg_zero (z : State q) (f : Word q → ℝ) : sourceAvg d z 0 f = f [] := by
  simp [sourceAvg, words, weight]

lemma sourceAvg_succ (z : State q) (n : ℕ) (f : Word q → ℝ) :
    sourceAvg d z (n+1) f =
      ∑ a : Fin q, sourceK d z a * sourceAvg d (some a) n (fun x => f (a::x)) := by
  unfold sourceAvg
  rw [words_sum]
  simp only [weight, mul_sum, mul_assoc]

lemma sourceAvg_const (hq : 0 < q) (hd : 0 < d) (hd' : d < 1)
    (z : State q) (n : ℕ) (c : ℝ) : sourceAvg d z n (fun _ => c) = c := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [sourceAvg_succ]
    simp only [ih, ← sum_mul, sourceK_sum hq hd hd', one_mul]

lemma sourceAvg_mono (hq : 0 < q) (hd : 0 < d) (hd' : d < 1) (z : State q) (n : ℕ)
    {f g : Word q → ℝ} (h : ∀ x, f x ≤ g x) :
    sourceAvg d z n f ≤ sourceAvg d z n g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (weight_pos hq hd hd' z x).le

lemma sourceAvg_add (z : State q) (n : ℕ) (f g : Word q → ℝ) :
    sourceAvg d z n (fun x => f x + g x) = sourceAvg d z n f + sourceAvg d z n g := by
  simp only [sourceAvg, mul_add, sum_add_distrib]

lemma sourceAvg_mul (z : State q) (n : ℕ) (c : ℝ) (f : Word q → ℝ) :
    sourceAvg d z n (fun x => c * f x) = c * sourceAvg d z n f := by
  simp only [sourceAvg, mul_sum, mul_left_comm]

def markovLaw (hq : 0 < q) (hd : 0 < d) (hd' : d < 1) (n : ℕ) : Law q n where
  p := weight d none
  nonneg x _ := (weight_pos hq hd hd' none x).le
  total := by
    simpa only [sourceAvg, mul_one] using
      sourceAvg_const hq hd hd' (none : State q) n 1

end

end TruthMines.Results.LargeAlphabetDeletion
