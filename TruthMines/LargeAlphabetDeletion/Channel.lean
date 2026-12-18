module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

/-!
# The independent deletion channel on a finite alphabet

All logarithms are natural. We use the finite-block mutual information
characterization of capacity. The output alphabet includes the empty trace.
-/

@[expose] public section

namespace TruthMines.LargeAlphabetDeletion

noncomputable section

open Finset Real

abbrev Word (q : ℕ) := List (Fin q)

variable {q n : ℕ} {d : ℝ}

def extend (w : Finset (Word q)) : Finset (Word q) :=
  (univ ×ˢ w).image (fun p : Fin q × Word q => p.1 :: p.2)

/-- Words of length exactly n. -/
def words (q : ℕ) : ℕ → Finset (Word q)
  | 0 => {[]}
  | n+1 => extend (words q n)

/-- All possible trace lengths from 0 to n. -/
def traces (q : ℕ) : ℕ → Finset (Word q)
  | 0 => {[]}
  | n+1 => insert [] (extend (traces q n))

lemma extend_sum (w : Finset (Word q)) (f : Word q → ℝ) :
    ∑ y ∈ extend w, f y = ∑ a : Fin q, ∑ y ∈ w, f (a :: y) := by
  unfold extend
  rw [sum_image, sum_product]
  · intro p _ r _
    cases p
    cases r
    simp

lemma words_sum (n : ℕ) (f : Word q → ℝ) :
    ∑ y ∈ words q (n+1), f y = ∑ a : Fin q, ∑ y ∈ words q n, f (a :: y) :=
  extend_sum _ _

lemma traces_sum (n : ℕ) (f : Word q → ℝ) :
    ∑ y ∈ traces q (n+1), f y = f [] + ∑ a : Fin q, ∑ y ∈ traces q n, f (a :: y) := by
  rw [traces, sum_insert, extend_sum]
  simp [extend]

@[simp] lemma mem_extend {w : Finset (Word q)} (a : Fin q) (y : Word q) :
    a :: y ∈ extend w ↔ y ∈ w := by simp [extend]

@[simp] theorem mem_words (x : Word q) (n : ℕ) : x ∈ words q n ↔ x.length = n := by
  induction n generalizing x with
  | zero => simp [words]
  | succ n ih => cases x <;> simp [words, ih, extend]

@[simp] theorem mem_traces (y : Word q) (n : ℕ) : y ∈ traces q n ↔ y.length ≤ n := by
  induction n generalizing y with
  | zero => simp [traces]
  | succ n ih => cases y <;> simp [traces, ih, extend]

@[simp] lemma card_words (q n : ℕ) : (words q n).card = q ^ n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    have h := words_sum (q := q) n (fun _ => 1)
    apply Nat.cast_injective (R := ℝ)
    simpa [ih, pow_succ, mul_comm] using h

/-- Prepending a letter at the input either drops it (probability d),
or retains it and requires the same letter at the head of the trace. -/
def channel (d : ℝ) : Word q → Word q → ℝ
  | [], [] => 1
  | [], _ :: _ => 0
  | _ :: x, [] => d * channel d x []
  | a :: x, b :: y => d * channel d x (b :: y) +
      if b = a then (1 - d) * channel d x y else 0

lemma channel_nonneg (hd : 0 < d) (hd' : d < 1) (x y : Word q) :
    0 ≤ channel d x y := by
  have hp := sub_pos.mpr hd'
  induction x generalizing y with
  | nil => cases y <;> simp [channel]
  | cons a x ih =>
    cases y with
    | nil => rw [channel]; exact mul_nonneg hd.le (ih [])
    | cons b y =>
      rw [channel]
      exact add_nonneg (mul_nonneg hd.le (ih _))
        (ite_nonneg (mul_nonneg hp.le (ih _)) le_rfl)

lemma channel_zero {x y : Word q} (h : x.length < y.length) :
    channel d x y = 0 := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [channel]
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at h
      rw [channel, ih (y := y) h, ih (y := b :: y) (by simp; omega)]
      simp

/-- Expected value of a trace statistic for a fixed input. -/
def avg (d : ℝ) (x : Word q) (f : Word q → ℝ) : ℝ :=
  ∑ y ∈ traces q x.length, channel d x y * f y

lemma avg_extend {x : Word q} (h : x.length ≤ n) (f : Word q → ℝ) :
    avg d x f = ∑ y ∈ traces q n, channel d x y * f y := by
  apply sum_subset
  · intro y hy
    exact (mem_traces y _).mpr ((mem_traces y _).mp hy |>.trans h)
  · intro y _ hy
    rw [channel_zero (by simp at hy; exact hy), zero_mul]

@[simp] lemma avg_nil (f : Word q → ℝ) : avg d [] f = f [] := by
  simp [avg, traces, channel]

lemma avg_cons (a : Fin q) (x : Word q) (f : Word q → ℝ) :
    avg d (a :: x) f = d * avg d x f + (1-d) * avg d x (fun y => f (a :: y)) := by
  rw [avg_extend (x := x) (Nat.le_succ x.length) f]
  unfold avg
  rw [List.length_cons, traces_sum, traces_sum]
  simp only [channel, add_mul, sum_add_distrib, ite_mul, zero_mul,
    sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true, mul_add, mul_sum, mul_assoc, add_assoc]

lemma avg_add (x : Word q) (f g : Word q → ℝ) :
    avg d x (fun y => f y + g y) = avg d x f + avg d x g := by
  simp [avg, mul_add, sum_add_distrib]

lemma avg_mul (x : Word q) (c : ℝ) (f : Word q → ℝ) :
    avg d x (fun y => c * f y) = c * avg d x f := by
  simp only [avg, mul_sum, mul_left_comm]

@[simp] lemma avg_const (x : Word q) (r : ℝ) : avg d x (fun _ => r) = r := by
  induction x with
  | nil => simp
  | cons a x ih => rw [avg_cons, ih]; ring

@[simp] lemma channel_sum (x : Word q) :
    ∑ y ∈ traces q x.length, channel d x y = 1 := by
  simpa only [avg, mul_one] using (avg_const (d := d) x 1)

lemma avg_length (x : Word q) : avg d x (fun y => y.length) = (1-d)*x.length := by
  induction x with
  | nil => simp
  | cons a x ih =>
    rw [avg_cons, ih]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, avg_add, avg_const, ih]
    ring

/-- An arbitrary law on the length-n input words. Values elsewhere are immaterial. -/
structure Law (q n : ℕ) where
  p : Word q → ℝ
  nonneg : ∀ x ∈ words q n, 0 ≤ p x
  total : ∑ x ∈ words q n, p x = 1

def marginal (d : ℝ) (P : Law q n) (y : Word q) : ℝ :=
  ∑ x ∈ words q n, P.p x * channel d x y

/-- Mutual information in nats, as the expected log likelihood ratio. -/
def information (d : ℝ) (P : Law q n) : ℝ :=
  ∑ x ∈ words q n, P.p x * (avg d x (fun y => log (channel d x y)) -
    avg d x (fun y => log (marginal d P y)))

/-- Shannon's block information capacity per input symbol. -/
def block (q : ℕ) (d : ℝ) (n : ℕ) : ℝ :=
  sSup (Set.range fun P : Law q n => information d P / n)

/-- The Dobrushin capacity formula, using subadditivity of block information. -/
def capacity (q : ℕ) (d : ℝ) : ℝ :=
  sInf (Set.range fun n : ℕ => block q d (n+1))

/-- Uniform-input benchmark obtained by charging the full mask entropy. -/
def benchmark (q : ℕ) (d : ℝ) : ℝ :=
  (1-d)*log q + d*log d + (1-d)*log (1-d)

end

end TruthMines.LargeAlphabetDeletion
