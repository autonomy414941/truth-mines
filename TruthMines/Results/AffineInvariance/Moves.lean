module

public import TruthMines.Results.AffineInvariance.Statement
public import Mathlib.Algebra.Field.ZMod

/-! # Counting changes and writing translations in base q -/

@[expose] public section

namespace TruthMines.Results.AffineInvariance

open Finset
open scoped Classical

variable {p K : ℕ} [Fact p.Prime] (A : Finset (ZMod p))

/-- Uniform error in numbers of points. -/
def bounded (K : ℕ) (D : ℝ) : Prop :=
  ∀ a b : ZMod p, allowed K a b → changes A a b ≤ D

noncomputable def mismatch (P Q : Prop) : ℝ := if ¬(P ↔ Q) then 1 else 0

lemma mismatch_triangle (P Q R : Prop) :
    mismatch P R ≤ mismatch P Q + mismatch Q R := by
  by_cases h : P <;> by_cases i : Q <;> by_cases j : R <;> simp [mismatch, h, i, j]

lemma changes_sum (a b : ZMod p) :
    changes A a b = ∑ x : ZMod p, mismatch (x ∈ A) (a * x + b ∈ A) := by
  unfold changes mismatch
  rw [← sum_boole]
  exact sum_congr rfl fun x _ => by congr 1

lemma changes_nonneg (a b : ZMod p) : 0 ≤ changes A a b := by
  unfold changes
  positivity

lemma changes_le (a b : ZMod p) : changes A a b ≤ p := by
  unfold changes
  exact_mod_cast (card_filter_le _ _).trans (by rw [card_univ, ZMod.card])

noncomputable def affine (a b : ZMod p) (ha : a ≠ 0) : Equiv.Perm (ZMod p) :=
  (Equiv.mulLeft₀ a ha).trans (Equiv.addRight b)

@[simp] lemma affine_apply (a b : ZMod p) (ha : a ≠ 0) (x : ZMod p) :
    affine a b ha x = a * x + b := rfl

/-- Composition costs at most the sum of the two errors. -/
lemma changes_comp (a b c d : ZMod p) (ha : a ≠ 0) :
    changes A (c * a) (c * b + d) ≤ changes A a b + changes A c d := by
  simp only [changes_sum]
  rw [← Equiv.sum_comp (affine a b ha) (fun x => mismatch (x ∈ A) (c * x + d ∈ A)),
    ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  simp only [affine_apply, mul_add, mul_assoc, add_assoc]
  apply mismatch_triangle

lemma changes_shift (a b : ZMod p) (ha : a ≠ 0) :
    changes A 1 b ≤ changes A a 0 + changes A a b := by
  simp only [changes_sum]
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ a ha) (fun x => mismatch (x ∈ A) (1 * x + b ∈ A)),
    ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  change mismatch (a * x ∈ A) (1 * (a * x) + b ∈ A) ≤ _
  rw [one_mul, add_zero]
  have h : mismatch (x ∈ A) (a * x ∈ A) = mismatch (a * x ∈ A) (x ∈ A) := by
    by_cases h : x ∈ A <;> by_cases i : a * x ∈ A <;> simp [mismatch, h, i]
  rw [h]
  apply mismatch_triangle

variable {A} {D : ℝ} {q : ℕ}

lemma small_nat (hn : q ≤ K) : small K (q : ZMod p) := ⟨q, hn, .inl rfl⟩

lemma small_zero : small K (0 : ZMod p) := ⟨0, Nat.zero_le _, .inl (by simp)⟩

lemma bounded.powers (h : bounded A K D) (hq : q ≤ K) (hn : (q : ZMod p) ≠ 0)
    (t : ℕ) : changes A ((q : ZMod p) ^ t) 0 ≤ t * D := by
  induction t with
  | zero => simp [changes]
  | succ t ih =>
    have he := changes_comp A (q ^ t) 0 q 0 (pow_ne_zero _ hn)
    have hd := h q 0 ⟨hn, small_nat hq, small_zero⟩
    rw [mul_zero, add_zero, ← pow_succ'] at he
    push_cast
    nlinarith

/-- Each new digit uses an affine map and one inverse dilation. -/
lemma bounded.digits (h : bounded A K D) (hq : q ≤ K) (hn : (q : ZMod p) ≠ 0)
    (t b : ℕ) (hb : b < q ^ t) : changes A 1 b ≤ 2 * t * D := by
  induction t generalizing b with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hb
    simp [hb, changes]
  | succ t ih =>
    have hpos : 0 < q := Nat.pos_of_ne_zero (fun he => hn (by simp [he]))
    have hlt : b / q < q ^ t := (Nat.div_lt_iff_lt_mul hpos).mpr (by rwa [← pow_succ])
    have hd := h q (b % q : ℕ) ⟨hn, small_nat hq, small_nat ((Nat.mod_lt b hpos).le.trans hq)⟩
    have hz := h q 0 ⟨hn, small_nat hq, small_zero⟩
    have he := changes_comp A 1 (b / q : ℕ) q (b % q : ℕ) one_ne_zero
    rw [mul_one, add_comm, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div] at he
    refine (changes_shift A _ _ hn).trans ?_
    rw [Nat.cast_succ]
    linear_combination he + hz + hd + ih _ hlt

end TruthMines.Results.AffineInvariance
