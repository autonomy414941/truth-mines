module

public import TruthMines.Results.SixTermProgressions.Strips
public import TruthMines.Results.SevenTermProgressions.Averaging
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prefix representatives

A choice of origin at each prefix is recorded by a bit. Use the
differences of consecutive representatives as integer coordinates.
An extra top coordinate recovers the full integer, even at even bases.
-/

@[expose] public section

open Finset
namespace TruthMines.Results.SixTermProgressions
open SevenTermProgressions

/-- Use n additional positions beyond the first five. -/
def LinAt (n : ℕ) (f : Seq) : Prop := ∀ i < n+3, d2 f i = 0
def QuadAt (n : ℕ) (f : Seq) : Prop := ∀ i < n+2, d3 f i = 0
def InsideAt (n : ℕ) (S : Finset ℤ) (f : Seq) : Prop := ∀ i < n+5, f i ∈ S
def FreeAt (n : ℕ) (S : Finset ℤ) := ∀ f, InsideAt n S f → LinAt n f → f 0 = f 1
def SafeAt (n : ℕ) (S : Finset ℤ) := ∀ f, InsideAt n S f → QuadAt n f → d2 f 0 = 0

-- The original six-position predicates.
abbrev Lin := LinAt 1
abbrev Inside := InsideAt 1
abbrev Free := FreeAt 1
abbrev Safe := SafeAt 1

def pref (q : ℤ) (D k : ℕ) (x : ℤ) := q^(D-k) * (x % q^k)

variable {q x m : ℤ} {D k : ℕ} {f : Seq}

theorem scale (q : ℤ) (h : k ≤ D) : q^(D-k) * q^k = q^D := by
  rw [← pow_add, Nat.sub_add_cancel h]

theorem pref_bound (hq : 0 < q) (h : k ≤ D) (x : ℤ) :
    0 ≤ pref q D k x ∧ pref q D k x < q^D := by
  have P : 0 < q^k := by positivity
  exact ⟨mul_nonneg (by positivity) (Int.emod_nonneg _ P.ne'),
    (mul_lt_mul_of_pos_left (Int.emod_lt_of_pos x P) (by positivity : 0 < q^(D-k))).trans_eq
      (scale q h)⟩

theorem pref_split (hq : 0 < q) (h : k < D) (x : ℤ) :
    q * pref q D (k+1) x = pref q D k x + q^D * digit q k x := by
  have he : q * q^(D-(k+1)) = q^(D-k) := by rw [←pow_succ']; congr 1; omega
  unfold pref
  rw [← mul_assoc, he, split_prefix hq, mul_add, ← mul_assoc, scale q h.le]

theorem pref_eq (q : ℤ) (h : k ≤ D) (x : ℤ) :
    pref q D k x = q^(D-k) * x - q^D * (x / q^k) := by
  have e := scale q h
  unfold pref
  rw [← e]
  linear_combination q^(D-k) * Int.emod_add_mul_ediv x (q^k)

abbrev Bits := ℕ → ℤ → ℤ
def rep (q m : ℤ) (b : Bits) (k : ℕ) (x : ℤ) := m*(x % q^k) - q^k*b k x

def coord (q m : ℤ) (b : Bits) (k : ℕ) (x : ℤ) :=
  m*digit q k x + b k x - q*b (k+1) x

def norm (q m : ℤ) (b : Bits) (D : ℕ) (x : ℤ) :=
  ∑ j ∈ range (D+1), (coord q m b j x)^2

variable {b : Bits}

theorem link (hq : 0 < q) (m : ℤ) (b : Bits) (k : ℕ) (x : ℤ) :
    q^k * coord q m b k x = rep q m b (k+1) x - rep q m b k x := by
  unfold coord rep
  rw [split_prefix hq, pow_succ]
  ring

theorem recover (hq : 0 < q) (m : ℤ) (h₀ : b 0 x = 0) (ht : b (D+1) x = 0)
    (hx : x ∈ Ico 0 (q^D)) :
    ∑ j ∈ range (D+1), q^j * coord q m b j x = m*x := by
  simp_rw [link hq]
  rw [sum_range_sub (fun j => rep q m b j x)]
  have h := mem_Ico.mp hx
  have he : x < q^(D+1) := by
    rw [pow_succ]
    exact h.2.trans_le (le_mul_of_one_le_right (by positivity) (by omega))
  simp [rep, h₀, ht, Int.emod_eq_of_lt h.1 he]

theorem norm_bound (hq : 0 < q) (hm : 0 < m) (hm' : m ≤ 4)
    (hb : ∀ i, b i x = 0 ∨ b i x = 1) (D : ℕ) :
    norm q m b D x ∈ Ico 0 (((D : ℤ)+1)*(6*q)^2) := by
  rw [mem_Ico, norm]
  refine ⟨sum_nonneg fun _ _ => sq_nonneg _, ?_⟩
  have H (j : ℕ) : (coord q m b j x)^2 < (6*q)^2 := by
    have a := digit_bound hq j x
    have c := mul_le_mul_of_nonneg_right hm' a.1
    have d := mul_nonneg hm.le a.1
    have v := hb j
    have l : -(6*q) < coord q m b j x ∧ coord q m b j x < 6*q := by
      unfold coord
      rcases hb (j+1) with e|e <;> rw [e] <;> simp only [mul_zero, mul_one] <;> omega
    nlinarith [mul_pos (sub_pos.mpr l.2) (show 0 < 6*q + coord q m b j x by linarith)]
  have he := sum_lt_sum_of_nonempty (s := range (D+1)) ⟨0, by simp⟩ (fun j _ => H j)
  simpa using he

variable {n : ℕ}

theorem quad_coord (hq : 0 < q)
    (h : ∀ l ≤ D+1, QuadAt n fun i => rep q m b l (f i)) (hk : k < D+1) :
    QuadAt n (fun i => coord q m b k (f i)) := by
  intro i hi
  have a := h k (by omega) i hi
  have e := h (k+1) (by omega) i hi
  apply mul_left_cancel₀ (show q^k ≠ 0 by positivity)
  unfold d3 at *
  simp only [mul_add, mul_sub, mul_neg, mul_left_comm (q^k) (3 : ℤ), link hq, mul_zero]
  linear_combination e - a

theorem lin_coord (hq : 0 < q)
    (h : ∀ l ≤ D+1, LinAt n fun i => rep q m b l (f i)) (hk : k < D+1) :
    LinAt n (fun i => coord q m b k (f i)) := by
  intro i hi
  have a := h k (by omega) i hi
  have e := h (k+1) (by omega) i hi
  apply mul_left_cancel₀ (show q^k ≠ 0 by positivity)
  unfold d2 at *
  simp only [mul_add, mul_sub, mul_left_comm (q^k) (2 : ℤ), link hq, mul_zero]
  linear_combination e - a

end TruthMines.Results.SixTermProgressions
