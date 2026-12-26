module

public import TruthMines.Results.SixTermProgressions.Alphabet
public import TruthMines.Results.SixTermProgressions.Stability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lifting the quadratic rows

At odd prefix lengths the lift is unconditional. A common coarse
squared-norm bin then fixes the choice of strip across the row. At even
prefix lengths subtract one turn precisely on the upper part of the
last strip. The integer coordinates telescope with multiplier four.
-/

@[expose] public section

open Finset
namespace TruthMines.Results.SixTermProgressions
open SevenTermProgressions

def bits (q : ℤ) (d : ℕ) : Bits := fun k x =>
  if 0 < k ∧ k%2 = 0 then
    shift (q^(2*d)) (first q d ((k-2)/2) x) (second q d ((k-2)/2) x)
  else 0

def bin (q : ℤ) (d : ℕ) (x : ℤ) :=
  precision d ^ 2 * (∑ j ∈ range d, (first q d j x)^2) / (q^(2*d))^2

def colors (d : ℕ) : ℤ := precision d ^ 2 * (d*144) + 1

variable {q a c B : ℤ} {D k d j : ℕ} {f : Seq}

theorem bit_values (q : ℤ) (d k : ℕ) (x : ℤ) : bits q d k x = 0 ∨ bits q d k x = 1 := by
  unfold bits shift
  split_ifs <;> simp

variable {n : ℕ}

theorem residue (h : QuadAt n f) (q : ℤ) (c a : ℤ) (hk : k ≤ D) :
    ∀ i < n+2, c*q^D ∣ d3 (fun i => c * pref q D k (f i) - a) i := by
  intro i hi
  refine ⟨-d3 (fun l => f l / q^k) i,?_⟩
  have H := h i hi
  simp only [d3, pref_eq q hk] at H ⊢
  linear_combination c*q^(D-k)*H

private theorem pull {g : Seq} (ha : a ≠ 0) (e : ∀ i, g i = a*f i + c) (h : QuadAt n g) :
    QuadAt n f := by
  intro i hi
  apply mul_left_cancel₀ ha
  have H := h i hi
  simp only [d3,e] at H ⊢
  linear_combination H

private theorem odd (hq : 0 < q)
    (h : QuadAt n fun i => first q d j (f i)) :
    QuadAt n fun i => rep q 4 (bits q d) (2*j+1) (f i) := by
  have e (x : ℤ) : bits q d (2*j+1) x = 0 := by
    unfold bits
    split <;> first | rfl | omega
  apply pull (a := 9*q^(2*d-(2*j+1))) (c := 0) (by positivity) _ h
  intro i
  simp only [first,pref,rep,e]
  ring

private theorem even (hq : 0 < q) (hj : j < d)
    (h : QuadAt n fun i => 4*second q d j (f i) -
      64*q^(2*d)*shift (q^(2*d)) (first q d j (f i)) (second q d j (f i))) :
    QuadAt n fun i => rep q 4 (bits q d) (2*j+2) (f i) := by
  have e (x : ℤ) : bits q d (2*j+2) x =
      shift (q^(2*d)) (first q d j x) (second q d j x) := by
    unfold bits
    rw [ite_eq_left (by omega),show (2*j+2-2)/2 = j by omega]
  apply pull (a := 64*q^(2*d-(2*j+2))) (c := -(16*q^(2*d))) (by positivity) _ h
  intro i
  simp only [rep,e,second]
  unfold pref
  linear_combination 64 * shift (q^(2*d)) (first q d j (f i))
    (64 * (q^(2*d-(2*j+2))*(f i % q^(2*j+2))) - 4*q^(2*d)) *
    (scale q (show 2*j+2 ≤ 2*d by omega))

/-- Reassemble lifted pairs, including the endpoint representatives. -/
theorem lift_pairs (hq : 0 < q) (hf : QuadAt n f) (hv : ∀ i < n+5, f i ∈ Ico 0 (q^(2*d)))
    (lift : ∀ j < d, QuadAt n (fun i => first q d j (f i)))
    (next : ∀ j < d, QuadAt n (fun i => 4*second q d j (f i) -
      64*q^(2*d)*shift (q^(2*d)) (first q d j (f i)) (second q d j (f i)))) :
    ∀ k ≤ 2*d+1, QuadAt n fun i => rep q 4 (bits q d) k (f i) := by
  have hp : 0 < q^(2*d) := by positivity
  intro k hk
  by_cases h : k = 2*d+1
  · subst k
    have e (i : ℕ) (hi : i < n+5) : rep q 4 (bits q d) (2*d+1) (f i) = 4*f i := by
      have hb₀ : bits q d (2*d+1) (f i) = 0 := by unfold bits; split <;> first | rfl | omega
      have h₀ := mem_Ico.mp (hv i hi)
      have hi' : f i < q^(2*d+1) := by
        rw [pow_succ]
        exact h₀.2.trans_le (le_mul_of_one_le_right hp.le (by omega))
      simp [rep, hb₀, Int.emod_eq_of_lt h₀.1 hi']
    intro i hi
    have a := hf i hi
    simp only [d3,e i (by omega),e (i+1) (by omega),e (i+2) (by omega),e (i+3) (by omega)] at *
    linear_combination 4*a
  by_cases h₀ : k = 0
  · subst k
    simp [QuadAt,d3,rep,bits]
  by_cases h₁ : k%2 = 1
  · let j := k/2
    rw [show k = 2*j+1 by unfold j; omega]
    exact odd hq (lift j (by unfold j; omega))
  let j := (k-2)/2
  have hj : j < d := by unfold j; omega
  rw [show k = 2*j+2 by unfold j; omega]
  exact even hq hj (next j hj)

theorem quadratic_lift (hq : 0 < q) (hf : Quad f) (hv : ∀ i < 6, f i ∈ Ico 0 (q^(2*d)))
    (hc : ∀ i < 6, ∀ j < d, Cell (q^(2*d)) (first q d j (f i)) (second q d j (f i)) ∧
        Margin (q^(2*d)) (first q d j (f i)))
    (v : ℤ) (hbin : ∀ i < 6, bin q d (f i) = v) :
    ∀ k ≤ 2*d+1, Quad fun i => rep q 4 (bits q d) k (f i) := by
  have hp : 0 < q^(2*d) := by positivity
  let g : ℕ → Seq := fun j i => first q d j (f i)
  have circ (j : ℕ) (hj : j < d) : Circle (64*q^(2*d)) (fun i => second q d j (f i)) :=
    residue (n := 1) hf q 64 _ (by omega)
  have lift (j : ℕ) (hj : j < d) : Quad (g j) := by
    have H := residue (n := 1) hf q 36 0 (show 2*j+1 ≤ 2*d by omega)
    simp only [sub_zero] at H
    exact first_lifts hp (fun i hi => (hc i hi j hj).1) H (circ j hj)
  have hb (i : ℕ) (hi : i < 6) (j : ℕ) (hj : j < d) :
      0 ≤ g j i ∧ g j i < 12*q^(2*d) := (hc i hi j hj).1.bounds.1
  have strips (j : ℕ) (hj : j < d) (i : ℕ) (hi : i < 6) (a : ℤ) :
      g j i < a*q^(2*d) ↔ g j 0 < a*q^(2*d) := by
    have H := stable (n := 1) hp lift hj hb v hbin i hi
    have E : Margin (q^(2*d)) (g j 0) := (hc 0 (by decide) j hj).2
    have := E a
    omega
  exact lift_pairs (n := 1) hq hf hv lift fun j hj =>
    second_lifts (fun i hi => (hc i hi j hj).1) (circ j hj) (strips j hj)

theorem quadratic_pool (h : 0 < B) (d : ℕ) :
    ∃ S : Finset ℤ, S ⊆ Ico 0 ((base B)^(2*d)) ∧ Safe S ∧
      (count*B^2)^d ≤ colors d * (((2*d : ℕ) : ℤ)+1) * (6*base B)^2 * #S := by
  let q := base B
  have hq : 0 < q := base_pos h
  let A := words (q^2) (pairAlphabet B) d
  have hA : A ⊆ Ico 0 (q^(2*d)) := by
    rw [pow_mul]
    exact words_bound (by positivity) (alphabet_bound h)
  have hc : 0 < colors d := by unfold colors; positivity
  have ok (x : ℤ) (hx : x ∈ A) : bin q d x ∈ Ico 0 (colors d) := by
    have H := mass_bound (d := d) (p := q^(2*d)) (g := fun j _ => first q d j x)
      (fun j hj => (valid h hx hj).1.bounds.1)
    have hp : 0 < (q^(2*d))^2 := by positivity
    rw [mem_Ico,bin]
    constructor
    · exact Int.ediv_nonneg (mul_nonneg (by positivity) H.1) hp.le
    · apply (Int.ediv_lt_iff_lt_mul hp).mpr
      unfold colors
      unfold mass at H
      linarith only [hp,mul_le_mul_of_nonneg_left H.2 (sq_nonneg (precision d))]
  obtain ⟨v,_,hv⟩ := large_fiber (bin q d) ⟨0,mem_Ico.mpr ⟨le_rfl,hc⟩⟩ ok
  let C := {x ∈ A | bin q d x = v}
  have sub : C ⊆ A := filter_subset _ _
  have hl : Lifted Quad q 4 (bits q d) (2*d) C := by
    intro f hf hp
    exact quadratic_lift hq hp (fun i hi => hA (sub (hf i hi)))
      (fun i hi _ hj => valid h (sub (hf i hi)) hj) v
      (fun i hi => (mem_filter.mp (hf i hi)).2)
  obtain ⟨S,hS,hs,hh⟩ := safe (n := 1) hq (bit_values q d) (fun _ => by simp [bits])
    (fun x => by unfold bits; split <;> first | rfl | omega) (sub.trans hA) hl
  refine ⟨S,hS.trans (sub.trans hA),hs,?_⟩
  have H : (#A : ℤ) ≤ (#(Ico 0 (colors d)) : ℤ) * #C := by exact_mod_cast hv
  unfold A at H
  rw [Int.card_Ico_of_le _ _ hc.le, sub_zero, words_card (by positivity) (alphabet_bound h),
    Nat.cast_pow, alphabet_card h] at H
  apply (H.trans (mul_le_mul_of_nonneg_left hh hc.le)).trans_eq
  dsimp only [q]
  ring

end TruthMines.Results.SixTermProgressions
