module

public import TruthMines.Results.SixTermProgressions.Coordinates
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Squared norms

On genuine polynomial rows the top difference after squaring is a positive
multiple of the square of the old top difference. Including the overflow
digit ensures that if all old top differences vanish, so does the one on
the original integers.
-/

@[expose] public section

open Finset

namespace TruthMines.Results.SixTermProgressions
open SevenTermProgressions

variable {n : ℕ}

private theorem lin_sq {g : Seq} (hp : LinAt n g) : QuadAt n (fun i => (g i)^2) := by
  intro i hi
  have a := hp i (by omega)
  have b := hp (i+1) (by omega)
  norm_num [d2, Nat.add_assoc] at a b
  simp only [d3]
  rw [show g (i+3) = 3*g (i+1) - 2*g i by omega,
      show g (i+2) = 2*g (i+1) - g i by omega]
  ring

private theorem lin_top {g : Seq} (hp : LinAt n g) :
    d2 (fun i => (g i)^2) 0 = 2*(g 0 - g 1)^2 := by
  have a := hp 0 (by omega)
  simp only [d2] at a ⊢
  rw [show g (0+2) = 2*g (0+1) - g 0 by omega]
  ring

theorem quad_top {g : Seq} (hp : QuadAt n g) :
    d4 (fun i => (g i)^2) 0 = 6*(d2 g 0)^2 := by
  have a := hp 0 (by omega)
  have b := hp 1 (by omega)
  norm_num [d3] at a b
  norm_num [d4, d2]
  rw [show g 4 = 3*g 0 - 8*g 1 + 6*g 2 by omega,
      show g 3 = g 0 - 3*g 1 + 3*g 2 by omega]
  ring

variable {q m : ℤ} {d : ℕ} {A B : Finset ℤ} {b : Bits} {f : Seq}

private theorem lin_sum {g : ℕ → Seq} (h : ∀ j < d+1, LinAt n (g j)) (t : ℤ) :
    QuadAt n (fun i => (∑ j ∈ range (d+1), (g j i)^2) - t) ∧
    d2 (fun i => (∑ j ∈ range (d+1), (g j i)^2) - t) 0 =
      ∑ j ∈ range (d+1), 2*(g j 0 - g j 1)^2 := by
  constructor
  · intro i hi
    have H := sum_eq_zero (s := range (d+1))
      (f := fun j => d3 (fun k => (g j k)^2) i)
      (fun j hj => lin_sq (h j (mem_range.mp hj)) i hi)
    simp only [d3, sum_add_distrib, sum_sub_distrib, sum_neg_distrib, ← mul_sum] at H ⊢
    linear_combination H
  · have H := sum_congr (s₁ := range (d+1)) rfl (fun j hj => lin_top (h j (mem_range.mp hj)))
    simp only [d2, sum_add_distrib, sum_sub_distrib, ← mul_sum] at H ⊢
    linear_combination H

theorem fourth_sum {g : ℕ → Seq} (h : ∀ j < d, QuadAt n (g j)) :
    d4 (fun i => ∑ j ∈ range d, (g j i)^2) 0 =
      ∑ j ∈ range d, 6*(d2 (g j) 0)^2 := by
  have H := sum_congr (s₁ := range d) rfl (fun j hj => quad_top (h j (mem_range.mp hj)))
  simpa only [d4, sum_add_distrib, sum_sub_distrib, ← mul_sum] using H

def LiftedAt (n : ℕ) (P : Seq → Prop) (q m : ℤ) (b : Bits) (d : ℕ) (A : Finset ℤ) : Prop :=
  ∀ f, InsideAt n A f → P f → ∀ k ≤ d+1, P (fun i => rep q m b k (f i))

abbrev Lifted := LiftedAt 1

theorem safe (hq : 0 < q) (hb : ∀ j x, b j x = 0 ∨ b j x = 1)
    (h₀ : ∀ x, b 0 x = 0) (ht : ∀ x, b (d+1) x = 0)
    (hA : A ⊆ Ico 0 (q^d)) (hl : LiftedAt n (QuadAt n) q 4 b d A) :
    ∃ B ⊆ A, SafeAt n B ∧ (#A : ℤ) ≤ (((d : ℤ)+1)*(6*q)^2) * #B := by
  let C := norm q 4 b d
  let V := ((d : ℤ)+1)*(6*q)^2
  obtain ⟨v,_,hv⟩ := large_fiber (A := A) (B := Ico 0 V) C
    ⟨0, mem_Ico.mpr ⟨le_rfl,by unfold V; positivity⟩⟩
    (fun x _ => norm_bound hq (by omega) le_rfl (fun j => hb j x) d)
  let S := {x ∈ A | C x = v}
  refine ⟨S,filter_subset _ _,?_,?_⟩
  · intro f hf hp
    have H (i : ℕ) (hi : i < n+5) : f i ∈ A ∧ C (f i) = v := mem_filter.mp (hf i hi)
    have hh := hl f (fun i hi => (H i hi).1) hp
    let g : ℕ → Seq := fun j i => coord q 4 b j (f i)
    have eq := fourth_sum (d := d+1) (g := g) (fun _ hj => quad_coord hq hh hj)
    change d4 (fun i => C (f i)) 0 = _ at eq
    norm_num [d4, (H 0 (by omega)).2, (H 1 (by omega)).2, (H 2 (by omega)).2,
      (H 3 (by omega)).2, (H 4 (by omega)).2] at eq
    have he : ∑ j ∈ range (d+1), 6*(d2 (g j) 0)^2 = 0 := by linarith
    have hz := (sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).mp he
    have hw : ∑ j ∈ range (d+1), q^j * d2 (g j) 0 = 0 := by
      apply sum_eq_zero
      intro j hj
      have e : d2 (g j) 0 = 0 := by nlinarith [hz j hj]
      rw [e, mul_zero]
    have hr (i : ℕ) (hi : i < n+5) :=
      recover hq 4 (h₀ (f i)) (ht _) (hA (H i hi).1)
    simp only [d2, g, mul_add, mul_sub, mul_left_comm (q^_) (2 : ℤ),
      sum_add_distrib, sum_sub_distrib, ← mul_sum, hr 0 (by omega), hr (0+1) (by omega),
      hr (0+2) (by omega)] at hw
    unfold d2
    linarith
  · have H : (#A : ℤ) ≤ (#(Ico 0 V) : ℤ) * #S := by exact_mod_cast hv
    rwa [Int.card_Ico_of_le _ _ (by unfold V; positivity), sub_zero] at H

theorem descend (hq : 0 < q) (h₀ : ∀ x, b 0 x = 0) (ht : ∀ x, b (d+1) x = 0)
    (hA : A ⊆ Ico 0 (q^d)) (hl : LiftedAt n (LinAt n) q 2 b d A)
    (hs : SafeAt n B) (t : ℤ) (he : ∀ x ∈ A, norm q 2 b d x - t ∈ B) :
    FreeAt n A := by
  intro f hf hp
  let g : ℕ → Seq := fun j i => coord q 2 b j (f i)
  have hg : ∀ j < d+1, LinAt n (g j) := fun _ h => lin_coord hq (hl f hf hp) h
  obtain ⟨h,hh⟩ := lin_sum hg t
  have hv := hs _ (fun i hi => he (f i) (hf i hi)) h
  have hz := (sum_eq_zero_iff_of_nonneg (s := range (d+1))
    (f := fun j => 2*(g j 0 - g j 1)^2) (fun j _ => by positivity)).mp (hh.symm.trans hv)
  apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
  rw [← recover hq 2 (h₀ _) (ht _) (hA (hf 0 (by omega))),
      ← recover hq 2 (h₀ _) (ht _) (hA (hf 1 (by omega)))]
  apply sum_congr rfl
  intro j hj
  have e : g j 0 = g j 1 := by nlinarith [hz j hj]
  exact congrArg (q^j * ·) e

end TruthMines.Results.SixTermProgressions
