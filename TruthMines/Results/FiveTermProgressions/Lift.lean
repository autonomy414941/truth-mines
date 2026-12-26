module

public import TruthMines.Results.FiveTermProgressions.Alphabet
public import TruthMines.Results.SixTermProgressions.Quadratic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Removing the remaining carry

First bin the sum of first coordinates. Its first third difference is
too small to include even one negative carry. Binning the squared norm
then keeps the whole row on the same side of the cut.
-/

@[expose] public section

open Finset
namespace TruthMines.Results.FiveTermProgressions
open SevenTermProgressions SixTermProgressions

def score (q : ℤ) (d : ℕ) (x : ℤ) :=
  (∑ j ∈ range d, first q d j x) / q^(2*d)

variable {q p B : ℤ} {d j : ℕ} {f : Seq}

private theorem cancel (hp : 0 < p) (g : ℕ → Seq)
    (hs : ∀ j < d, d3 (g j) 0 ≤ 0 ∧ d3 (g j) 0 + d3 (g j) 1 = 0)
    (hc : ∀ j < d, CircleAt (36*p) (g j))
    (v : ℤ) (hv : ∀ i < 5, (∑ j ∈ range d, g j i) / p = v) :
    ∀ j < d, QuadAt 0 (g j) := by
  let F : Seq := fun i => ∑ j ∈ range d, g j i
  have H (i : ℕ) (hi : i < 5) : p*v ≤ F i ∧ F i < p*v + p := by
    have e := Int.emod_add_mul_ediv (F i) p
    have hi' : F i / p = v := hv i hi
    rw [hi'] at e
    have lo := Int.emod_nonneg (F i) hp.ne'
    have up := Int.emod_lt_of_pos (F i) hp
    omega
  have small : d3 F 0 > -(36*p) := by
    norm_num [d3]
    linarith only [hp,H 0 (by decide),H 1 (by decide),H 2 (by decide),H 3 (by decide)]
  intro j hj
  have hit : -d3 (g j) 0 ≤ ∑ r ∈ range d, -d3 (g r) 0 :=
    single_le_sum (f := fun r => -d3 (g r) 0)
      (fun r hr => neg_nonneg.mpr (hs r (mem_range.mp hr)).1) (mem_range.mpr hj)
  have he : (∑ r ∈ range d, -d3 (g r) 0) = -d3 F 0 := by
    simp only [F,d3,sum_neg_distrib,sum_sub_distrib,sum_add_distrib,←mul_sum]
  have sg := hs j hj
  have h₀ := zero_of_dvd (hc j hj 0 (by decide)) (by omega) (by omega)
  intro i hi
  obtain rfl|rfl : i = 0 ∨ i = 1 := by omega
  · exact h₀
  · omega

private theorem lift (hq : 0 < q) (hf : QuadAt 0 f)
    (hv : ∀ i < 5, f i ∈ Ico 0 (q^(2*d)))
    (hc : ∀ i < 5, ∀ j < d, Allowed (q^(2*d)) (first q d j (f i)) (second q d j (f i)) ∧
        (q^(2*d) ≤ 160000*(first q d j (f i)-9*q^(2*d)) ∨
         q^(2*d) ≤ 160000*(9*q^(2*d)-first q d j (f i))))
    (z v : ℤ) (hz : ∀ i < 5, score q d (f i) = z)
    (hbin : ∀ i < 5, bin q d (f i) = v) :
    ∀ k ≤ 2*d+1, QuadAt 0 fun i => rep q 4 (bits q d) k (f i) := by
  have hp : 0 < q^(2*d) := by positivity
  let g : ℕ → Seq := fun j i => first q d j (f i)
  have ht (j : ℕ) (hj : j < d) : CircleAt (36*q^(2*d)) (g j) := by
    have H := residue hf q 36 0 (show 2*j+1 ≤ 2*d by omega)
    simp only [sub_zero] at H
    exact H
  have hu (j : ℕ) (hj : j < d) : CircleAt (64*q^(2*d)) (fun i => second q d j (f i)) :=
    residue hf q 64 _ (by omega)
  have sign (j : ℕ) (hj : j < d) := first_sign
    (fun i hi => (hc i hi j hj).1) (ht j hj) (hu j hj)
  have H := cancel hp g sign ht z hz
  have hb (i : ℕ) (hi : i < 5) (j : ℕ) (hj : j < d) :
      0 ≤ g j i ∧ g j i < 12*q^(2*d) := by
    have a := (hc i hi j hj).1.bounds
    exact ⟨a.1,a.2.1⟩
  apply lift_pairs hq hf hv H
  intro j hj
  apply second_lift (fun i hi => (hc i hi j hj).1) (hu j hj)
  intro i hi
  have E := stable (n := 0) hp H hj hb v hbin i hi
  have m := (hc 0 (by decide) j hj).2
  unfold g at E
  omega

def cost (d : ℕ) : ℤ := (12*(d:ℤ)+1)*colors d * (2*(d:ℤ)+1)*(6*18432000)^2

theorem cost_pos (d : ℕ) : 0 < cost d := by unfold cost colors; positivity

theorem quadratic_stage (h : 0 < B) (d : ℕ) :
    ∃ S : Finset ℤ, S ⊆ Ico 0 ((radix B)^(2*d)) ∧ SafeAt 0 S ∧
      letters^d * (radix B)^(2*d) ≤ ((18432000^2)^d * B^2 * cost d) * #S := by
  let q := radix B
  have hq : 0 < q := radix_pos h
  let A := words (q^2) (alphabet B) d
  have hA : A ⊆ Ico 0 (q^(2*d)) := by
    rw [pow_mul]
    exact words_bound (by positivity) (alphabet_bound h)
  let W := (12*(d:ℤ)+1)
  have hW : 0 < W := by unfold W; positivity
  have hc : 0 < colors d := by unfold colors; positivity
  let key := fun x => (score q d x, bin q d x)
  let opts := Ico 0 W ×ˢ Ico 0 (colors d)
  have ok (x : ℤ) (hx : x ∈ A) : key x ∈ opts := by
    have hb (j : ℕ) (hj : j < d) : 0 ≤ first q d j x ∧ first q d j x < 12*q^(2*d) := by
      have a := (valid h hx hj).1.bounds
      exact ⟨a.1,a.2.1⟩
    have hp : 0 < q^(2*d) := by positivity
    rw [mem_product]
    constructor
    · have H : (∑ j ∈ range d, first q d j x) ≤ d*(12*q^(2*d)) := by
        simpa using sum_le_sum (s := range d) (f := fun j => first q d j x)
          (g := fun _ => 12*q^(2*d)) (fun j hj => (hb j (mem_range.mp hj)).2.le)
      simp only [key,score,mem_Ico]
      exact ⟨Int.ediv_nonneg (sum_nonneg fun j hj => (hb j (mem_range.mp hj)).1) hp.le,
        (Int.ediv_lt_iff_lt_mul hp).mpr (by unfold W; linarith only [H,hp])⟩
    · have H := mass_bound (d := d) (p := q^(2*d)) (g := fun j _ => first q d j x) hb
      have hp' : 0 < (q^(2*d))^2 := by positivity
      simp only [key,bin,mem_Ico]
      constructor
      · exact Int.ediv_nonneg (mul_nonneg (by positivity) H.1) hp'.le
      · apply (Int.ediv_lt_iff_lt_mul hp').mpr
        unfold colors
        unfold mass at H
        linarith only [hp',mul_le_mul_of_nonneg_left H.2 (sq_nonneg (precision d))]
  obtain ⟨v,_,hv⟩ := large_fiber (A := A) (B := opts) key
    ⟨(0,0),mem_product.mpr ⟨mem_Ico.mpr ⟨le_rfl,hW⟩,mem_Ico.mpr ⟨le_rfl,hc⟩⟩⟩ ok
  let C := {x ∈ A | key x = v}
  have sub : C ⊆ A := filter_subset _ _
  have hl : LiftedAt 0 (QuadAt 0) q 4 (bits q d) (2*d) C := by
    intro f hf hp
    exact lift hq hp (fun i hi => hA (sub (hf i hi)))
      (fun i hi _ hj => valid h (sub (hf i hi)) hj) v.1 v.2
      (fun i hi => congrArg Prod.fst (mem_filter.mp (hf i hi)).2)
      (fun i hi => congrArg Prod.snd (mem_filter.mp (hf i hi)).2)
  obtain ⟨S,hS,hs,hh⟩ := safe hq (bit_values q d) (fun _ => by simp [bits])
    (fun x => by unfold bits; split <;> first | rfl | omega) (sub.trans hA) hl
  refine ⟨S,hS.trans (sub.trans hA),hs,?_⟩
  have H : (#A : ℤ) ≤ (#opts : ℤ) * #C := by exact_mod_cast hv
  unfold A opts at H
  rw [card_product,Nat.cast_mul,Int.card_Ico_of_le _ _ hW.le,Int.card_Ico_of_le _ _ hc.le,
    sub_zero,sub_zero, words_card (by positivity) (alphabet_bound h), Nat.cast_pow, alphabet_card h] at H
  have K := H.trans (mul_le_mul_of_nonneg_left hh (mul_nonneg hW.le hc.le))
  have J := mul_le_mul_of_nonneg_left K (show 0 ≤ ((18432000:ℤ)^2)^d by positivity)
  unfold W q radix at J
  unfold cost radix
  simp only [Nat.cast_mul, Nat.cast_ofNat] at J
  rw [pow_mul,mul_pow,mul_pow]
  rw [mul_pow] at J
  linarith only [J]

end TruthMines.Results.FiveTermProgressions
