module

public import TruthMines.Results.TridiscGrowth.Signs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lacunary substitution

Signed digits up to two in absolute value allow differences of codes.
The leading power determines the sign even after subtracting one from
every endpoint coordinate to make the switching rule symmetric.
-/

@[expose] public section

open Finset

namespace TruthMines.Results.TridiscGrowth

variable {m : ℕ} {S : Set (Leaf m)} {x y : Code m}

def freq (x : Code m) (a : Axis) : ℤ := ∑ j : Leaf m, x j * (tip j a : ℤ)
def expo (x : Code m) : Point := fun a => (freq x a).toNat

lemma freq_add (x y : Code m) (a : Axis) : freq (x + y) a = freq x a + freq y a := by
  simp [freq, add_mul, sum_add_distrib]

lemma freq_neg (x : Code m) (a : Axis) : freq (-x) a = -freq x a := by
  simp [freq, sum_neg_distrib]

@[simp] lemma freq_atom (j : Leaf m) (a : Axis) : freq (atom j) a = tip j a := by
  simp [freq, atom, ite_mul]

@[simp] lemma expo_atom (j : Leaf m) : expo (atom j) = tip j := by
  funext a
  simp [expo]

lemma tip_cast (j : Leaf m) (a : Axis) :
    (tip j a : ℤ) = 2 * 4 ^ rank a j - 1 := by
  have hp := mid_pos j a
  rw [tip, Nat.cast_sub (by omega)]
  simp [mid]

lemma digits_bound (a : Axis) (n : ℕ) (s : Finset (Leaf m))
    (hx : ∀ j, -2 ≤ x j ∧ x j ≤ 2)
    (hs : ∀ j ∈ s, rank a j < n) :
    3 * |∑ j ∈ s, x j * (tip j a : ℤ)| ≤ 4 * (4 ^ n - 1) := by
  have hi : s.image (rank a) ⊆ range n := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (hs j hj)
  have he : |∑ j ∈ s, x j * (tip j a : ℤ)| ≤ ∑ k ∈ range n, (4 : ℤ) * 4 ^ k := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hl := sum_le_sum_of_subset_of_nonneg (f := fun k => (4 : ℤ) * 4 ^ k)
      hi (fun _ _ _ => by positivity)
    rw [sum_image (rank_injective a).injOn] at hl
    refine le_trans (sum_le_sum fun j _ => ?_) hl
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) (tip j a))]
    have hj : |x j| ≤ 2 := abs_le.mpr (hx j)
    have hm := mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg (α := ℤ) (tip j a))
    rw [tip_cast] at hm ⊢
    linarith
  rw [← mul_sum] at he
  nlinarith only [he, geom_sum_mul (4 : ℤ) n]

lemma freq_pos_of_lead (a : Axis) (hx : ∀ j, -2 ≤ x j ∧ x j ≤ 2)
    (j : Leaf m) (hj : 0 < x j) (hl : ∀ i, x i ≠ 0 → rank a i ≤ rank a j) :
    0 < freq x a := by
  let s := univ.filter (fun i => x i ≠ 0)
  have hmem : j ∈ s := mem_filter.mpr ⟨mem_univ _, hj.ne'⟩
  have hs : ∀ i ∈ s.erase j, rank a i < rank a j := by
    intro i hi
    obtain ⟨hne, hi'⟩ := mem_erase.mp hi
    exact lt_of_le_of_ne (hl i (mem_filter.mp hi').2) (fun h => hne (rank_injective a h))
  have hb := digits_bound a _ _ hx hs
  have ht := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ x j by omega)
    (Nat.cast_nonneg (α := ℤ) (tip j a))
  have he : freq x a = ∑ i ∈ s, x i * (tip i a : ℤ) := by
    unfold freq
    symm
    refine sum_subset (subset_univ _) fun i _ hi => ?_
    have hi' : x i = 0 := by simpa [s] using hi
    rw [hi', zero_mul]
  rw [he, ← add_sum_erase _ _ hmem]
  have hneg := neg_le_abs (∑ i ∈ s.erase j, x i * (tip i a : ℤ))
  linarith only [hb, ht, tip_cast j a, hneg, show 0 < (4 : ℤ) ^ rank a j by positivity]

lemma Fits.freq_pos (hx : Fits S plus x) (a : Axis) : 0 < freq x a := by
  obtain ⟨j, _, he, hl⟩ := hx.lead a
  refine freq_pos_of_lead a (fun i => ?_) j (by rw [he]; exact Int.one_pos) hl
  have := hx.bound i
  omega

lemma Fits.expo_bound (hx : Fits S plus x) (a : Axis) :
    3 * expo x a ≤ 4 ^ (m ^ 3 + 1) := by
  have hb := digits_bound a (m ^ 3) univ (x := x)
    (fun i => by have := hx.bound i; omega) (fun j _ => rank_lt a j)
  change 3 * |freq x a| ≤ _ at hb
  rw [abs_of_pos (hx.freq_pos a)] at hb
  have hpow : (4 : ℤ) ^ (m ^ 3 + 1) = 4 ^ (m ^ 3 : ℕ) * 4 := pow_succ _ _
  have hn : (↑(expo x a) : ℤ) = freq x a := Int.toNat_of_nonneg (hx.freq_pos a).le
  have he : (3 : ℤ) * ↑(expo x a) ≤ 4 ^ (m ^ 3 + 1) := by linarith only [hn, hb, hpow]
  exact_mod_cast he

private lemma freq_compare (a : Axis) (hx : ∀ j, -1 ≤ x j ∧ x j ≤ 1)
    (hy : ∀ j, -1 ≤ y j ∧ y j ≤ 1) (j : Leaf m) (hj : x j < y j)
    (hl : ∀ i, x i ≠ y i → rank a i ≤ rank a j) : freq x a < freq y a := by
  have hp := freq_pos_of_lead (x := y + -x) a (fun i => by
    have := hx i
    have := hy i
    simp only [Pi.add_apply, Pi.neg_apply]
    omega) j (by simp only [Pi.add_apply, Pi.neg_apply]; omega)
    (fun i hi => hl i (by simp only [Pi.add_apply, Pi.neg_apply] at hi; omega))
  rw [freq_add, freq_neg] at hp
  omega

lemma freq_determines (a : Axis) (hx : ∀ j, -1 ≤ x j ∧ x j ≤ 1)
    (hy : ∀ j, -1 ≤ y j ∧ y j ≤ 1) (h : freq x a = freq y a) : x = y := by
  by_contra hn
  let s := univ.filter (fun i => x i ≠ y i)
  have hs : s.Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
    exact ⟨j, by simp [s, hj]⟩
  obtain ⟨j, hj, hl⟩ := s.exists_max_image (rank a) hs
  have he := (mem_filter.mp hj).2
  have hm (i : Leaf m) (hi : x i ≠ y i) : rank a i ≤ rank a j :=
    hl i (by simp [s, hi])
  rcases lt_or_gt_of_ne he with hlt | hgt
  · exact (freq_compare a hx hy j hlt hm).ne h
  · exact (freq_compare a hy hx j hgt (fun i hi => hm i hi.symm)).ne h.symm

lemma Fits.expo_eq_tip (hx : Fits S plus x) (j : Leaf m) :
    expo x = tip j ↔ x = atom j := by
  refine ⟨fun h => ?_, fun h => h ▸ expo_atom j⟩
  refine freq_determines 0 hx.bound (atom_fits (Set.mem_univ j)).bound ?_
  rw [freq_atom, ← h]
  exact (Int.toNat_of_nonneg (hx.freq_pos 0).le).symm

end TruthMines.Results.TridiscGrowth
