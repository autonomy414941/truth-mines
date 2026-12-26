module

public import TruthMines.Results.SevenTermProgressions.QuadraticTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The second alphabet

The four intervals contain 184 B symbols out of 720 B. Their lengths
guarantee the strict upper bounds of the quadratic test even after
the contribution of the lower digits.
-/

@[expose] public section

open Finset

namespace TruthMines.Results.SevenTermProgressions.QuadraticTest

variable {B x : ℤ} {d j : ℕ}

private def symbols (B : ℤ) : Finset ℤ :=
  Ico 0 (60*B) ∪ Ico (180*B) (220*B) ∪ Ico (360*B) (404*B) ∪ Ico (540*B) (580*B)

private theorem alphabet_size (hB : 0 < B) : (#(symbols B) : ℤ) = 184*B := by
  unfold symbols
  rw [card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint]
  · push_cast
    rw [Int.card_Ico_of_le _ _ (by omega), Int.card_Ico_of_le _ _ (by omega),
      Int.card_Ico_of_le _ _ (by omega), Int.card_Ico_of_le _ _ (by omega)]
    ring
  all_goals
    simp only [disjoint_left, mem_union, mem_Ico]
    omega

private theorem symbols_bound (B : ℤ) : symbols B ⊆ Ico 0 (720*B) := by
  intro x hx
  simp only [symbols, mem_union, mem_Ico] at hx ⊢
  omega

private theorem valid (hB : 0 < B) (hx : x ∈ words (720*B) (symbols B) d)
    (hj : j < d) : Valid ((720*B)^(j+1)) x := by
  let q := 720*B
  have hq : 0 < q := by unfold q; positivity
  have hs := words_digit hq (symbols_bound B) hx hj
  let p := q^(j+1)
  have hp : 0 < p := by unfold p; positivity
  have in_cell (r : ℤ) (h : Bounds p r (4*(x%p)-r*p)) : Valid p x := by
    obtain ⟨he,hf⟩ := period_parts (m := 4) (x := x) (r := r) hp h.1 (by have := h.2.1; omega)
    unfold Valid
    rw [he,hf]
    unfold Bounds at h ⊢
    omega
  have scale (l u : ℤ) (h : l*B ≤ digit q j x ∧ digit q j x < u*B) :
      l*(B*q^j) ≤ x%p ∧ x%p < u*(B*q^j) := by
    have hh : 0 < q^j := by positivity
    have a := Int.emod_nonneg x hh.ne'
    have b := Int.emod_lt_of_pos x hh
    have lo := mul_le_mul_of_nonneg_left h.1 hh.le
    have hi := mul_le_mul_of_nonneg_left (show digit q j x + 1 ≤ u*B by omega) hh.le
    unfold p
    rw [split_prefix hq]
    constructor <;> linarith
  have eq : p = 720*(B*q^j) := by
    change q^(j+1) = _
    rw [pow_succ, show q = 720*B from rfl]
    ring
  simp only [symbols, mem_union, mem_Ico] at hs
  rcases hs with ((ha | ha) | ha) | ha
  · have hh := scale 0 60 (by simpa using ha)
    apply in_cell 0
    norm_num [Bounds]
    omega
  · have hh := scale 180 220 ha
    apply in_cell 1
    norm_num [Bounds]
    omega
  · have hh := scale 360 404 ha
    apply in_cell 2
    norm_num [Bounds]
    omega
  · have hh := scale 540 580 ha
    apply in_cell 3
    norm_num [Bounds]
    omega

theorem quadratic_pool (hB : 0 < B) (d : ℕ) :
    ∃ C : Finset ℤ, C ⊆ Ico 0 ((720*B)^d) ∧ Lift Quadratic (720*B) 4 d C ∧
      (184*B)^d ≤ (40000000*(d : ℤ)+1)^7 * #C := by
  have hq : 0 < 720*B := by positivity
  obtain ⟨C,hC,hl,h⟩ := testQuadratic.select (S := words (720*B) (symbols B) d)
    (d := d) hq (fun _ hx _ hj => valid hB hx hj)
  rw [words_card hq (symbols_bound B), Nat.cast_pow, alphabet_size hB] at h
  exact ⟨C, hC.trans (words_bound hq (symbols_bound B)), hl, h⟩

end TruthMines.Results.SevenTermProgressions.QuadraticTest
