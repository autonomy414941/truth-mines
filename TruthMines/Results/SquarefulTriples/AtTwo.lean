module

public import TruthMines.Results.SquarefulTriples.OddPrime

/-!
# The exceptional local calculation at two

A row isotropic modulo four and primitive modulo two has odd last
coordinate and exactly one odd entry in the first two positions.
Consequently precisely one chart survives when the label is even.
-/

open Finset

@[expose] public noncomputable section

namespace SquarefulTriples

lemma sq_mod_four (x : ℤ) : x^2 % 4 = x % 2 := by
  obtain ⟨k,hk⟩ : ∃ k, x = 2*k + x%2 := ⟨x/2,by omega⟩
  have he : x^2 = (x%2)^2 + 4*(k^2+k*(x%2)) := by
    linear_combination (x+2*k+x%2) * hk
  rw [he,Int.add_mul_emod_self_left]
  rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with h|h <;> rw [h] <;> norm_num

lemma Coord.GoodRow.parity {l : Coord} (h : GoodRow 2 l) :
    l.x % 2 + l.y % 2 = 1 ∧ l.z % 2 = 1 := by
  have hc : (4 : ℤ) ∣ l.x^2 + l.y^2 - l.z^2 :=
    (show (4 : ℤ) ∣ (↑(2:ℕ) : ℤ)^3 by norm_num).trans h.1
  have hx := sq_mod_four l.x
  have hy := sq_mod_four l.y
  have hz := sq_mod_four l.z
  by_contra ht
  apply h.primitive <;> rw [ZMod.intCast_zmod_eq_zero_iff_dvd] <;> omega

lemma mixedParity.second {w : Dir} (h : mixedParity w) (b : Bool) :
    (py b w).y % 2 = if b then 1 else 0 := by
  cases b
  · exact h.first true
  · exact h.first false

lemma mixedParity.last {w : Dir} (h : mixedParity w) (b : Bool) : (py b w).z % 2 = 1 := by
  have := parity_square w.1
  have := parity_square w.2
  unfold mixedParity at h
  change (w.1^2+w.2^2)%2 = 1
  omega

def kept (l : Coord) : Bool := decide (l.x % 2 = 1)

lemma Coord.GoodRow.at_two {l : Coord} (h : GoodRow 2 l) {w : Dir} (hw : mixedParity w)
    (b : Bool) : (¬(↑(2:ℕ) : ℤ) ∣ l.dot (py b w)) ↔ b = kept l := by
  have ht := h.parity
  have hx := hw.first b
  have hy := hw.second b
  have hz := hw.last b
  rw [Int.dvd_iff_emod_eq_zero,dot,Int.add_emod,Int.add_emod (l.x * _),Int.mul_emod l.x,Int.mul_emod l.y,
    Int.mul_emod l.z]
  norm_num only [Nat.cast_ofNat] at *
  rw [hx,hy,hz,ht.2]
  cases b <;> simp [kept] <;> omega

lemma mixed_density : ModDensity 2 mixedParity (1/2) := by
  have hne : ((0,1) : ClassPair 2) ≠ (1,0) := by decide
  refine ⟨{(0,1),(1,0)},by rw [card_pair hne]; norm_num,?_⟩
  have hz (x : ℤ) : (x : ZMod 2) = 0 ↔ x%2 = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Int.dvd_iff_emod_eq_zero]
    rfl
  have ho (x : ℤ) : (x : ZMod 2) = 1 ↔ x%2 = 1 := by
    rw [← Int.cast_one (R := ZMod 2),ZMod.intCast_eq_intCast_iff,Int.ModEq]
    norm_num
  intro w
  simp only [mixedParity,mem_insert,mem_singleton,reduce,Prod.mk.injEq,hz,ho]

end SquarefulTriples
