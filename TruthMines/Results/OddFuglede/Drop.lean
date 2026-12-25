module

public import TruthMines.Results.OddFuglede.Erase

/-!
# Removing an inactive digit
-/

@[expose] public noncomputable section

namespace TruthMines.Results.OddFuglede

open scoped Classical
open Finset Function

variable {K : Type} [Field K] {N m p b R n : ℕ}
    {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {A : I → ℤ} {B : J → ℤ} {D : L → ℤ} {z : K}

def cut (p : ℕ) (c : ℤ) (A : I → ℤ) (i : I) := down p A i + (c / p)*(A i % (p : ℤ))

omit [Fintype I] in
lemma cut_mod {c : ℤ} (hs : (p : ℤ) ∣ c) (hd : (b : ℤ) ∣ c - 1) (A : I → ℤ)
    (i j : I) : (b : ℤ) ∣ (p : ℤ)*(cut p c A i - cut p c A j) - (A i - A j) := by
  have he (k : I) : (p : ℤ)*cut p c A k - A k = (c-1)*(A k % (p : ℤ)) := by
    unfold cut down
    rw [mul_add, ← mul_assoc, Int.mul_ediv_cancel' hs]
    linear_combination Int.emod_add_mul_ediv (A k) (p : ℤ)
  convert dvd_mul_of_dvd_left hd (A i % (p : ℤ) - A j % (p : ℤ)) using 1
  linear_combination he i - he j

omit [Fintype I] in
lemma cut_low {i j : I} (h : (p : ℤ) ∣ A i - A j) (c : ℤ) :
    (p : ℤ)*(cut p c A i - cut p c A j) = A i - A j := by
  have he : A i % (p : ℤ) = A j % (p : ℤ) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp ((same_iff _ _ _).mp h)
  rw [cut, cut, he, add_sub_add_right_eq_sub]
  exact (delta h).symm

lemma Pair.drop [NeZero p] [NeZero m] [IsAlgClosed K] (h : Pair ℂ (p*m*b) A B)
    (hp : p.Prime) (hm : m = p^n) (hc : p.Coprime b)
    (hR : p.Coprime R) (hK : Pair K (p*m*R) A B) (hlt : R < p)
    (ha : ¬AllLow p A) {c : ℤ} (hs : ((p*m : ℕ) : ℤ) ∣ c) (hd : (b : ℤ) ∣ c - 1) :
    Pair ℂ (m*b) (cut p c A) B := by
  have hn := h.modulus
  rw [mul_assoc] at hn
  refine ⟨?_, h.size, h.card, ?_⟩
  · rw [Nat.cast_mul] at hn
    exact right_ne_zero_of_mul hn
  intro z hz i j ne
  obtain ⟨w, hw, rfl⟩ := lift_root hn hz
  rw [← mul_assoc] at hw
  simp only [← zpow_natCast w p, ← zpow_mul, ← mul_assoc]
  by_cases he : (p : ℤ) ∣ A i - A j
  · rw [cut_low he c]
    exact h.rows w hw i j ne
  rw [sum_blocks (p := p) (m := m)]
  apply sum_eq_zero
  intro x _
  obtain ⟨v, hv⟩ := hK.missing hp hm hR hlt ha x
  apply sum_eq_zero
  intro t _
  have hs' := dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_right p m)) hs
  rw [twisted hw h.pos.ne' _ (cut_mod hs' hd A i j), strip_eq hd hw h.pos.ne',
    h.cross hp hm hc hs hd hw (assembled x t v) he, block_sum, sum_of_isEmpty,
    mul_zero, mul_zero]

end TruthMines.Results.OddFuglede
