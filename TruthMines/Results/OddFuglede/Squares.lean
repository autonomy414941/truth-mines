module

public import TruthMines.Results.OddFuglede.Selector

/-!
# Quadratic identity for a dephased Gram matrix
-/

@[expose] public noncomputable section

namespace TruthMines.Results.OddFuglede

open scoped Classical
open Finset Function

variable {K : Type} [Field K] {N m p b R n : ℕ}
    {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {A : I → ℤ} {B : J → ℤ} {D : L → ℤ} {z : K}

lemma Pair.stripped (h : Pair K (N*b) A B) {c : ℤ}
    (hd : (b : ℤ) ∣ c - 1) (hz : IsPrimitiveRoot z (N*b))
    {x : ZMod N} (t l : Class N B x) (ne : l ≠ t) :
    ∑ i, (z^c) ^ ((B l.val - B t.val) * A i) = 0 := by
  rw [← h.flip.rows z hz l.val t.val (fun he => ne (Subtype.ext he))]
  apply sum_congr rfl
  intro i _
  rw [← zpow_mul]
  apply phase_eq hz h.pos.ne'
  have he := (same_iff _ _ _).mpr (l.property.trans t.property.symm)
  rw [Nat.cast_mul]
  convert dvd_mul_of_dvd_left (mul_dvd_mul he hd) (A i) using 1
  ring

lemma Pair.term (h : Pair K (N*b) A B) {c : ℤ}
    (hd : (b : ℤ) ∣ c - 1) (hz : IsPrimitiveRoot z (N*b))
    {x : ZMod N} (i j : I) (t l : Class N B x) :
    ∑ a, (z^c) ^ ((A i - A a)*B t.val) * (z^c) ^ ((A a - A j)*B l.val) =
      if l = t then (Fintype.card I : K) * (z^c)^((A i - A j)*B t.val) else 0 := by
  have hn := zpow_ne_zero c (hz.ne_zero h.pos.ne')
  calc
    _ = (z^c) ^ (A i * B t.val - A j * B l.val) *
        ∑ a, (z^c) ^ ((B l.val - B t.val) * A a) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      rw [← zpow_add₀ hn, ← zpow_add₀ hn]
      congr 1
      ring
    _ = _ := by
      split
      · subst l
        simp only [sub_self, zero_mul, zpow_zero, sum_const, card_univ, nsmul_eq_mul, mul_one,
          sub_mul]
        ring
      · rw [h.stripped hd hz t l ‹_›, mul_zero]

lemma Pair.square (h : Pair K (N*b) A B) {c : ℤ}
    (hd : (b : ℤ) ∣ c - 1) (hz : IsPrimitiveRoot z (N*b)) (x : ZMod N) (i j : I) :
    ∑ a, block (z^c) N B x (A i - A a) * block (z^c) N B x (A a - A j) =
      (Fintype.card I : K) * block (z^c) N B x (A i - A j) := by
  simp only [block_sum, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_comm]
  simp only [h.term hd hz, sum_ite_eq, mem_univ, ite_true]

lemma block_size {w : ℂ} (hw : ‖w‖ = 1) (N : ℕ) (B : J → ℤ) (x : ZMod N) (d : ℤ) :
    ‖block w N B x d‖ ≤ (Fintype.card (Class N B x) : ℝ) := by
  rw [block_sum]
  apply (norm_sum_le _ _).trans
  simp [norm_zpow, hw]

lemma block_diag (w : ℂ) (N : ℕ) (B : J → ℤ) (x : ZMod N) :
    block w N B x 0 = (Fintype.card (Class N B x) : ℂ) := by
  simp [block_sum]

end TruthMines.Results.OddFuglede
