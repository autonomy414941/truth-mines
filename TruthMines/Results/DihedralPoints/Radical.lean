module

public import TruthMines.Results.DihedralPoints.Triples

/-!
# Radical saving from the residual coefficient

One factor of the coefficient is saved by raising the radical to
k(k+1). The saving has the same exponent for both squareful summands
after using their common upper bound.
-/

@[expose] public section

open Finset TruthMines.Core.NumberTheory ABC.Effective TruthMines.Core.NumberTheory.AbcCounting
open TruthMines.Core.NumberTheory.Campana (Form)

namespace DihedralPoints

export TruthMines.Core.NumberTheory.Campana
  (index index_pos radical_saving)

variable {k : ℕ} {t : RawTriple}

lemma pair_saving (hk : 2 ≤ k) (ht : Good k t) :
    coeff 2 t.1 * coeff 2 t.2.1 * (ABC.radical t.1 * ABC.radical t.2.1)^index k ≤
      t.2.2 ^ index k := by
  have hh := ht.1.2.2.1
  let r := ABC.radical t.1 * ABC.radical t.2.1
  have hu : coeff 2 t.1 * coeff 2 t.2.1 * r^6 ≤ t.2.2 ^ 6 := by
    have ha := radical_saving (by decide : 0 < 2) ht.1.1 ht.2.1
    have hb := radical_saving (by decide : 0 < 2) ht.1.2.1 ht.2.2.1
    calc
      _ = coeff 2 t.1 * ABC.radical t.1 ^ 6 *
          (coeff 2 t.2.1 * ABC.radical t.2.1 ^ 6) := by
        dsimp [r]; ring
      _ ≤ t.1^3 * t.2.1^3 := Nat.mul_le_mul ha hb
      _ ≤ t.2.2^3 * t.2.2^3 := by gcongr <;> omega
      _ = _ := by ring
  have hr : r ≤ t.2.2 := (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp
    ((Nat.le_mul_of_pos_left _ (Nat.mul_pos (coeff_pos ..) (coeff_pos ..))).trans hu)
  have he : 6 ≤ index k := by unfold TruthMines.Core.NumberTheory.Campana.index; nlinarith
  rw [← Nat.sub_add_cancel he,pow_add,pow_add,mul_left_comm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hr _) hu

theorem radical_weight (hk : 2 ≤ k) (ht : Good k t) :
    (label k t).weight * (rad t)^index k ≤ t.2.2 ^ index k * t.2.2^(k+1) := by
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (TruthMines.Core.NumberTheory.Campana.radical_triple_le t.1 t.2.1 t.2.2) _)).trans
  have he := radical_saving (show 0 < k by omega) (TruthMines.Core.NumberTheory.AbcCounting.sum_pos ht.1) ht.2.2.2
  rw [mul_pow]
  unfold Form.weight label
  dsimp only
  rw [mul_mul_mul_comm]
  exact Nat.mul_le_mul (pair_saving hk ht) he

end DihedralPoints
