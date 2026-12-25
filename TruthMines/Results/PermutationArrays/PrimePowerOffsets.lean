module

public import TruthMines.Results.PermutationArrays.OffsetInsertion
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Permutation arrays a fixed distance above prime powers

For every fixed positive r, simultaneous insertion achieves order q^(3/2)
at length q+r and distance q+r-1 for all sufficiently large prime powers q.
The finite estimate allows an arbitrary choice of the block parameters.
-/

@[expose] public section

open Function Fintype

namespace TruthMines.Results.PermutationArrays

variable {q b k r : ℕ}

open OffsetInsertion in
/-- Each column has k labels per block. The independent scalings retain at
least half the candidates and taking a common offset costs a factor q^r. -/
theorem prime_power_offset_insertion_aux (hq : IsPrimePow q) (hk : 1 ≤ k)
    (fit : b * k ≤ q - 1) (room : 32 * (r * (k + 1)) ^ 2 ≤ q - 1) :
    ∃ m : ℕ, HasParallelInsertion q r m ∧ b * (q * k ^ (2*r)) ≤ 2 * q ^ r * m := by
  classical
  obtain ⟨p, e, hp, he, rfl⟩ := hq
  let : Fact p.Prime := ⟨Nat.prime_iff.mpr hp⟩
  let E := GaloisField p e
  let := Fintype.ofFinite E
  have hc : card E = p ^ e := card_eq_nat_card.trans (GaloisField.card p e he.ne')
  obtain ⟨slope⟩ := Embedding.nonempty_of_card_le (show card (Fin b) ≤ card Eˣ by
    rw [card_fin, card_units, hc]
    exact (Nat.le_mul_of_pos_right _ hk).trans fit)
  obtain ⟨label⟩ := Embedding.nonempty_of_card_le (show card (Fin b × Fin k) ≤ card Eˣ by
    rwa [card_prod, card_fin, card_fin, card_units, hc])
  let B : Blocks E b k := ⟨slope, label⟩
  have space : 2 * (card (Column r) * card (Bool × Option (Fin k))) ^ 2 ≤ card Eˣ := by
    simp only [Column, card_sum, card_fin, card_prod, card_bool, card_option]
    rw [card_units, hc]
    convert room using 1
    ring
  obtain ⟨w, y, S, count, h⟩ := exists_separated_fiber (B.diff (r := r)) B.offset space
  refine ⟨S.card, ⟨E, Fin b, S, _, _, inferInstance, _, hc, card_coe S, B.scheme h⟩, ?_⟩
  simpa only [Candidate, Column, card_prod, card_fin, card_fun, card_sum, hc, two_mul r] using count

private lemma parameters (hr : 1 ≤ r) (large : 42 * r ≤ q.sqrt) :
    ∃ k : ℕ, 1 ≤ k ∧ 6 * r * (q.sqrt + 1) * k ≤ q - 1 ∧
      32 * (r * (k + 1)) ^ 2 ≤ q - 1 ∧ q ≤ (8 * r * k) ^ 2 := by
  let s := q.sqrt
  let k := s / (6 * r) - 1
  have pos : 0 < 6 * r := by omega
  have count : 7 ≤ s / (6 * r) := (Nat.le_div_iff_mul_le pos).mpr (by unfold s; omega)
  have hk : 6 ≤ k := by unfold k; omega
  have eq : k + 1 = s / (6 * r) := by unfold k; omega
  have lower : 6 * r * (k + 1) ≤ s := by rw [eq]; exact Nat.mul_div_le _ _
  have upper : s < 6 * r * (k + 1 + 1) := by rw [eq]; exact Nat.lt_mul_div_succ _ pos
  have sq : s ^ 2 ≤ q := Nat.sqrt_le' _
  refine ⟨k, by omega, ?_, ?_, ?_⟩
  · have fit : 6 * r * (s + 1) * k < s ^ 2 := by
      nlinarith only [Nat.mul_le_mul_right (s+1) lower, Nat.mul_le_mul_right (s+1) hr,
        Nat.zero_le s]
    exact Nat.le_sub_one_of_lt (fit.trans_le sq)
  · have gap : 0 < r * (k + 1) := Nat.mul_pos hr (by omega)
    apply Nat.le_sub_one_of_lt
    refine lt_of_lt_of_le ?_ ((Nat.pow_le_pow_left lower 2).trans sq)
    nlinarith only [show 0 < (r * (k + 1)) ^ 2 from Nat.pow_pos gap]
  · have width : s + 1 ≤ 8 * r * k := by
      nlinarith only [upper, Nat.mul_le_mul_left r hk]
    exact (Nat.lt_succ_sqrt' q).le.trans (Nat.pow_le_pow_left width 2)

/-- The insertion scheme itself has size at least 3r q^(3/2) / (8r)^(2r). -/
theorem prime_power_offset_scheme_aux (hq : IsPrimePow q) (hr : 1 ≤ r) (large : 42 * r ≤ q.sqrt) :
    ∃ m : ℕ, HasParallelInsertion q r m ∧
      3 * (r : ℝ) * q * √(q : ℝ) ≤ (8 * (r : ℝ)) ^ (2*r) * m := by
  obtain ⟨k, hk, fit, room, width⟩ := parameters hr large
  obtain ⟨m, hm, count⟩ := prime_power_offset_insertion_aux hq hk fit room
  have cap : q ^ r ≤ (8 * r) ^ (2*r) * k ^ (2*r) := by
    simpa only [← pow_mul, mul_pow] using Nat.pow_le_pow_left width r
  have bound : 3 * r * q * (q.sqrt + 1) ≤ (8 * r) ^ (2*r) * m := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 2) (show 0 < q ^ r from Nat.pow_pos hq.pos))
    calc
      _ ≤ 2 * ((8 * r) ^ (2*r) * k ^ (2*r)) * (3 * r * q * (q.sqrt + 1)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 cap)
      _ = (8 * r) ^ (2*r) * (6 * r * (q.sqrt + 1) * (q * k ^ (2*r))) := by ring
      _ ≤ (8 * r) ^ (2*r) * (2 * q ^ r * m) := Nat.mul_le_mul_left _ count
      _ = _ := by ring
  refine ⟨m, hm, ?_⟩
  have realBound : 3 * (r : ℝ) * q * (q.sqrt + 1 : ℝ) ≤ (8 * (r : ℝ)) ^ (2*r) * m := by
    exact_mod_cast bound
  exact (mul_le_mul_of_nonneg_left Real.real_sqrt_le_nat_sqrt_succ (by positivity)).trans realBound

/-- At every fixed positive offset above prime powers the exponent is at
least 3/2, with a threshold and coefficient depending only on the offset. -/
theorem prime_power_offset_bound_aux (hq : IsPrimePow q) (hr : 1 ≤ r) (large : 42 * r ≤ q.sqrt) :
    ∃ m : ℕ, HasArray (q + r) m ∧
      3 * (r : ℝ) * q * √(q : ℝ) ≤ (8 * (r : ℝ)) ^ (2*r) * m := by
  obtain ⟨m, hm, bound⟩ := prime_power_offset_scheme_aux hq hr large
  exact ⟨m, hm.toArray, bound⟩

end TruthMines.Results.PermutationArrays
