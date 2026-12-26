module

public import TruthMines.Results.SidonNoise.Converse

/-!
# Dilation of a boundary weight on the integer alphabet
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SidonNoise

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory

variable {q k m d L : ℕ} {u : ℕ → ℝ} {K D : ℝ} {p : Law (Fin m)}

/-- A finite law and a boundary correction valid at all integer shifts. -/
structure Profile (p : Law (Fin m)) (u : ℕ → ℝ) (d : ℕ) (D K : ℝ) : Prop where
  positive : ∀ i, 0 < p.w i
  symmetric : ∀ i, p.w i.rev = p.w i
  dpos : 0 < D
  entropy : log D ≤ p.entropy
  pos : ∀ j, 0 < u j
  tail : ∀ j, d ≤ j → u j = 1
  cost : (m:ℝ) + 2 * ((∑ j ∈ range d, u j) - d) ≤ K
  score : ∀ x : ℕ, 0 ≤ p.mean (fun i ↦ log (u (x + i.val)))

def envelope (u : ℕ → ℝ) (k L y : ℕ) : ℝ :=
  u (y/k) * u ((L-1-y)/k)

theorem block_sum (u : ℕ → ℝ) (d : ℕ) (hk : 0 < k) :
    ∑ y ∈ range (d*k), u (y/k) = k * ∑ j ∈ range d, u j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, mul_add]
    congr 1
    have e (y : ℕ) (hy : y ∈ range k) : u ((d*k+y)/k) = u d := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk,
        Nat.div_eq_of_lt (mem_range.mp hy), zero_add]
    rw [sum_congr rfl e, sum_const, card_range, nsmul_eq_mul]

theorem padded_sum (ht : ∀ j, d ≤ j → u j = 1) (hk : 0 < k) (hl : d*k ≤ L) :
    ∑ y ∈ range L, u (y/k) = k * ∑ j ∈ range d, u j + ((L:ℝ) - d*k) := by
  conv_lhs => rw [← Nat.add_sub_of_le hl, sum_range_add]
  rw [block_sum u d hk]
  have e (y : ℕ) (_hy : y ∈ range (L-d*k)) : u ((d*k+y)/k) = 1 :=
    ht _ ((Nat.le_div_iff_mul_le hk).mpr (Nat.le_add_right _ _))
  rw [sum_congr rfl e]
  simp [Nat.cast_sub hl]

theorem envelope_sum (ht : ∀ j, d ≤ j → u j = 1) (hk : 0 < k) (hl : 2*d*k ≤ L) :
    ∑ y ∈ range L, envelope u k L y = L + 2 * (k:ℝ) * ((∑ j ∈ range d, u j) - d) := by
  have he (y : ℕ) : envelope u k L y = u (y/k) + u ((L-1-y)/k) - 1 := by
    unfold envelope
    rw [Nat.mul_assoc] at hl
    by_cases h : d*k ≤ y
    · rw [ht _ ((Nat.le_div_iff_mul_le hk).mpr h)]
      ring
    · rw [ht _ ((Nat.le_div_iff_mul_le hk).mpr (show d*k ≤ L-1-y by omega))]
      ring
  simp only [he, sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  rw [sum_range_reflect (fun j ↦ u (j/k)) L, padded_sum ht hk
    (by rw [Nat.mul_assoc] at hl; omega : d*k ≤ L)]
  ring

theorem Profile.budget_sum (h : Profile p u d D K) (hq : 1 ≤ q) (hk : 0 < k)
    (hl : 2*d*k ≤ q + m*k - 1) :
    ∑ y ∈ range (q + m*k - 1), envelope u k (q + m*k - 1) y ≤ (q:ℝ) - 1 + K*k := by
  rw [envelope_sum h.tail hk hl, Nat.cast_sub (by omega)]
  push_cast
  linarith [mul_le_mul_of_nonneg_right h.cost (Nat.cast_nonneg (α := ℝ) k)]

end TruthMines.Results.SidonNoise
