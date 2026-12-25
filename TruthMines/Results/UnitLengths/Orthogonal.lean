module

public import TruthMines.Results.UnitLengths.Transport
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Orthogonal normalization of centered rows

Undo a common translation and dilation on the cross-correlations.
The Gram identity on the centered space becomes orthogonality.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.UnitLengths

variable {X Y G : Type*} [Fintype X] [Fintype Y]

lemma translated_rows (u v : Y → ℚ) (hu : ∑ y, u y = 0) (hv : ∑ y, v y = 0)
    (t b : ℚ) :
    (fun y => (u y - b) / t) ⬝ᵥ (fun y => (v y - b) / t) =
       (u ⬝ᵥ v + Fintype.card Y * b^2) / t^2 := by
  simp only [dotProduct, div_mul_div_comm, ← Finset.sum_div, sub_mul, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hu, hv, zero_mul,
    mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq]
  ring

variable [Group G] [MulAction G X] [MulAction G Y] [DecidableEq X]

theorem normalized_rows (h : Fintype.card X = Fintype.card Y) (B : X → Y → ℚ)
    (hm : ∀ i, ∑ j, B i j = 0)
    (hi : ∀ g : G, ∀ i j, B (g • i) (g • j) = B i j) {t b : ℚ}
    (ht : t ≠ 0) (hs : t + Fintype.card X * b = 0)
    (he : ∀ x z, B x ⬝ᵥ B z = peak x t b ⬝ᵥ peak z t b) :
    Nonempty (Transport G X Y) := by
  let R : Matrix X Y ℚ := Matrix.of fun i j => (B i j - b) / t
  refine ⟨ofRows h R ?_ ?_ (fun g i j => by simp [R,hi])⟩
  · intro i
    change (∑ j, (B i j - b) / t) = 1
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hm, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← h, div_eq_iff ht]
    linear_combination -hs
  · intro i k
    unfold R
    change (fun j => (B i j - b) / t) ⬝ᵥ (fun j => (B k j - b) / t) = _
    rw [translated_rows _ _ (hm i) (hm k), he, dot_peak, ← h, div_eq_iff (pow_ne_zero 2 ht)]
    split <;> linear_combination 2*b*hs

end TruthMines.Results.UnitLengths
