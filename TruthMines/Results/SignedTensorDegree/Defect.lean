module

public import TruthMines.Results.SignedTensorDegree.Statement

/-! Exact loss at any simultaneous character test. -/

public section

namespace TruthMines.Results.SignedTensorDegree

open Finset

variable {ι σ H : Type*} [Fintype ι]

theorem reverse_signed (z : ℤ) (u : ZMod 2) : signed z (u+1) = -signed z u := by
  have hu : u = 0 ∨ u = 1 := (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) u
  rcases hu with rfl | rfl <;> simp [signed, show (1+1 : ZMod 2) = 0 by decide]

theorem signed_loss (c : ι → ℤ) (a : ι → ZMod 2) :
    (∑ i, signed (c i) (a i)) + 2 * (loss c a : ℤ) = mass c := by
  rw [loss, mass, Nat.cast_sum, Nat.cast_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold signed
  split <;> omega

theorem defect_eq (c : ι → ℤ) (a : ι → ZMod 2) :
    weight c a + 2 * min (loss c a) (loss c (fun i => a i + 1)) = mass c := by
  have hp := signed_loss c a
  have hn := signed_loss c (fun i => a i + 1)
  simp only [reverse_signed, sum_neg_distrib] at hn
  rw [weight]
  omega

theorem loss_eq_zero_iff (c : ι → ℤ) (a : ι → ZMod 2) :
    loss c a = 0 ↔ ∀ i, 0 ≤ signed (c i) (a i) := by
  rw [loss, sum_eq_zero_iff]
  constructor
  · intro h i
    have hi := h i (mem_univ i)
    omega
  · intro h i _
    have hi := h i
    omega

theorem reaches (c : ι → ℤ) (a : ι → ZMod 2) :
    weight c a = mass c ↔ ∃ e : ZMod 2, ∀ i, 0 ≤ signed (c i) (a i + e) := by
  have hd := defect_eq c a
  constructor
  · intro h
    have hor : loss c a = 0 ∨ loss c (fun i => a i + 1) = 0 := by omega
    rcases hor with h₀ | h₁
    · exact ⟨0, by simpa using (loss_eq_zero_iff c a).mp h₀⟩
    · exact ⟨1, (loss_eq_zero_iff c _).mp h₁⟩
  · rintro ⟨e, he⟩
    have hz := (loss_eq_zero_iff c (fun i => a i + e)).mpr he
    have hor : e = 0 ∨ e = 1 := (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) e
    rcases hor with rfl | rfl
    · have h0 : loss c a = 0 := by simpa using hz
      rw [h0] at hd
      omega
    · omega

theorem unit_test (a b : ι → ZMod 2) :
    weight (fun i => signed 1 (b i)) a = mass (fun i => signed 1 (b i)) ↔
      ∃ e : ZMod 2, ∀ i, a i + e = b i := by
  have hu : ∀ x y : ZMod 2, 0 ≤ signed (signed 1 y) x ↔ x = y := by decide
  rw [reaches]
  simp only [hu]

end TruthMines.Results.SignedTensorDegree
