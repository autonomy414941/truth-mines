module

public import TruthMines.EvenSums.Fourier
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Convex.Jensen

/-!
# Averaging the energy over common bit flips
-/

@[expose] public section

noncomputable section

namespace TruthMines.EvenSums

open Finset Function Real
open scoped Classical

variable {A : Type} {s a : ℕ}

def flip (m : Word a) (f : A → Word a) (x : A) (i : Fin a) : Bool :=
  if m i then !(f x i) else f x i

theorem flip_match (m : Word a) (f : A → Word a) (u : Tuple s A) :
    Match (flip m f) u ↔ Match f u := by
  apply forall_congr'
  intro i
  cases h : m i
  · simp [row, flip, h]
  · have he (d : Bool) : row (flip m f) u d i + row f u d i = s := by
      unfold row
      rw [← sum_add_distrib]
      refine (sum_congr rfl (g := fun _ ↦ 1) ?_).trans (by simp)
      intro j _
      simp only [flip, h, ite_true]
      cases f (u (d,j)) i <;> decide
    have := he true
    have := he false
    omega

variable [Fintype A]

theorem flip_energy (s : ℕ) (m : Word a) (f : A → Word a) :
    energy s (flip m f) = energy s f := by simp [energy, hits, flip_match]

theorem flip_amp (f : A → Word a) (t : Points s a) :
    ∑ m : Word a, amp (flip m f) t =
    (Fintype.card A : ℂ) * ∏ i, (ζ (t i) + 1) := by
  unfold amp char flip
  rw [sum_comm]
  suffices ∀ x : A, (∑ m : Word a, ∏ i, ζ (t i) ^
      (if m i then !(f x i) else f x i).toNat) = ∏ i, (ζ (t i)+1) by simp_rw [this]; simp
  intro x
  rw [← Fintype.prod_sum (fun i (b : Bool) ↦
    ζ (t i) ^ (if b then !(f x i) else f x i).toNat)]
  apply prod_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  cases f x i <;> simp [add_comm]

theorem moment_jensen {B : Type} [Fintype B] [Nonempty B] (z : B → ℂ) (k : ℕ) :
    (Fintype.card B : ℝ) * ‖∑ x, z x‖ ^ k ≤
      (Fintype.card B : ℝ)^k * ∑ x, ‖z x‖^k := by
  let N := (Fintype.card B : ℝ)
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have he : ∑ _x : B, N⁻¹ = 1 := by rw [sum_const,card_univ,nsmul_eq_mul]; exact mul_inv_cancel₀ hn.ne'
  have hj := (convexOn_pow (𝕜 := ℝ) k).map_sum_le (p := fun x ↦ ‖z x‖)
    (fun _ _ ↦ (inv_pos.mpr hn).le) he (fun x _ ↦ norm_nonneg _)
  simp only [smul_eq_mul, ← mul_sum, mul_pow, inv_pow] at hj
  have hl := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le univ z) k
  have hh := mul_le_mul_of_nonneg_left hj (mul_pos hn (pow_pos hn k)).le
  rw [show N*N^k*((N^k)⁻¹*(∑ x, ‖z x‖)^k) = N*(∑ x, ‖z x‖)^k by field_simp,
    show N*N^k*(N⁻¹*∑ x, ‖z x‖^k) = N^k * ∑ x, ‖z x‖^k by field_simp] at hh
  exact (mul_le_mul_of_nonneg_left hl hn.le).trans hh

end TruthMines.EvenSums
