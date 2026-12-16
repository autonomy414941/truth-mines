module

public import TruthMines.EvenSums.Flips

/-!
# The collision probability of independent uniform bits as a universal lower bound
-/

@[expose] public section

noncomputable section

namespace TruthMines.EvenSums

open Finset Function Real
open scoped Classical

variable {A : Type} [Fintype A] {a : ℕ}

def base (s : ℕ) : ℝ := 2^(2*s) / ((2*s).choose s : ℝ)

theorem base_pos (s : ℕ) : 0 < base s :=
  div_pos (by positivity) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))

theorem uniform_moment (s : ℕ) (f : A → Word a) :
    ∑ t : Points s a, ‖∑ m : Word a, amp (flip m f) t‖ ^ (2*s) =
    (Fintype.card A : ℝ)^(2*s) * (volume s a * ((2*s).choose s : ℝ)^a) := by
  simp only [flip_amp, norm_mul, Complex.norm_natCast, norm_prod, mul_pow, ← prod_pow, ← mul_sum]
  rw [← Fintype.prod_sum (fun (_ : Fin a) (j : Grid s) ↦ ‖ζ j + 1‖^(2*s))]
  simp only [central, prod_const, card_univ, Fintype.card_fin, mul_pow, volume]

theorem lower (s : ℕ) (f : A → Word a) :
    (Fintype.card A : ℝ)^(2*s) ≤ base s ^ a * energy s f := by
  let N := (Fintype.card (Word a) : ℝ)
  have hn : N = 2^a := by simp [N, Word]
  have hp : 0 < N := by rw [hn]; positivity
  have hc : 0 < ((2*s).choose s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hj := sum_le_sum (s := (univ : Finset (Points s a))) (fun t _ ↦
    moment_jensen (fun m : Word a ↦ amp (flip m f) t) (2*s))
  rw [← mul_sum, ← mul_sum, uniform_moment, sum_comm] at hj
  simp_rw [← fourier, flip_energy] at hj
  rw [sum_const,card_univ,nsmul_eq_mul] at hj
  have he : N * ((Fintype.card A : ℝ)^(2*s) * (volume s a * ((2*s).choose s : ℝ)^a)) ≤
      N * (N^(2*s) * (volume s a * energy s f)) :=
    hj.trans_eq (mul_left_comm _ _ _)
  have hh := le_of_mul_le_mul_left he hp
  rw [hn, ← pow_mul, Nat.mul_comm a, pow_mul (2:ℝ) (2*s) a] at hh
  apply le_of_mul_le_mul_left _ (volume_pos s a)
  unfold base
  rw [div_pow, div_mul_eq_mul_div, mul_div_assoc', le_div_iff₀ (pow_pos hc a)]
  linarith

end TruthMines.EvenSums
