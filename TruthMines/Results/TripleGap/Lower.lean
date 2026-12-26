module

public import TruthMines.Results.TripleGap.Moment

/-!
# A lower bound for weighted collisions by suffix symmetrization
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TripleGap

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory.SubsetSum

variable {A : Type} {a b : ℕ}

theorem flip_value (m : Word b) (g : A → Word b) (u : Quad A) :
    value (Core.InformationTheory.SubsetSum.flip m g) u = value g u := by
  apply prod_congr rfl
  intro i _
  cases h : m i
  · simp [row, Core.InformationTheory.SubsetSum.flip, h]
  · have he (d : Bool) : row (Core.InformationTheory.SubsetSum.flip m g) u d i + row g u d i = 2 := by
      unfold row
      rw [← sum_add_distrib]
      refine (sum_congr rfl (g := fun _ ↦ 1) ?_).trans (by simp)
      intro j _
      simp only [Core.InformationTheory.SubsetSum.flip, h, ite_true]
      cases g (u (d,j)) i <;> decide
    have := he true
    have := he false
    unfold K
    split_ifs <;> first | rfl | omega

variable [Fintype A]

theorem flip_Q (m : Word b) (f : A → Word a) (g : A → Word b) :
    Q f (Core.InformationTheory.SubsetSum.flip m g) = Q f g := by simp [Q, flip_value]

theorem sum_signal (f : A → Word a) (g : A → Word b) (p : Probe a b) :
    ∑ m : Word b, signal f (Core.InformationTheory.SubsetSum.flip m g) p = amp f p.1 * ∏ i, (rotor (p.2 i)+1) := by
  unfold signal wave amp
  rw [sum_comm, sum_mul]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum]
  congr 1
  unfold spinChar Core.InformationTheory.SubsetSum.flip
  rw [← Fintype.prod_sum (fun i (d : Bool) ↦
    rotor (p.2 i) ^ (if d then !(g x i) else g x i).toNat)]
  apply prod_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  cases g x i <;> simp [add_comm]

theorem energy_weight (f : A → Word a) (g : A → Word b) :
    gamma^b * energy 2 f ≤ Q f g := by
  have hc : (Fintype.card (Word b) : ℝ) = 2^b := by simp [Word]
  have hi := sum_le_sum (s := (univ : Finset (Probe a b))) (fun p _ ↦
    moment_jensen (fun m ↦ signal f (Core.InformationTheory.SubsetSum.flip m g) p) 4)
  simp_rw [← mul_sum, sum_signal, norm_mul, norm_prod, mul_pow, ← prod_pow, rotor_four,
    prod_const, card_univ, Fintype.card_fin] at hi
  rw [sum_comm, Fintype.sum_prod_type] at hi
  simp_rw [← fourth, flip_Q, sum_const, card_univ, nsmul_eq_mul, hc, ← mul_sum, ← sum_mul] at hi
  have hf : ∑ t : Points 2 a, ‖amp f t‖^4 = volume 2 a * energy 2 f := (fourier 2 f).symm
  rw [hf, mul_pow, show (16:ℝ)^b = (2^b:ℝ)^4 by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num] at hi
  apply le_of_mul_le_mul_left _
    (show 0 < (2^b:ℝ)^4 * 2^b * size a b by have := size_pos a b; positivity)
  unfold size at *
  linarith

theorem lower_Q (f : A → Word a) (g : A → Word b) :
    gamma^b * (Fintype.card A : ℝ)^4 ≤ (8/3:ℝ)^a * Q f g := by
  have hb : base 2 = 8/3 := by norm_num [base, Nat.choose]
  have hh := lower 2 f
  rw [hb] at hh
  refine (mul_le_mul_of_nonneg_left hh (pow_nonneg gamma_pos.le b)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (energy_weight f g) (by positivity)

end TruthMines.Results.TripleGap
