module

public import TruthMines.Results.BicyclicDominance.Slice
public import TruthMines.Results.BicyclicDominance.Counting
public import TruthMines.Results.BicyclicCoinvariants.Linearize

/-!
# Size at the augmentation and its behavior under replication
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BicyclicDominance

open Finset TruthMines.Results.BicyclicCoinvariants
open scoped Classical Matrix PowerSeries

variable {p s : ℕ} [Fact p.Prime]

variable {m d a b n : ℕ}

theorem size_ker (A H C : Mat p s) (E : Fin d → Mat p s) (a b n : ℕ) :
    size A H C E a b n = Nat.card (operator A H C E a b n).ker := endo_count _

theorem size_positive (A H C : Mat p s) (E : Fin d → Mat p s) (a b n : ℕ) :
    0 < size A H C E a b n := by
  rw [size_ker]
  exact Nat.card_pos

theorem bound_positive (C : Mat p s) (a b n : ℕ) :
    0 < bound C a b n := Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) (size_positive ..)

private theorem rotate_origin (p s n : ℕ) [Fact p.Prime] :
    rotate p s 0 0 n - 1 = 0 := by
  have h : rotate p s 0 0 n = 1 := by
    apply AddMonoid.End.ext
    intro f
    funext g
    change f (g+1) = f g
    congr 1
    have : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  rw [h]
  exact sub_self (1 : AddMonoid.End (Columns p s 0 0 n))

private theorem Y_origin (p s n : ℕ) [Fact p.Prime] :
    blocks 0 0 n (Y p s) = 0 := by
  have h : act 0 n (omegaAt 0 (Y p s)) = 0 := killed le_sup_left
  rw [omega_zero] at h
  rw [← map_zero (blocks 0 0 n)]
  apply blocks_eq
  rw [h, map_zero]

theorem op_origin (A H C : Mat p s) (E : Fin d → Mat p s) (n : ℕ) :
    operator A H C E 0 0 n = -blocks 0 0 n ((p : Mat p s)*C) := by
  unfold operator
  have he (i : Fin d) : (0 : AddMonoid.End (Columns p s 0 0 n)) ^ (i.val+2) = 0 :=
    by rw [pow_succ', zero_mul]
  apply AddMonoid.End.ext
  intro x
  simp only [rotate_origin, he, map_add, map_mul, Y_origin, zero_mul, mul_zero,
    end_add, end_sub, end_sum]
  change 0 - (0 + _ + ∑ _ : Fin d, (0 : Columns p s 0 0 n)) = -(_ : Columns p s 0 0 n)
  simp only [zero_add, sum_const_zero, add_zero, zero_sub]
  rfl

theorem bound_as (A H C : Mat p s) (E : Fin d → Mat p s) (a b n : ℕ) :
    bound C a b n =
    p ^ (s * (min n (a+b) + ∑ j ∈ range b, (p^(j+1) - p^j) * min n (a+b - (2*j+1)))) *
      size A H C E 0 0 (n-(a+b)) := by
  rw [bound, size_ker, size_ker, op_origin, op_origin]

theorem repeat_origin (C : Mat p s) (m n : ℕ) :
    size 0 0 (repeatMat m C) (0 : Fin 0 → Mat p (m*s)) 0 0 n =
      size 0 0 C (0 : Fin 0 → Mat p s) 0 0 n ^ m := by
  rw [size_ker, size_ker, op_origin, op_origin]
  apply diagonal_count _ _ _ proj_bijective
  · intro f i
    change proj i (-blocks 0 0 n ((p : Mat p (m*s)) * repeatMat m C) f) =
      -blocks 0 0 n ((p : Mat p s)*C) (proj i f)
    rw [map_neg, ← map_natCast (repeatMat m), ← map_mul, proj_repeat]
  · exact funext (fun i ↦ map_zero _)

theorem repeat_bound (C : Mat p s) (m a b n : ℕ) :
    bound (repeatMat m C) a b n = bound C a b n ^ m := by
  rw [bound, bound, repeat_origin, mul_pow, ← pow_mul, mul_assoc m s, mul_comm m]

end TruthMines.Results.BicyclicDominance
