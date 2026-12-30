module
public import TruthMines.Results.DistributedReadoutBarrier.SpaceProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! A diagonal operator on a flag, represented without choosing bases. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

namespace Interlace

variable {β : Type} [Fintype β] [DecidableEq β]


variable {n k : ℕ} {a : ℕ → ℂ} {S : ℕ → ColSpace β} {B : Op β}

/-- The jumps are a i - a (i+1), with final value 1. -/
@[expose] public def phaseFlag (S : ℕ → ColSpace β) (n : ℕ) (a : ℕ → ℂ) : Op β :=
  1 + ∑ i ∈ range n, (a i - a (i+1)) • proj (S i)

@[expose] public def acts (U : Op β) (a : ℂ) (B : Op β) : Prop :=
  U * B = a • B ∧ Uᴴ * B = star a • B

@[expose] public def within (S : ℕ → ColSpace β) (n k : ℕ) (B : Op β) : Prop :=
  k ≤ n ∧ ∀ i < n, proj (S i) * B = if i < k then 0 else B

private theorem reduce_flag (h : within S n k B) (ha : a n = 1) :
    phaseFlag S n a * B = a k • B := by
  let T (i : ℕ) := a (max i k) • B
  have he : (∑ i ∈ range n, ((a i - a (i+1)) • proj (S i)) * B) =
      ∑ i ∈ range n, (T i - T (i+1)) := by
    apply sum_congr rfl
    intro i hi
    rw [Matrix.smul_mul, h.2 i (mem_range.mp hi)]
    unfold T
    by_cases hik : i < k
    · rw [ite_eq_left hik, max_eq_right hik.le, max_eq_right (show i+1 ≤ k by omega),
        smul_zero, sub_self]
    · rw [ite_eq_right hik,max_eq_left (by omega),max_eq_left (by omega), sub_smul]
  have ht : (∑ i ∈ range n, (T i - T (i+1))) = T 0 - T n := by
    rw [← neg_sub (T n), ← sum_range_sub T n, ← sum_neg_distrib]
    simp only [neg_sub]
  rw [phaseFlag,Matrix.add_mul,Matrix.one_mul,Matrix.sum_mul,he,ht]
  unfold T
  rw [max_eq_right (Nat.zero_le _),max_eq_left h.1,ha,one_smul,add_sub_cancel]

public theorem evaluate (h : within S n k B) (ha : a n = 1) :
    acts (phaseFlag S n a) (a k) B := by
  refine ⟨reduce_flag h ha,?_⟩
  have hadj : (phaseFlag S n a)ᴴ = phaseFlag S n (fun i => star (a i)) := by
    simp only [phaseFlag,Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,star_sub,(self _).eq]
  rw [hadj]
  exact reduce_flag (a := fun i => star (a i)) h (by simp [ha])

public theorem on_step {L T : ColSpace β}
    (hk : k ≤ n) (hlo : ∀ i < k, S i ≤ L) (hup : ∀ i, k ≤ i → i < n → T ≤ S i)
    (hlt : L ≤ T) : within S n k (proj T - proj L) := by
  refine ⟨hk, ?_⟩
  intro i hi
  rw [Matrix.mul_sub]
  by_cases hik : i < k
  · rw [ite_eq_left hik, absorbs' ((hlo i hik).trans hlt), absorbs' (hlo i hik), sub_self]
  · have hu := hup i (le_of_not_gt hik) hi
    rw [ite_eq_right hik,absorbs hu,absorbs (hlt.trans hu)]

public theorem on_first (hs : Monotone S) : within S n 0 (proj (S 0)) := by
  refine ⟨Nat.zero_le _,fun i _ => ?_⟩
  rw [ite_eq_right (Nat.not_lt_zero _),absorbs (hs (Nat.zero_le _))]

public theorem on_last (hs : Monotone S) : within S n n (1-proj (S n)) := by
  refine ⟨le_rfl,fun i hi => ?_⟩
  rw [ite_eq_left hi, Matrix.mul_sub, Matrix.mul_one, absorbs' (hs hi.le), sub_self]

end Interlace

end
end TruthMines.Results.DistributedReadoutBarrier
