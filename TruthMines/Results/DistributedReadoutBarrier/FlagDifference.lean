module
public import TruthMines.Results.DistributedReadoutBarrier.FlagPhases
public import TruthMines.Results.DistributedReadoutBarrier.FlagUnitary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Two interleaved flags. Each of the two half-steps costs one chord. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

namespace Interlace

variable {β : Type} [Fintype β] [DecidableEq β]


variable {S T : ℕ → ColSpace β} {n i : ℕ} {U V A B : Op β} {a b : ℂ}

omit [DecidableEq β] in
private theorem at_both (hu : acts U a B) (hv : acts V b B) :
    (U-V)ᴴ * (U-V) * B = (↑(‖a-b‖^2 : ℝ):ℂ) • B := adj_mul (sub_action hu hv)

public theorem flag_square (hs : Monotone S) (ht : Monotone T)
    (hl : ∀ j, S j ≤ T j) (hu : ∀ j, T j ≤ S (j+1)) (hn : 0 < n) :
    let D := phaseFlag S (n+1) (oddPhase n) - phaseFlag T n (evenPhase n)
    Dᴴ * D = (↑(chord n ^ 2):ℂ) • (proj (S n)-proj (S 0)) := by
  let U := phaseFlag S (n+1) (oddPhase n)
  let V := phaseFlag T n (evenPhase n)
  let H := (U-V)ᴴ * (U-V)
  let c : ℂ := ↑(chord n ^ 2)
  let K := c • (proj (S n)-proj (S 0))
  have outside (B : Op β) {a : ℂ} (hx : acts U a B) (hy : acts V a B) : H * B = 0 := by
    unfold H
    rw [at_both hx hy, sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),
      Complex.ofReal_zero,zero_smul]
  change H = K
  apply sum_steps (n := n) S
  · have hx : acts U (-1) (proj (S 0)) := by
      rw [← odd_begin n]
      exact evaluate (on_first hs) (odd_end n)
    have hy : acts V (-1) (proj (S 0)) := by
      rw [← even_begin n]
      apply evaluate _ (even_end hn)
      exact ⟨Nat.zero_le _,fun i _ => by
        rw [ite_eq_right (Nat.not_lt_zero _),absorbs ((hl 0).trans (ht (Nat.zero_le _)))]⟩
    unfold K
    rw [outside _ hx hy,Matrix.smul_mul,Matrix.sub_mul,absorbs (hs (Nat.zero_le n)),
      absorbs le_rfl,sub_self,smul_zero]
  · intro i hi
    have lo (j : ℕ) (hj : j < i+1) : S j ≤ S i := hs (by omega)
    have hA0 : within S (n+1) (i+1) (proj (T i) - proj (S i)) :=
      on_step (by omega) lo (fun j hj _ => (hu i).trans (hs hj)) (hl i)
    have hA1 : within T n i (proj (T i) - proj (S i)) :=
      on_step hi.le (fun j hj => (hu j).trans (hs hj)) (fun j hj _ => ht hj) (hl i)
    have hB0 : within S (n+1) (i+1) (proj (S (i+1)) - proj (T i)) :=
      on_step (by omega) (fun j hj => (lo j hj).trans (hl i))
        (fun j hj _ => hs hj) (hu i)
    have hB1 : within T n (i+1) (proj (S (i+1)) - proj (T i)) :=
      on_step hi (fun j hj => ht (by omega))
        (fun j hj _ => (hl _).trans (ht hj)) (hu i)
    have hA := at_both (evaluate hA0 (odd_end n)) (evaluate hA1 (even_end hn))
    have hB := at_both (evaluate hB0 (odd_end n)) (evaluate hB1 (even_end hn))
    rw [chord_left hi] at hA
    rw [chord_right hi] at hB
    have hl' := congrArg₂ (·+·) hB hA
    rw [← Matrix.mul_add, ← smul_add,sub_add_sub_cancel] at hl'
    unfold K
    unfold H U V
    rw [hl',Matrix.smul_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
      absorbs (hs hi), absorbs (hs hi.le), absorbs' (hs (Nat.zero_le (i+1))),
      absorbs' (hs (Nat.zero_le i)),sub_self,sub_zero]
  · have hx : acts U 1 (1 - proj (S n)) := by
      have h : within S (n+1) (n+1) (1 - proj (S n)) :=
        ⟨le_rfl, fun i hi => by
          rw [ite_eq_left hi,Matrix.mul_sub,Matrix.mul_one,absorbs' (hs (by omega)),sub_self]⟩
      simpa only [odd_end] using evaluate h (odd_end n)
    have hy : acts V 1 (1 - proj (S n)) := by
      have h : within T n n (1 - proj (S n)) :=
        ⟨le_rfl, fun i hi => by
          rw [ite_eq_left hi,Matrix.mul_sub,Matrix.mul_one,
            absorbs' ((hu i).trans (hs hi)),sub_self]⟩
      simpa only [even_end hn] using evaluate h (even_end hn)
    unfold K
    rw [outside _ hx hy,Matrix.smul_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
      Matrix.mul_one,Matrix.mul_one,absorbs le_rfl,absorbs' (hs (Nat.zero_le _)),
      sub_self,sub_self,sub_zero,smul_zero]

end Interlace

end
end TruthMines.Results.DistributedReadoutBarrier
