module

public import TruthMines.Results.MetricVoting.ThreeTypes.Weights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Column bounds

Replace each second term by the full mass at the corresponding slot.
For the prefix bound retain one particular ballot of one pair exactly.
-/

@[expose] public section

noncomputable section

namespace TruthMines.MetricVoting.ThreeTypes.Weights

open Finset Prefix
open scoped Classical

variable {C : Type} [Fintype C] {B : Ballots C} (W : Weights B)
  {a : Vec}

def received (v d : I) (j : C) : ℝ :=
  ∑ i : B.Tail, W.z d i * mark (B.reaches v d i j)

def beforeMass (v : I) (j : C) : ℝ :=
  ∑ i : B.Tail, W.u i * mark (B.P v i < B.P v j)

def unused (v d : I) (j : C) : ℝ :=
  W.b d * mark (past (B.slot j) v d) - W.received v d j

theorem unused_nn (v d : I) (j : C) : 0 ≤ W.unused v d j := by
  apply sub_nonneg.mpr
  unfold b mass
  rw [sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (mark_mono B.reached_past) (W.zn d i)

private theorem transpose_sum {T : Type} [Fintype T] (t : T → ℝ) (a : Vec)
    (r : T → I → ℝ) :
    (∑ i, t i * ∑ v, a v * r i v) = ∑ v, a v * ∑ i, t i * r i v := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem anchored (a : Vec) (j : C) :
    (∑ d, ∑ i : B.Tail, W.z d i * B.second a d i j) =
      ∑ v, a v * ∑ d, W.received v d j := by
  unfold Ballots.second
  simp only [transpose_sum]
  rw [sum_comm]
  simp only [← mul_sum,received]

theorem account (a : Vec) (j : C) :
    W.raw a j + (∑ v, a v * ∑ d, W.unused v d j) =
      (∑ v, a v * W.beforeMass v j) + income a W.x W.h W.b (B.slot j) := by
  unfold raw
  rw [W.anchored]
  unfold Ballots.single Ballots.pair
  rw [transpose_sum W.x a (fun i v => mark (B.P v (B.X i) < B.P v j)),
    transpose_sum W.h a (fun d v => mark (v ≠ d ∧ outPair (B.slot j) d)),
    transpose_sum W.u a (fun i v => mark (B.P v i < B.P v j))]
  simp only [unused,beforeMass,income,Ballots.slot,decide_eq_true_eq,
    sum_sub_distrib,sum_add_distrib,mul_add,mul_sub]
  ring

theorem coarse (ha : ∀ i, 0 ≤ a i) (j : C) :
    W.raw a j ≤ (∑ v, a v * W.beforeMass v j) + income a W.x W.h W.b (B.slot j) := by
  rw [← W.account]
  exact le_add_of_nonneg_right
    (sum_nonneg fun v _ => mul_nonneg (ha v) (sum_nonneg fun d _ => W.unused_nn v d j))

theorem leader_bound (ha : ∀ i, 0 ≤ a i) (i : I) :
    W.raw a (B.X i) ≤ leader B.order a W.x W.h W.b (group B.σ W.u) i := by
  have eq (v : I) : W.beforeMass v (B.X i) =
      weight (group B.σ W.u) (fun s => s v i = false) := by
    rw [weight_group]
    exact sum_congr rfl fun j _ => by rw [B.before_leader]
  simpa only [eq,B.place_eq,leader,add_comm] using W.coarse ha (B.X i)

theorem tail_bound (ha : ∀ i, 0 ≤ a i) (j : B.Tail) :
    W.raw a j ≤ ranks a B.tailOrder W.u j + income a W.x W.h W.b (B.σ j) :=
  W.coarse ha j

theorem exact_term (ha : ∀ i, 0 ≤ a i) (v d : I) (j : B.Tail) :
    W.raw a j ≤ ranks a B.tailOrder W.u j +
      (income a W.x W.h W.b (B.σ j) +
      a v * incoming (W.z d) (fun i k : B.Tail => B.reaches v d i k) j -
      a v * W.b d * mark (past (B.σ j) v d)) := by
  have h : a v * W.unused v d j ≤ ∑ t, a t * ∑ s, W.unused t s j := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (single_le_sum (f:=fun s => W.unused v s j) (fun s _ => W.unused_nn v s j)
        (mem_univ d)) (ha v)) ?_
    exact single_le_sum (f:=fun t => a t * ∑ s, W.unused t s j)
      (fun t _ => mul_nonneg (ha t) (sum_nonneg fun s _ => W.unused_nn t s j)) (mem_univ v)
  change W.raw a j ≤ (∑ t, a t * W.beforeMass t j) +
    (income a W.x W.h W.b (B.slot j) + a v * W.received v d j -
      a v * W.b d * mark (past (B.slot j) v d))
  change a v * (W.b d * mark (past (B.slot j) v d) - W.received v d j) ≤ _ at h
  linarith only [h,W.account a j]

end TruthMines.MetricVoting.ThreeTypes.Weights

end
