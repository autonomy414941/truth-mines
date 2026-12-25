module

public import TruthMines.Results.OddPeriodReset.Cost

@[expose] public section

/-!
# The cost of reaching a useful direction

The three positions 0, v, -v are called the axis of v. The extra charge
counts live points off this axis. Changing the axis can save at most
two units since only two new nonzero positions become available.
-/

open Finset Function TruthMines.Core.Automata

namespace TruthMines.Results.OddPeriodReset

variable {d k : ℕ} [NeZero d]

def far (v x : Posn d) : ℕ := if x = 0 ∨ x = v ∨ x = -v then 0 else 1

def extra (k : ℕ) (w : List Bool) (v : Posn d) :=
  ∑ x : Posn d, far v (loc (point k w x))

lemma change_axis (k : ℕ) (w : List Bool) (u v : Posn d) :
    extra k w u ≤ extra k w v + 2 := by
  have hh (x : Posn d) : far u (loc (point k w x)) ≤ far v (loc (point k w x)) +
      (if point k w x ≠ sink d k ∧ loc (point k w x) = v then 1 else 0) +
      (if point k w x ≠ sink d k ∧ loc (point k w x) = -v then 1 else 0) := by
    by_cases hx : point k w x = sink d k
    · simp [hx,far]
    simp only [far,hx,ne_eq,not_false_eq_true,true_and]
    split_ifs <;> first | omega | tauto
  have hs := sum_le_sum (s := univ) (fun x _ => hh x)
  rw [sum_add_distrib,sum_add_distrib] at hs
  unfold extra
  have hp := capacity k w injective_id v
  have hn := capacity k w injective_id (-v)
  simp only [id_eq] at hp hn
  omega

lemma initial_extra (k : ℕ) (v : Posn d) :
    3^d ≤ extra k [] v + 3 := by
  have hh (x : Posn d) : 1 ≤ far v x + (if x = 0 then 1 else 0) +
      (if x = v then 1 else 0) + (if x = -v then 1 else 0) := by
    unfold far
    split_ifs <;> first | omega | tauto
  have hs := sum_le_sum (s := univ) (fun x _ => hh x)
  simpa [sum_add_distrib,positions_card,extra,point,add_assoc] using hs

omit [NeZero d] in
private lemma neg_double (v : Posn d) : -v-v = v := by
  funext i
  exact (by decide : ∀ a : ZMod 3, -a-a = a) _

lemma extra_add (d k : ℕ) [NeZero d] (w : List Bool) :
    extra k w (unitVec d) = extra k (w++[true]) (unitVec d) := by
  apply sum_congr rfl
  intro x _
  rw [point_step]
  by_cases hx : point k w x = sink d k
  · rw [hx,sink_step]
  rw [slot_step hx]
  have hh (z u : Posn d) : far u z = far u (z+u) := by
    have h : z+u = -u ↔ z = u := by rw [← eq_sub_iff_add_eq,neg_double]
    simp only [far,h,add_eq_zero_iff_eq_neg,add_eq_right,or_comm,or_left_comm,or_assoc]
  exact hh _ _

lemma extra_rotate (k : ℕ) (w : List Bool) (v : Posn d) :
    extra k w v = extra k (w++[false]) (rotate v) := by
  apply sum_congr rfl
  intro x _
  rw [point_step]
  by_cases hx : point k w x = sink d k
  · simp [hx,far]
  rw [slot_step hx]
  have hh (z : Posn d) : far v z = far (rotate v) (rotate z) := by
    change _ = if rotate z = rotate 0 ∨ rotate z = rotate v ∨ rotate z = rotate (-v)
      then 0 else 1
    simp only [far,rotate_inj.eq_iff]
  exact hh _

end TruthMines.Results.OddPeriodReset
