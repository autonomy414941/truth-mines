module

public import TruthMines.Results.SwapFrontier.Bounds

/-!
# Paying for all possible decisions

For a fixed finite set V of proposals, keep an upper bound b(v) on
the rank of every copy of v. The cost of the sum of b on V, multiplied
by m+1, can be covered by the total ranks and the allowance already
spent. An exchange costs nothing. At a win only the winning estimate
needs a larger bound.
-/

@[expose] public section

namespace TruthMines.Results.SwapFrontier

open Finset Function

variable {n m k : ℕ} {S : Type}

def weight (x : Local) := x.tok.rank - x.fuel

def assets (c : Config n m) : ℚ :=
  (∑ a, (c.mem a).rank) + (∑ i, weight (c.pc i)) + n

structure Covers (c : Config n m) (V : Finset ℕ) (b : ℕ → ℚ) : Prop where
  mem : ∀ a, (c.mem a).rank ≤ b (c.mem a).val
  pc : ∀ i, (c.pc i).tok.rank ≤ b (c.pc i).tok.val
  paid : ((m : ℚ)+1) * (∑ v ∈ V, b v) ≤ assets c

variable {c : Config n m} {V : Finset ℕ} {b : ℕ → ℚ} {hm : 0 < m} {i : Fin n}

theorem assets_fire (hm : 0 < m) (c : Config n m) (i : Fin n) :
    assets (c.fire hm i) = assets c + (c.pc i).tok.rank -
      (c.mem (addr hm (c.pc i).tick)).rank +
      weight (advance n m (c.pc i) (c.mem (addr hm (c.pc i).tick))) - weight (c.pc i) := by
  unfold assets Config.fire
  dsimp only
  rw [sum_replace c.mem Token.rank,sum_replace c.pc weight]
  ring

theorem Covers.fire (h : Covers c V b) (reg : Regular c) (hm : 0 < m)
    (run : (c.pc i).tok.rank < limit n) : ∃ f, Covers (c.fire hm i) V f := by
  let x := c.pc i
  let a := addr hm x.tick
  let y := c.mem a
  have cost : assets (c.fire hm i) =
      assets c + x.tok.rank - y.rank + weight (advance n m x y) - weight x :=
    assets_fire hm c i
  have bank {f : ℕ → ℚ} (inc : ∀ v, b v ≤ f v) (j : Fin m) :
      ((c.fire hm i).mem j).rank ≤ f ((c.fire hm i).mem j).val := by
    refine le_trans ?_ (inc _)
    simp only [Config.fire,update_apply]
    split
    · exact h.pc i
    exact h.mem j
  have pcs {f : ℕ → ℚ} (inc : ∀ v, b v ≤ f v)
      (here : (advance n m x y).tok.rank ≤ f (advance n m x y).tok.val)
      (j : Fin n) : ((c.fire hm i).pc j).tok.rank ≤ f ((c.fire hm i).pc j).tok.val := by
    by_cases e : j = i
    · subst j; rw [Config.self]; exact here
    rw [Config.other _ _ e]
    exact (h.pc j).trans (inc _)
  by_cases lt : x.tok.rank < y.rank
  · refine ⟨b,bank (fun _ => le_rfl),pcs (fun _ => le_rfl) ?_,?_⟩
    · rw [advance,ite_eq_left lt]; exact h.mem a
    rw [cost,advance,ite_eq_left lt]
    simp only [weight]
    linarith [h.paid]
  let d := boost n m x y - x.tok.rank
  have pos : 0 < d := sub_pos.mpr (boost_gt hm run (reg.fuel i) (le_of_not_gt lt))
  let f (v : ℕ) := b v + if v = x.tok.val then d else 0
  have inc (v) : b v ≤ f v := by
    unfold f
    split <;> linarith
  refine ⟨f,bank inc,pcs inc ?_,?_⟩
  · rw [advance,ite_eq_right lt]
    simp only [f,ite_true,d]
    have hb : x.tok.rank ≤ b x.tok.val := h.pc i
    linarith
  have delta : (∑ v ∈ V, f v) ≤ (∑ v ∈ V, b v) + d := by
    simp only [f,sum_add_distrib,sum_ite_eq']
    split <;> linarith
  have posm : (0 : ℚ) < m := by exact_mod_cast hm
  have le := mul_le_mul_of_nonneg_left delta (by linarith : 0 ≤ (m : ℚ)+1)
  unfold d at le
  rw [cost,advance,ite_eq_right lt]
  simp only [weight]
  linarith [h.paid,boost_cost hm n x y]

theorem budget (hm : 0 < m) (u : Fin n → ℕ) (w : List (Fin n)) (V : Finset ℕ) :
    ∃ b, Covers (play hm u w) V b := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ => 0,fun _ => le_rfl,fun _ => le_rfl,?_⟩
    simp [assets,play,Config.initial,blank,start,weight]
  | append_singleton w i ih =>
    rw [play_append,Config.step]
    split
    next run =>
      obtain ⟨b,h⟩ := ih
      exact h.fire (regular hm u w) hm run
    exact ih

end TruthMines.Results.SwapFrontier
