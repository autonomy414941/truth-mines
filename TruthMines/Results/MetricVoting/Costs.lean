module

public import TruthMines.Results.MetricVoting.Geometry
public import TruthMines.Results.MetricVoting.Ballots
import Mathlib.Tactic.NormNum

/-!
# Two possible geometries for the same observations

Social costs here are sums over ten voters, before perturbation. In one geometry
the pair of blocks costs 6 per candidate, all other blocks 16 and the tail 14.
In the other a particular tail candidate costs 10, all other tail candidates
20 and the five blocks 22.
-/

@[expose] public section

namespace TruthMines.MetricVoting

open Finset

variable {k n : ℕ}

def hidden (r i : Block) : Prop := i = r ∨ i = r + 1

instance (r i : Block) : Decidable (hidden r i) := by unfold hidden; infer_instance

def stop (r : Block) (v : Voter) : Block := max (slot r v r) (slot r v (r + 1))

private theorem stop_member : ∀ (r : Block) (v : Voter) (i : Block),
    (stop r v).val < (slot r v i).val → ¬ hidden r i := by decide +kernel

private theorem stop_free : ∀ (r : Block) (v : Voter) (i : Block),
    (stop r v).val < 2 → ¬ hidden r i → (stop r v).val < (slot r v i).val := by
  decide +kernel

def boundary (k n : ℕ) (r : Block) (v : Voter) : ℕ :=
  start k n (stop r v) + k - 1

private theorem boundary_head (r : Block) (v : Voter) (i : Block) (a : Fin k) :
    boundary k n r v < ballot k n r v (.inl (i,a)) ↔ (stop r v).val < (slot r v i).val := by
  unfold boundary
  simp only [ballot]
  rcases lt_trichotomy (stop r v).val (slot r v i).val with h | h | h
  · have := start_step (k := k) (n := n) _ _ h
    omega
  · rw [Fin.ext h]
    omega
  · have := start_step (k := k) (n := n) _ _ h
    omega

private theorem boundary_tail (hk : 0 < k) (r : Block) (v : Voter) (j : Fin n) :
    boundary k n r v < ballot k n r v (.inr j) ↔ (stop r v).val < 2 := by
  unfold boundary
  simp only [ballot]
  rcases lt_or_ge (stop r v).val 2 with h | h
  · have := before_tail (k := k) (n := n) _ h
    omega
  · have := after_tail (k := k) (n := n) _ h
    omega

def pairCut (n : ℕ) (hk : 0 < k) (r : Block) : Cut (ballot k n r) where
  charged v := decide (2 ≤ (stop r v).val)
  outside := fun
    | .inl (i,_) => decide (¬ hidden r i)
    | .inr _ => true
  last := boundary k n r
  after_out := by
    rintro v (⟨i,a⟩|j) h
    · exact decide_eq_true (stop_member r v i ((boundary_head _ _ _ _).mp h))
    · rfl
  free := by
    rintro v (⟨i,a⟩|j) h h'
    · apply (boundary_head _ _ _ _).mpr
      exact stop_free r v i (by simpa using h) (of_decide_eq_true h')
    · apply (boundary_tail hk _ _ _).mpr
      simpa using h

private theorem head_tally : ∀ r i : Block,
    (∑ v : Voter, ((if 2 ≤ (stop r v).val then 1 else 0) +
      (if (stop r v).val < (slot r v i).val then 2 else 0)) : ℕ) =
      if hidden r i then 6 else 16 := by decide +kernel

private theorem tail_tally : ∀ r : Block,
    (∑ v : Voter, ((if 2 ≤ (stop r v).val then 1 else 0) +
      (if (stop r v).val < 2 then 2 else 0)) : ℕ) = 14 := by decide +kernel

theorem pair_head (hk : 0 < k) (r i : Block) (a : Fin k) :
    (pairCut n hk r).sumCost (.inl (i,a)) = if hidden r i then 6 else 16 := by
  simp only [Cut.sumCost, Cut.base, pairCut, decide_eq_true_eq, boundary_head, head_tally]
  split <;> norm_num

theorem pair_tail (hk : 0 < k) (r : Block) (j : Fin n) :
    (pairCut n hk r).sumCost (.inr j) = 14 := by
  simp only [Cut.sumCost, Cut.base, pairCut, decide_eq_true_eq, boundary_tail hk, tail_tally]
  norm_num

def singleCut (k : ℕ) (r : Block) (j : Fin n) : Cut (ballot k n r) where
  charged _ := true
  outside c := decide (c ≠ .inr j)
  last v := ballot k n r v (.inr j)
  after_out := by
    intro v c h
    apply decide_eq_true
    rintro rfl
    exact (lt_irrefl _ h)
  free := by simp

private theorem single_cost (r : Block) (j : Fin n) (c : Candidate k n) :
    (singleCut k r j).sumCost c = 10 + 2 * (votes (ballot k n r) (.inr j) c : ℝ) := by
  have aux (v : Voter) : (singleCut k r j).base v c =
      1 + 2 * (if ballot k n r v (.inr j) < ballot k n r v c then 1 else 0) := by
    change 1 + (if ballot k n r v (.inr j) < ballot k n r v c then 2 else 0 : ℕ) = _
    split <;> simp
  simp only [Cut.sumCost, aux, sum_add_distrib, ← mul_sum, votes]
  have hc : (∑ _ : Voter, 1 : ℕ) = 10 := by decide +kernel
  rw [hc, Nat.cast_add, Nat.cast_mul]
  norm_num

theorem single_head (r : Block) (j : Fin n) (i : Block) (a : Fin k) :
    (singleCut k r j).sumCost (.inl (i,a)) = 22 := by
  rw [single_cost, tail_votes]
  norm_num

theorem single_tail (r : Block) (j t : Fin n) :
    (singleCut k r j).sumCost (.inr t) = 20 - if t = j then 10 else 0 := by
  rw [single_cost]
  by_cases h : t = j
  · subst t; norm_num [votes]
  · rw [tail_tie _ _ _ _ (Ne.symm h), ite_eq_right h]
    norm_num

end TruthMines.MetricVoting
