module

public import TruthMines.Results.MetricVoting.GroupScores.Groups
import Mathlib.Tactic.Linarith

/-!
# Uncrossing and the order of the groups

The two extreme ranks in the score are separable. The occupancy term is
modular. These two facts suffice for supermodularity on intersecting groups.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MetricVoting.GroupScores

open Finset
open scoped Classical
variable {C : Type} [Fintype C] {S T : Finset C} {P : C → ℕ} {f : Tables}

omit [Fintype C] in
theorem initial_chain (hP : Function.Injective P) (hS : Initial P S)
    (hT : Initial P T) : S ⊆ T ∨ T ⊆ S := by
  by_cases h : S ⊆ T
  · exact Or.inl h
  obtain ⟨i, hi, hi'⟩ := not_subset.mp h
  refine Or.inr fun j hj => ?_
  rcases lt_trichotomy (P i) (P j) with he | he | he
  · exact hS i hi j he
  · rwa [← hP he]
  · exact (hi' (hT j hj i he)).elim

theorem above_chain (hP : Function.Injective P) :
    above P S ⊆ above P T ∨ above P T ⊆ above P S := by
  rcases initial_chain hP (above_compl_initial (S := T)) (above_compl_initial (S := S))
    with h | h
  · exact Or.inl (compl_le_compl_iff_le.mp h)
  · exact Or.inr (compl_le_compl_iff_le.mp h)

theorem one_leader (hP : Function.Injective P) (p : Lottery C) (h : Disjoint S T)
    (hs : right p.prob P S < 1) : right p.prob P T = 1 := by
  have ht : above P T = ∅ := by
    rcases above_chain (S := S) (T := T) hP with hst | hst
    · have he : above P S = ∅ := disjoint_self.mp (h.mono above_subset
        (hst.trans above_subset))
      simp [right, he, mass] at hs
    · exact disjoint_self.mp (h.mono (hst.trans above_subset) above_subset)
  simp [right, ht, mass]

private theorem left_ordered (hf : f.Checks) (p : Lottery C)
    (h : below P S ⊆ below P T) :
    f.A (left p.prob P S) + f.A (left p.prob P T) ≤
      f.A (left p.prob P (S ∪ T)) + f.A (left p.prob P (S ∩ T)) := by
  apply add_le_add <;> apply hf.monoA <;> apply mass_mono p.nonneg
  · intro j hj
    exact mem_below.mpr fun i hi => (mem_union.mp hi).elim
      (mem_below.mp hj i) (mem_below.mp (h hj) i)
  · intro j hj
    exact mem_below.mpr fun i hi => mem_below.mp hj i (mem_inter.mp hi).2

private theorem right_ordered (hf : f.Checks) (p : Lottery C)
    (h : above P S ⊆ above P T) :
    f.T (right p.prob P (S ∪ T)) + f.T (right p.prob P (S ∩ T)) ≤
      f.T (right p.prob P T) + f.T (right p.prob P S) := by
  apply add_le_add <;> apply hf.monoT <;> apply sub_le_sub_left <;>
    apply mass_mono p.nonneg
  · intro j hj
    exact mem_above.mpr fun i hi => mem_above.mp hj i (fun hi' => hi (mem_union_right _ hi'))
  · intro j hj
    refine mem_above.mpr fun i hi => ?_
    by_cases his : i ∈ S
    · exact mem_above.mp (h hj) i (fun hit => hi (mem_inter.mpr ⟨his, hit⟩))
    · exact mem_above.mp hj i his

theorem score_supermodular (hf : f.Checks) (p : Lottery C) (hP : Function.Injective P)
    (S T : Finset C) :
    f.score p.prob P S + f.score p.prob P T ≤
      f.score p.prob P (S ∪ T) + f.score p.prob P (S ∩ T) := by
  have hleft : f.A (left p.prob P S) + f.A (left p.prob P T) ≤
      f.A (left p.prob P (S ∪ T)) + f.A (left p.prob P (S ∩ T)) := by
    rcases initial_chain hP (below_initial (S := S)) (below_initial (S := T)) with h | h
    · exact left_ordered hf p h
    · rw [add_comm, union_comm, inter_comm]
      exact left_ordered hf p h
  have hright : f.T (right p.prob P (S ∪ T)) + f.T (right p.prob P (S ∩ T)) ≤
      f.T (right p.prob P T) + f.T (right p.prob P S) := by
    rcases above_chain (S := S) (T := T) hP with h | h
    · exact right_ordered hf p h
    · rw [union_comm, inter_comm, add_comm (f.T (right p.prob P T))]
      exact right_ordered hf p h
  have hv : value f.Q p.prob P (S ∪ T) + value f.Q p.prob P (S ∩ T) =
      value f.Q p.prob P S + value f.Q p.prob P T := sum_union_inter
  unfold Tables.score
  linarith

/-- Order distinguished groups by the ballot position of their worst member. -/
def keyOf (P : C → ℕ) (S : Finset C) : ℕ := S.sup P

omit [Fintype C] in
theorem key_inj {D : Finset (Finset C)} (hP : Function.Injective P)
    (hne : ∀ S ∈ D, S.Nonempty) (hd : (D : Set (Finset C)).PairwiseDisjoint id) :
    Set.InjOn (keyOf P) D := by
  intro S hs T ht he
  obtain ⟨i, hi, hi'⟩ := exists_mem_eq_sup S (hne S hs) P
  obtain ⟨j, hj, hj'⟩ := exists_mem_eq_sup T (hne T ht) P
  have hij := hP (hi'.symm.trans (he.trans hj'))
  exact by_contra fun hst => disjoint_left.mp (hd hs ht hst) hi (hij.symm ▸ hj)

theorem key_order (p : Lottery C) (hs : S.Nonempty) (h : keyOf P T ≤ keyOf P S) :
    left p.prob P S ≤ left p.prob P T := by
  obtain ⟨i, hi, hi'⟩ := exists_mem_eq_sup S hs P
  apply mass_mono p.nonneg
  intro j hj
  apply mem_below.mpr
  intro k hk
  exact lt_of_le_of_lt (le_sup (s := T) (f := P) hk)
    (lt_of_le_of_lt h (hi'.trans_lt (mem_below.mp hj i hi)))

end TruthMines.MetricVoting.GroupScores
