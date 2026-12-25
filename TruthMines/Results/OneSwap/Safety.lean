module

public import TruthMines.Results.OneSwap.Basics
public import TruthMines.Results.OneSwap.Invariant

/-!
# At most two distinct decisions

If three different values had been returned, mark their processes and
leave the slot unmarked. There would be no live private marks left,
contradicting the rank invariant.
-/

@[expose] public section

namespace TruthMines.Results.OneSwap

def outputs (c : Config) : Finset ℕ :=
  (Finset.univ.filter fun i => (c.pc i).done = true).image fun i => (c.pc i).token.val

variable {c : Config} {i j k : Name} {d : ℕ}

theorem mem_outputs : d ∈ outputs c ↔
    ∃ i, (c.pc i).done = true ∧ (c.pc i).token.val = d := by
  simp [outputs]

theorem Inv.agreement (h : Inv c) : (outputs c).card ≤ 2 := by
  by_contra! diff
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := Finset.two_lt_card.mp diff
  obtain ⟨i,hi,ex⟩ := mem_outputs.mp hx
  obtain ⟨j,hj,ey⟩ := mem_outputs.mp hy
  obtain ⟨k,hk,ez⟩ := mem_outputs.mp hz
  have ij : i ≠ j := by rintro rfl; exact xy (ex.symm.trans ey)
  have ik : i ≠ k := by rintro rfl; exact xz (ex.symm.trans ez)
  have jk : j ≠ k := by rintro rfl; exact yz (ey.symm.trans ez)
  let s : Finset Name := {i,j,k}
  let p : Marks := fun l => decide (l ∈ s)
  have hv : total values c p = x ::ₘ y ::ₘ ({z} : Ranks) := by
    simp only [total,values,p,decide_eq_true_eq]
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    simp [s,ij,ik,jk,ex,ey,ez]
    exact Multiset.cons_swap _ _ _
  have no : total live c p = 0 := by
    apply Finset.sum_eq_zero
    intro l _
    by_cases inS : l ∈ s
    · simp [s] at inS
      rcases inS with rfl|rfl|rfl <;> simp [live,hi,hj,hk]
    simp [live,p,inS]
  have chosen : Pick (total values c p) c.mem false := by
    rw [hv]
    simp [Pick,Distinct,Multiset.nodup_cons,xy,xz,yz]
  exact (h p false chosen).nonempty no

theorem safe : algorithm.Safe 2 := by
  intro input w
  obtain ⟨_,h⟩ := reachable input w
  refine ⟨outputs (play input w),h.invariant.agreement,?_⟩
  rintro u v rfl i d hd
  refine ⟨mem_outputs.mpr ⟨i,result_iff.mp (Protocol.persists hd v)⟩,?_⟩
  obtain ⟨done,rfl⟩ := result_iff.mp hd
  rcases ((valid input u).1 i).2 with ⟨hf,_⟩|h
  · rw [done] at hf; contradiction
  exact h

end TruthMines.Results.OneSwap
