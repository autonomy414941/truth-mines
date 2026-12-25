module

public import TruthMines.Results.SwapFrontier.Erasure

/-!
# Necessity of n ≤ k(m+1)

This is the deterministic instance of Sean Ovens's lower bound
(Theorem 10 in arXiv:2305.06507v2). The violating execution uses
only the proposals 0 through k.
-/

@[expose] public section

namespace TruthMines.Results.SwapFrontier

open Finset Function

variable {n m k : ℕ} {S : Type}

namespace Protocol

variable {P : Protocol n m S}

/-- One participant for the first answer and at most m+1 more for
each additional answer. Each witness has actually been scheduled. -/
theorem many (uniform : ∀ d ≤ k, P.Uniform d) (r : ℕ) (rk : r ≤ k)
    (room : r * (m+1) < n) :
    ∃ (u : Fin n → ℕ) (w : List (Fin n)), (∀ i, u i ≤ r) ∧
      w.toFinset.card ≤ r * (m+1) + 1 ∧
      ∀ d ≤ r, ∃ i ∈ w, P.result u w i = some d := by
  induction r with
  | zero =>
    let i : Fin n := ⟨0,by simpa using room⟩
    obtain ⟨t,out⟩ := uniform 0 (Nat.zero_le _) [] i
    refine ⟨fun _ => 0,([] ++ List.replicate t i) ++ [i],fun _ => le_rfl,?_,?_⟩
    · simp only [Nat.zero_mul,Nat.zero_add]
      have sub : (([] ++ List.replicate t i) ++ [i]).toFinset ⊆ {i} := by
        intro j hj
        simp only [List.mem_toFinset,List.nil_append,List.mem_append,List.mem_replicate,
          List.mem_singleton] at hj
        exact mem_singleton.mpr (hj.elim And.right id)
      simpa using card_le_card sub
    intro d hd
    have e : d = 0 := by omega
    subst d
    exact ⟨i,by simp,persists out _⟩
  | succ r ih =>
    rw [Nat.succ_mul] at room ⊢
    obtain ⟨u,w,bdd,size,all⟩ := ih (by omega) (by omega)
    have spare : m+1 ≤ w.toFinsetᶜ.card := by
      rw [card_compl,Fintype.card_fin]; omega
    obtain ⟨B,sub,card⟩ := exists_subset_card_eq spare
    let v := fun i => if i ∈ w then u i else r+1
    have kept (i) (hi : i ∈ w) : u i = v i := by simp [v,hi]
    have same (i) (hi : i ∈ B) :
        (P.run v w).pc i = (P.run (fun _ => r+1) []).pc i := by
      have no : i ∉ w := fun hw => mem_compl.mp (sub hi) (List.mem_toFinset.mpr hw)
      rw [fresh _ _ no]
      simp [v,no,run,first]
    have far : P.dist v (fun _ => r+1) w [] < B.card := by
      rw [card]; exact Nat.lt_succ_of_le (distance_le _ _)
    obtain ⟨l,i,only,hi,out⟩ := force (uniform (r+1) rk) B same far
    refine ⟨v,w ++ l,?_,?_,?_⟩
    · intro j; unfold v; split
      · exact Nat.le_succ_of_le (bdd _)
      exact le_rfl
    · rw [List.toFinset_append]
      have := card_le_card only
      exact (card_union_le _ _).trans (by omega)
    intro d hd
    by_cases h : d = r+1
    · subst d
      exact ⟨i,List.mem_append_right _ hi,out⟩
    obtain ⟨j,hj,out'⟩ := all d (by omega)
    refine ⟨j,List.mem_append_left _ hj,persists ?_ _⟩
    unfold result at out' ⊢
    rw [← (P.copy kept).2 j (kept j hj)]
    exact out'

theorem lower (safe : P.Safe k) (live : P.ObstructionFree) : n ≤ k * (m+1) := by
  by_contra! room
  have uniform (d : ℕ) (_ : d ≤ k) : P.Uniform d := by
    intro z i
    obtain ⟨t,v,out⟩ := live (fun _ => d) z i
    obtain ⟨_,_,h⟩ := safe (fun _ => d) (z ++ List.replicate t i)
    obtain ⟨_,_,e⟩ := (h _ [] (List.append_nil _).symm i v out).2
    exact ⟨t,e.symm ▸ out⟩
  obtain ⟨u,w,_,_,all⟩ := many uniform k le_rfl room
  obtain ⟨V,size,h⟩ := safe u w
  have sub : range (k+1) ⊆ V := by
    intro d hd
    obtain ⟨i,_,out⟩ := all d (Nat.le_of_lt_succ (mem_range.mp hd))
    exact (h w [] (List.append_nil _).symm i d out).1
  have le := (card_le_card sub).trans size
  rw [card_range] at le
  omega

end Protocol
end TruthMines.Results.SwapFrontier
