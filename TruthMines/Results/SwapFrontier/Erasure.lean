module

public import TruthMines.Results.SwapFrontier.Coupling

/-!
# An indistinguishable decision

Run a fresh process in both histories up to the first point where
it notices a difference. If there is such a point, at least one
fewer address differs. Otherwise it can copy the reference decision.
-/

@[expose] public section

namespace TruthMines.Results.SwapFrontier

open Finset Function

variable {n m k : ℕ} {S : Type}

namespace Protocol

variable {P : Protocol n m S} {i : Fin n} {u v : Fin n → ℕ} {w z : List (Fin n)}

def dist (P : Protocol n m S) (u v : Fin n → ℕ) (w z : List (Fin n)) :=
  distance (P.run u w).mem (P.run v z).mem

theorem compare_solo (same : (P.run u w).pc i = (P.run v z).pc i) (t : ℕ) :
    (P.run u (w ++ List.replicate t i)).pc i = (P.run v (z ++ List.replicate t i)).pc i ∨
    ∃ l, P.dist u v (w ++ List.replicate l i) (z ++ List.replicate l i) < P.dist u v w z := by
  induction t generalizing w z with
  | zero => exact .inl (by simpa)
  | succ t ih =>
    obtain ⟨le,eq|lt⟩ := P.coupled same
    · rw [List.replicate_succ,← List.singleton_append,← List.append_assoc,← List.append_assoc]
      rw [← P.append,← P.append] at eq le
      rcases ih eq with e|⟨l,h⟩
      · exact .inl e
      right
      refine ⟨l+1,?_⟩
      rw [List.replicate_succ,← List.singleton_append,← List.append_assoc,← List.append_assoc]
      exact h.trans_le le
    exact .inr ⟨1,by simpa [dist,append] using lt⟩

/-- Only constant-input solo progress and validity are needed on the
reference side. The other side may have an arbitrary preceding history. -/
def Uniform (P : Protocol n m S) (d : ℕ) : Prop :=
  ∀ z i, ∃ t, P.result (fun _ => d) (z ++ List.replicate t i) i = some d

variable {d : ℕ}

theorem force (ref : P.Uniform d) (B : Finset (Fin n))
    (same : ∀ i ∈ B, (P.run u w).pc i = (P.run (fun _ => d) z).pc i)
    (many : P.dist u (fun _ => d) w z < B.card) :
    ∃ (l : List (Fin n)) (i : Fin n), l.toFinset ⊆ B ∧ i ∈ l ∧
      P.result u (w ++ l) i = some d := by
  induction B using Finset.induction_on generalizing w z with
  | empty => simp at many
  | @insert i B absent ih =>
    obtain ⟨t,out⟩ := ref z i
    rcases compare_solo (same i (mem_insert_self ..)) t with eq|⟨j,drop⟩
    · have h : P.result u (w ++ List.replicate t i) i = some d := by
        unfold result; rw [eq]; exact out
      refine ⟨List.replicate t i ++ [i],i,?_,by simp,?_⟩
      · intro p hp
        simp only [List.mem_toFinset,List.mem_append,List.mem_replicate,List.mem_singleton] at hp
        have : p = i := hp.elim And.right id
        simp [this]
      rw [← List.append_assoc]
      exact persists h _
    have hs (p) (hp : p ∈ B) :
        (P.run u (w ++ List.replicate j i)).pc p =
          (P.run (fun _ => d) (z ++ List.replicate j i)).pc p := by
      have ne : p ≠ i := fun e => absent (e ▸ hp)
      have no : p ∉ List.replicate j i := fun h => ne (List.mem_replicate.mp h).2
      rw [untouched _ _ _ _ no,untouched _ _ _ _ no]
      exact same p (mem_insert_of_mem hp)
    rw [card_insert_of_notMem absent] at many
    obtain ⟨l,p,sub,hp,out⟩ := ih hs (by omega)
    refine ⟨List.replicate j i ++ l,p,?_,List.mem_append_right _ hp,?_⟩
    · intro q hq
      rcases List.mem_append.mp (List.mem_toFinset.mp hq) with h|h
      · exact mem_insert.mpr (.inl (List.mem_replicate.mp h).2)
      exact mem_insert_of_mem (sub (List.mem_toFinset.mpr h))
    rw [← List.append_assoc]
    exact out

end Protocol
end TruthMines.Results.SwapFrontier
