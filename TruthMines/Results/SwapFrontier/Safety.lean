module

public import TruthMines.Results.SwapFrontier.Count

/-!
# Participation and agreement on every prefix

The initial slot has rank zero. A process copies an old slot only
on seeing a strictly higher rank, so the dummy value is harmless.
-/

@[expose] public section

namespace TruthMines.Results.SwapFrontier

open Finset Function

variable {n m k : ℕ} {S : Type}

def Seen (u : Fin n → ℕ) (w : List (Fin n)) (v : ℕ) := ∃ i ∈ w, u i = v

structure Valid (u : Fin n → ℕ) (w : List (Fin n)) (c : Config n m) : Prop where
  mem : ∀ a, 0 < (c.mem a).rank → Seen u w (c.mem a).val
  pc : ∀ i, (c.pc i = start (u i)) ∨ Seen u w (c.pc i).tok.val

variable {u : Fin n → ℕ} {w : List (Fin n)} {c : Config n m} {i : Fin n} {v : ℕ}

theorem Seen.more (h : Seen u w v) (i : Fin n) : Seen u (w ++ [i]) v := by
  obtain ⟨j,hj,e⟩ := h
  exact ⟨j,List.mem_append_left _ hj,e⟩

theorem Valid.step (h : Valid u w c) (reg : Regular c) (hm : 0 < m) (i : Fin n) :
    Valid u (w ++ [i]) (c.step hm i) := by
  have old (j : Fin n) : c.pc j = start (u j) ∨ Seen u (w ++ [i]) (c.pc j).tok.val :=
    (h.pc j).imp_right (fun hs => hs.more i)
  have curr : Seen u (w ++ [i]) (c.pc i).tok.val := by
    rcases old i with e|hs
    · exact ⟨i,by simp,by rw [e]; rfl⟩
    exact hs
  unfold Config.step
  split
  · constructor
    · intro a
      simp only [Config.fire,update_apply]
      split
      · exact fun _ => curr
      exact fun ha => (h.mem a ha).more i
    intro j
    by_cases e : j = i
    · subst j
      right
      rw [Config.self]
      unfold advance
      split
      next lt => exact (h.mem _ ((reg.pc i).1.trans_lt lt)).more i
      exact curr
    rw [Config.other _ _ e]
    exact old j
  exact ⟨fun a ha => (h.mem a ha).more i,old⟩

theorem valid (hm : 0 < m) (u : Fin n → ℕ) (w : List (Fin n)) :
    Valid u w (play hm u w) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨fun _ h => (lt_irrefl _ h).elim,fun _ => .inl rfl⟩
  | append_singleton w i ih => rw [play_append]; exact ih.step (regular hm u w) hm i

theorem participation {hm : 0 < m} (h : (algorithm n hm).result u w i = some v) :
    Seen u w v := by
  obtain ⟨ge,rfl⟩ := result_iff.mp h
  rcases (valid hm u w).pc i with e|seen
  · rw [e] at ge
    exact ((limit_pos n).not_ge ge).elim
  exact seen

theorem safe (hm : 0 < m) (space : n ≤ k * (m+1)) :
    (algorithm n hm).Safe k := by
  intro u w
  refine ⟨returns (play hm u w),?_,?_⟩
  · have le := count hm u w
    by_contra! h
    have := Nat.mul_le_mul_right (m+1) h
    rw [Nat.succ_mul] at this
    rw [Nat.mul_comm] at le
    omega
  intro a b eq i d h
  subst w
  exact ⟨return_mem (Protocol.persists h b),participation h⟩

end TruthMines.Results.SwapFrontier
