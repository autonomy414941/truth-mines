module

public import TruthMines.Results.OneSwap.Algorithm

/-!
# Validity and solo termination
-/

@[expose] public section

namespace TruthMines.Results.OneSwap

variable {input : Input} {w : List Name} {c : Config} {i : Name}

def Proposed (input : Input) (w : List Name) (d : ℕ) : Prop := ∃ j ∈ w, input j = d

theorem Proposed.more {d : ℕ} (h : Proposed input w d) (i : Name) :
    Proposed input (w ++ [i]) d := by
  obtain ⟨j,hj,e⟩ := h
  exact ⟨j,by simp [hj],e⟩

def Valid (input : Input) (w : List Name) (c : Config) : Prop :=
  (∀ i, 0 < (c.pc i).token.rank ∧
    (((c.pc i).done = false ∧ input i = (c.pc i).token.val) ∨
      Proposed input w (c.pc i).token.val)) ∧
    (0 < c.mem.token.rank → Proposed input w c.mem.token.val)

theorem Valid.more (h : Valid input w c) (i : Name) : Valid input (w ++ [i]) c := by
  exact ⟨fun j => ⟨(h.1 j).1,(h.1 j).2.imp_right (fun g => g.more i)⟩,
    fun p => (h.2 p).more i⟩

theorem Valid.step (h : Valid input w c) (i : Name) : Valid input (w ++ [i]) (c.step i) := by
  unfold Config.step
  split
  · exact h.more i
  have v : Proposed input (w ++ [i]) (c.pc i).token.val := by
    rcases (h.1 i).2 with ⟨_,e⟩ | he
    · exact ⟨i,by simp,e⟩
    exact he.more i
  refine ⟨fun j => ?_,fun _ => v⟩
  by_cases e : j = i
  · subst j
    rw [Config.fire_self]
    refine ⟨Nat.succ_pos _,.inr ?_⟩
    simp only [Local.next,Token.bump]
    split
    · rename_i ge
      exact (h.2 ((h.1 i).1.trans_le ge)).more i
    exact v
  rw [Config.fire_other c e]
  exact (h.more i).1 j

theorem valid (input : Input) (w : List Name) : Valid input w (play input w) := by
  induction w using List.reverseRecOn with
  | nil =>
    exact ⟨fun _ => ⟨Nat.zero_lt_one,.inl ⟨rfl,rfl⟩⟩,fun h => (Nat.lt_irrefl 0 h).elim⟩
  | append_singleton w i ih => rw [play_append]; exact ih.step i

theorem Config.act (h : ¬(c.pc i).done = true) : c.step i = c.fire i := by
  simp [Config.step,h]

theorem Config.three (c : Config) (i : Name) :
    ((((c.step i).step i).step i).pc i).done = true := by
  by_cases h : (c.pc i).done = true
  · simp [Config.step,h]
  rw [Config.act h]
  by_cases h₁ : ((c.fire i).pc i).done = true
  · simp only [Config.step,h₁,ite_true]
  rw [Config.act h₁]
  by_cases h₂ : (((c.fire i).fire i).pc i).done = true
  · simp only [Config.step,h₂,ite_true]
  rw [Config.step,ite_eq_right h₂]
  simp [Local.next,Local.send]

theorem three_steps : algorithm.ThreeSteps := by
  intro input w i
  refine ⟨_,result_iff.mpr ⟨?_,rfl⟩⟩
  rw [show w ++ [i,i,i] = ((w ++ [i]) ++ [i]) ++ [i] by simp]
  rw [play_append,play_append,play_append]
  exact (play input w).three i

end TruthMines.Results.OneSwap
