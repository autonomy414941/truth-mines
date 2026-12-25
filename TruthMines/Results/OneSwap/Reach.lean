module

public import TruthMines.Results.OneSwap.Transfer

/-!
# Consecutive swaps

Count actual swaps, omitting later turns of already terminated
processes. In this history, the sender of the slot is exactly the
last actor. A return therefore has two immediate predecessors by
the same process. Identify the ranks and values at the end of the run.
-/

@[expose] public section

namespace TruthMines.Results.OneSwap

inductive Reach : ℕ → Config → Prop
  | start (input : Input) : Reach 0 (Config.initial input)
  | step {n c} (i : Name) (h : Reach n c) (active : (c.pc i).done = false) :
      Reach (n+1) (c.fire i)

variable {n : ℕ} {c : Config} {i : Name}

theorem reachable (input : Input) (w : List Name) : ∃ n, Reach n (play input w) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨0,.start input⟩
  | append_singleton w i ih =>
    obtain ⟨n,h⟩ := ih
    rw [play_append, Config.step]
    split
    · exact ⟨n,h⟩
    exact ⟨n+1,.step i h (Bool.eq_false_iff.mpr ‹¬ _›)⟩

theorem Reach.positive (h : Reach n c) (i : Name) : 0 < (c.pc i).token.rank := by
  induction h with
  | start => exact Nat.zero_lt_one
  | step j _ _ ih =>
    by_cases e : i = j
    · subst j; rw [Config.fire_self]; exact Nat.succ_pos _
    rwa [Config.fire_other _ e]

theorem Reach.before (h : Reach n c) (hs : c.mem.sender = i.val+1) :
    ∃ t d, t < n ∧ Reach t d ∧ (d.pc i).done = false ∧ c = d.fire i := by
  cases h with
  | start => contradiction
  | @step t d j g a =>
    have e : j = i := Fin.ext (Nat.succ.inj hs)
    subst j
    exact ⟨t,d,Nat.lt_succ_self _,g,a,rfl⟩

theorem Reach.two_before (h : Reach n c) (hd : ((c.fire i).pc i).done = true) :
    ∃ t d, t < n ∧ Reach t d ∧ (d.pc i).done = false ∧ c = (d.fire i).fire i := by
  simp [Local.next] at hd
  obtain ⟨u,e,lt,g,_,rfl⟩ := h.before hd.2
  have he : e.mem.sender = i.val+1 := by simpa [Local.next] using hd.1
  obtain ⟨t,d,lt',f,a,rfl⟩ := g.before he
  exact ⟨t,d,lt'.trans lt,f,a,rfl⟩

theorem Token.again (x y : Token) :
    ((x.bump y).bump x).rank = max x.rank y.rank + 2 ∧
    ((x.bump y).bump x).val = (x.bump y).val := by
  have e : x.rank < (x.bump y).rank := Nat.lt_succ_of_le (le_max_left _ _)
  have f : (x.bump y).rank = max x.rank y.rank + 1 := rfl
  change max (x.bump y).rank x.rank + 1 = _ ∧
    (if (x.bump y).rank ≤ x.rank then x.val else (x.bump y).val) = _
  rw [max_eq_left e.le,ite_eq_right e.not_ge,f]
  exact ⟨rfl,rfl⟩

theorem Config.last (c : Config) (i : Name) :
    let x := (c.pc i).token
    let y := c.mem.token
    let e := ((c.fire i).fire i).fire i
    (e.pc i).token.val = (x.bump y).val ∧ e.mem.token.val = (e.pc i).token.val ∧
      e.mem.token.rank = max x.rank y.rank + 2 := by
  simp only [fire_self,fire_mem,Local.next,Local.send]
  let a := (c.pc i).token
  let b := c.mem.token
  have first := a.again b
  have second := (a.bump b).again a
  exact ⟨second.2.trans first.2,second.2.symm,first.1⟩

end TruthMines.Results.OneSwap
