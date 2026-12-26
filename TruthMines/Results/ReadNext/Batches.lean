module

public import TruthMines.Results.ReadNext.Statement
public import TruthMines.Results.Interference.Invariant

/-!
# Ordering simultaneous updates
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ReadNext

open scoped Classical
open Finset Function

open Interference

abbrev Event (P A W : Type) := P × Edit A W

variable {P A W D S : Type} {E : A → A → Prop} [LinearOrder P]

def prior (i j : Event P A W) : Prop :=
  ∃ a v, j.2 = some (a,v) ∧ (i.2 = none ∨ (∃ u, i.2 = some (a,u) ∧ i.1 < j.1))

theorem strict : IsStrictOrder (Event P A W) prior where
  irrefl i h := by
    obtain ⟨a,v,eq,h|⟨u,_,hlt⟩⟩ := h
    · rw [eq] at h; contradiction
    exact (lt_irrefl _) hlt
  trans i j k g h := by
    obtain ⟨a,v,hj,hij⟩ := g
    obtain ⟨b,w,hk,qn|⟨u,qj,lt⟩⟩ := h
    · rw [hj] at qn; contradiction
    rw [hj] at qj
    cases qj
    refine ⟨a,w,hk,hij.imp id ?_⟩
    rintro ⟨t,ht,le⟩
    exact ⟨t,ht,le.trans lt⟩

variable [DecidableEq A] {M : Program P D S E W}
  {m : A → W} {i j : Event P A W}

theorem erase (p : prior i j) : change j.2 (change i.2 m) = change j.2 m := by
  obtain ⟨a,v,hj,hi|⟨w,hi,_⟩⟩ := p <;> simp [hi,hj,change]

theorem commute (h : i.1 ≠ j.1) (g : ¬ prior i j) (f : ¬ prior j i) :
    change i.2 (change j.2 m) = change j.2 (change i.2 m) := by
  cases hi : i.2 with
  | none => rfl
  | some x =>
    obtain ⟨a,v⟩ := x
    cases hj : j.2 with
    | none => rfl
    | some y =>
      obtain ⟨b,w⟩ := y
      by_cases ne : a = b
      · subst b
        rcases lt_or_gt_of_ne h with low|low
        · exact (g ⟨a,w,hj,.inr ⟨v,hi,low⟩⟩).elim
        exact (f ⟨a,v,hi,.inr ⟨w,hj,low⟩⟩).elim
      simp only [change]
      exact update_comm (Ne.symm ne) _ _ _

def plan (M : Program P D S E W) : Plan M.machine where
  prior := prior
  strict := strict
  compat _ i j := i.1 ≠ j.1
  symm h := h.symm
  erase _ h := erase h
  commute h g f := commute h g f
  persist h _ _ := h
  retains := by
    intro m i j _ _ q a f h hu
    change (M.op j.1 q).encode = _ at h
    cases ho : M.op j.1 q <;> rw [ho] at h <;> simp only [Op.encode] at h
    · contradiction
    all_goals rw [← hu,← (Action.act.inj h).1]

omit [LinearOrder P] in
theorem idle {e : Event P A W} (h : e.2 = none) (m : A → W) :
    M.machine.effect e m = m := by simp [Protocol.effect,Program.machine,h,change]

end TruthMines.Results.ReadNext
