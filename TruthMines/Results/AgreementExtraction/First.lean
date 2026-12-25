module

public import TruthMines.Results.AgreementExtraction.Winner
public import TruthMines.Results.AgreementExtraction.Order

/-!
# The first process to clear its register is never copied
-/

@[expose] public noncomputable section

namespace TruthMines.Results.AgreementExtraction

open scoped Classical
open Finset Function

variable {P V I D : Type} {f : Table P V} {t : Test P V I} {w y : W f I D}
    {u : I → D} {l : List I} {p q : I}

def Local.cleared : Local I D → Prop
  | .seek _ _ | .copy _ _ => True
  | _ => False

def Avoids (r : I) (w : W f I D) : Prop := ∀ i d, w.pc i ≠ .copy r d

def Missing (w : W f I D) : Prop :=
  (∀ i, ¬(w.pc i).cleared) ∨ ∃ r, (w.pc r).cleared ∧ Avoids r w

variable [Fintype I]

theorem Move.cleared (a : Move t w p y) (h : (w.pc q).cleared) :
    (y.pc q).cleared := by
  by_cases ne : q = p
  · subst q
    cases a with
    | post e | get e | drop e => rw [e] at h; exact False.elim h
    | stop _ => exact h
    | _ => simp [advance,Local.cleared]
  · rwa [a.pc ne]

theorem Avoids.step (hw : Avoids q w) (g : Inputs t u l w) (h : (w.pc q).cleared)
    (a : Move t w p y) : Avoids q y := by
  have hn : w.mem.regs q = none := by
    specialize g q
    cases e : w.pc q <;> simp [e,atActor,Local.cleared] at g h <;> tauto
  intro i d
  by_cases ne : i = p
  · subst i
    cases a with
    | found e r =>
      simp only [advance,update_self]
      intro he
      have := (Local.copy.inj he).1
      grind
    | stop _ => exact hw _ _
    | _ => simp only [advance,write,issue,update_self]; grind
  · rw [a.pc ne]; exact hw _ _

theorem Missing.step (hw : Missing w) (g : Inputs t u l w) (a : Move t w p y) :
    Missing y := by
  rcases hw with all|⟨r,h,avoid⟩
  · by_cases c : (y.pc p).cleared
    · right
      refine ⟨p,c,?_⟩
      intro i d
      have hh := all i
      by_cases ne : i = p
      · subst i
        cases a with
        | found e _ | pass e _ => rw [e] at hh; exact (hh trivial).elim
        | stop _ => exact (hh c).elim
        | _ => simp only [write,issue,update_self]; grind
      · rw [a.pc ne]
        intro e
        rw [e] at hh
        exact hh trivial
    · left
      intro i
      by_cases ne : i = p
      · subst i; exact c
      · rw [a.pc ne]; exact all _
  · exact .inr ⟨r,a.cleared h,avoid.step g h a⟩

theorem missing_run (f : Table P V) (t : Test P V I) (u : I → D) (l : List I) :
    Missing ((algorithm f t D).run u l) := by
  induction l using List.reverseRecOn with
  | nil => exact .inl (fun _ => id)
  | append_singleton l p ih =>
    rw [Core.Distributed.WaitFreeSystems.System.run,List.foldl_append]
    exact ih.step (inputs f t u l) (moves t _ p)

theorem omitted (b : Blocked f t) (u : I → D) (l : List I) :
    let w := (algorithm f t D).run u l
    ∃ r, ¬Won w r ∧ Avoids r w := by
  intro w
  have bad : ¬∀ i, Won w i := by
    intro all
    have c := matches_run f t u l (fun i => by
      change (w.pc i).retained
      obtain ⟨d,h⟩ := all i
      rw [h]; trivial)
    have he : pending t w = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨_,h⟩ := mem_pending.mp hi
      obtain ⟨d,hd⟩ := all i
      rw [hd] at h
      exact h
    rw [show pending t ((algorithm f t D).run u l) = ∅ from he] at c
    exact b _ c
  rcases (show Missing w from missing_run f t u l) with none|⟨r,h,avoid⟩
  · obtain ⟨r,hr⟩ := not_forall.mp bad
    exact ⟨r,hr,fun i d e => none i (by rw [e]; trivial)⟩
  · refine ⟨r,?_,avoid⟩
    rintro ⟨d,e⟩
    rw [e] at h
    exact h

end TruthMines.Results.AgreementExtraction
