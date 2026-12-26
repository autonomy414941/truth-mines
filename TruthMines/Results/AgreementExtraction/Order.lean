module

public import TruthMines.Results.AgreementExtraction.Inputs

/-!
# An all-winner prefix records only solo replies
-/

@[expose] public noncomputable section

namespace TruthMines.Results.AgreementExtraction

open scoped Classical
open Finset Function

variable {P V I D : Type} {f : Table P V} {t : Test P V I} {w y : W f I D}
    {u : I → D} {l : List I} {p q : I}

def Local.early : Local I D → Prop
  | .start _ | .ready _ => True
  | _ => False

def Local.retained : Local I D → Prop
  | .start _ | .ready _ | .win _ => True
  | _ => False

def pending (t : Test P V I) (w : W f I D) : Finset I :=
  t.active.filter fun i => (w.pc i).early

theorem mem_pending : p ∈ pending t w ↔ p ∈ t.active ∧ (w.pc p).early := mem_filter

def Matches (t : Test P V I) (w : W f I D) : Prop :=
  (∀ i, (w.pc i).retained) → Clean f t (w.mem.cells ()) (pending t w)

variable [Fintype I]

theorem Move.back (a : Move t w p y) (h : ∀ i, (y.pc i).retained) :
    ∀ i, (w.pc i).retained := by
  intro i
  by_cases ne : i = p
  · subst i
    specialize h p
    cases a with
    | post e | get e => rw [e]; trivial
    | stop _ => exact h
    | _ => simp [advance,write,Local.retained] at h
  · rw [← a.pc ne]; exact h i

theorem Matches.step (hw : Matches t w) (g : Inputs t u l w) (a : Move t w p y) :
    Matches t y := by
  intro h
  have b := a.back h
  have c := hw b
  have other (q : I) (ne : q ≠ p) : q ∈ pending t y ↔ q ∈ pending t w := by
    simp only [pending,mem_filter,a.pc ne]
  specialize b p
  specialize h p
  cases a with
  | @post d e =>
    have he : pending t (write w p (some d) (if p ∈ t.active then .ready d else .win d)) = pending t w := by
      ext q
      by_cases ne : q = p
      · subst q
        rw [mem_pending,mem_pending,e]
        simp only [write,update_self]
        split <;> simp [Local.early, *]
      · exact other q ne
    rw [he]; exact c
  | @get d e =>
    specialize g p
    rw [e] at g
    simp only [issue,update_self] at h
    split at h
    next eq =>
      have hp : p ∈ pending t w := mem_filter.mpr ⟨g.2.2.2,by rw [e]; trivial⟩
      have he : pending t (issue w p (t.call p) (.win d)) = (pending t w).erase p := by
        ext q
        by_cases ne : q = p
        · subst q; rw [mem_erase]; rw [mem_pending]; simp [issue,Local.early]
        · rw [mem_erase,and_iff_right ne]
          simpa only [eq,ite_true] using other q ne
      rw [ite_eq_left eq,he]
      exact c.issue hp eq
    next => exact False.elim h
  | stop _ => exact c
  | drop e | found e _ | pass e _ => rw [e] at b; exact False.elim b

theorem matches_run (f : Table P V) (t : Test P V I) (u : I → D) (l : List I) :
    Matches t ((algorithm f t D).run u l) := by
  induction l using List.reverseRecOn with
  | nil =>
    intro h
    have e : pending t ((algorithm f t D).run u []) = t.active := by
      ext i
      exact mem_filter.trans (and_iff_left (by trivial))
    rw [e]; exact .init
  | append_singleton l p ih =>
    rw [Core.Distributed.WaitFreeSystems.System.run,List.foldl_append]
    exact ih.step (inputs f t u l) (moves t _ p)

end TruthMines.Results.AgreementExtraction
