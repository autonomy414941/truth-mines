module

public import TruthMines.Results.AgreementExtraction.Inputs

/-!
# The first call leaves a permanent witness for every scan
-/

@[expose] public noncomputable section

namespace TruthMines.Results.AgreementExtraction

open scoped Classical
open Finset Function

variable {P V I D : Type} {f : Table P V} {t : Test P V I} {w y : W f I D}
    {u : I → D} {l : List I} {p q : I} {d : D}

def Won (w : W f I D) (p : I) := ∃ x, w.pc p = .win x

structure Guard (t : Test P V I) (w : W f I D) : Prop where
  start : w.mem.cells () = t.init ∨ ∃ i, Won w i
  lost : ∀ i x, w.pc i = .withdraw x → ∃ j, Won w j
  scan : ∀ i x xs, w.pc i = .seek x xs → ∃ j ∈ xs, Won w j

variable [Fintype I]

theorem Won.step (hw : Won w q) (a : Move t w p y) : Won y q := by
  obtain ⟨x,hx⟩ := hw
  refine ⟨x,?_⟩
  by_cases ne : q = p
  · subst q
    cases a with
    | stop _ => exact hx
    | _ => grind
  · rw [a.pc ne,hx]

theorem Guard.step (hw : Guard t w) (g : Inputs t u l w) (a : Move t w p y) :
    Guard t y := by
  have keep : (∃ i, Won w i) → ∃ i, Won y i := fun ⟨i,hi⟩ => ⟨i,hi.step a⟩
  constructor
  · rcases hw.start with first|e
    · cases a with
      | @get d h =>
        right
        exact ⟨p,d,by simp [issue,first]⟩
      | _ => left; exact first
    · exact .inr (keep e)
  · intro i x hx
    by_cases ne : i = p
    · subst i
      rcases hw.start with first|e
      · cases a with
        | stop _ => exact hw.lost _ _ hx
        | _ => simp only [write,advance,issue,update_self] at hx; grind
      · exact keep e
    · rw [a.pc ne] at hx
      exact keep (hw.lost _ _ hx)
  · intro i x xs hx
    by_cases ne : i = p
    · subst i
      cases a with
      | drop h =>
        simp [write] at hx
        obtain ⟨j,hj⟩ := keep (hw.lost _ _ h)
        exact ⟨j,by rw [← hx.2]; simp,hj⟩
      | @pass _ q _ h r =>
        simp [advance] at hx
        obtain ⟨j,hj,hwj⟩ := hw.scan _ _ _ h
        rw [← hx.2]
        refine ⟨j,?_,hwj.step (t := t) (.pass h r)⟩
        rcases List.mem_cons.mp hj with e|e
        · subst j
          obtain ⟨d,hd⟩ := hwj
          specialize g q
          rw [hd,r] at g
          simp [atActor] at g
        · exact e
      | stop _ => exact hw.scan _ _ _ hx
      | _ => simp only [write,advance,issue,update_self] at hx; grind
    · rw [a.pc ne] at hx
      obtain ⟨j,hj,hwj⟩ := hw.scan _ _ _ hx
      exact ⟨j,hj,hwj.step a⟩

theorem guard_run (f : Table P V) (t : Test P V I) (u : I → D) (l : List I) :
    Guard t ((algorithm f t D).run u l) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨.inl rfl,fun _ _ h => (by cases h),fun _ _ _ h => (by cases h)⟩
  | append_singleton l p ih =>
    rw [Core.Distributed.WaitFreeSystems.System.run,List.foldl_append]
    exact ih.step (inputs f t u l) (moves t _ p)

omit [Fintype I] in
theorem Guard.not_empty (hw : Guard t w) (e : w.pc p = .seek d []) : False := by
  obtain ⟨_,h,_⟩ := hw.scan _ _ _ e
  exact List.not_mem_nil h

end TruthMines.Results.AgreementExtraction
