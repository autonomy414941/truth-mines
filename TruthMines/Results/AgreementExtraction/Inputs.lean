module

public import TruthMines.Results.AgreementExtraction.Steps

/-!
# The provenance of posted and adopted values
-/

@[expose] public noncomputable section

namespace TruthMines.Results.AgreementExtraction

open scoped Classical
open Finset Function

variable {P V I D : Type} {f : Table P V} {t : Test P V I} {w y : W f I D}
    {u : I → D} {l : List I} {p q : I} {d : D}

def atActor (t : Test P V I) (u : I → D) (l : List I) (p : I) (r : Option D) :
    Local I D → Prop
  | .start x => r = none ∧ x = u p
  | .ready x => r = some x ∧ x = u p ∧ p ∈ l ∧ p ∈ t.active
  | .withdraw x | .win x => r = some x ∧ x = u p ∧ p ∈ l
  | .seek _ _ => r = none
  | .copy i x => r = none ∧ x = u i ∧ i ∈ l

def Inputs (t : Test P V I) (u : I → D) (l : List I) (w : W f I D) : Prop :=
  ∀ p, atActor t u l p (w.mem.regs p) (w.pc p)

theorem Inputs.some (hw : Inputs t u l w) (hs : w.mem.regs q = some d) :
    d = u q ∧ q ∈ l := by
  specialize hw q
  rw [hs] at hw
  cases h : w.pc q <;> simp [h,atActor] at hw <;> grind

variable [Fintype I]

theorem Inputs.step (hw : Inputs t u l w) (a : Move t w p y) :
    Inputs t u (l ++ [p]) y := by
  intro i
  have g := hw i
  by_cases ne : i = p
  · subst i
    cases a with
    | post h =>
      rw [h] at g
      simp only [write,update_self]
      split <;> simp [atActor,g.2]
      assumption
    | get h =>
      rw [h] at g
      simp only [issue,update_self]
      split <;> simp [atActor,g.1,g.2.1]
    | drop h => simp [write,atActor]
    | found h r =>
      have hr := hw.some r
      rw [h] at g
      simp [advance,atActor,hr.1,hr.2,show w.mem.regs p = none from g]
    | pass h =>
      rw [h] at g
      simp [advance,atActor,show w.mem.regs p = none from g]
    | stop _ =>
      cases h : w.pc p <;> simp only [h,atActor,List.mem_append] at g ⊢ <;> grind
  · rw [a.reg ne,a.pc ne]
    cases h : w.pc i <;> simp only [h,atActor,List.mem_append] at g ⊢ <;> grind

theorem inputs (f : Table P V) (t : Test P V I) (u : I → D) (l : List I) :
    Inputs t u l ((algorithm f t D).run u l) := by
  induction l using List.reverseRecOn with
  | nil => exact fun _ => ⟨rfl,rfl⟩
  | append_singleton l p ih =>
    rw [Core.Distributed.WaitFreeSystems.System.run,List.foldl_append]
    exact ih.step (moves t _ p)

end TruthMines.Results.AgreementExtraction
