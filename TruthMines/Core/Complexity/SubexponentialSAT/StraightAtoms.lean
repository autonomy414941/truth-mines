module

public import TruthMines.Core.Complexity.SubexponentialSAT.FrontLayout

/-! Uniform execution of a straight finite list of bounded scalar
operations. This code does not depend on the runtime values. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage

open FiniteStackTM2.Structured RegisterBinary

variable {S A : Type}

inductive Atom (S : Type)
  | const (dst : S) (n : ℕ)
  | assign (op : Op) (dst x y : S)
  | copy (src dst : S) (hne : src≠dst)

def Atom.dst : Atom S→S
  | .const d _ | .assign _ d _ _ | .copy _ d _ => d

def Atom.value (a : Atom S) (M : Registers S A) : ℕ :=
  match a with
  | .const _ n => n
  | .assign op _ x y => op.eval (M.scalar x) (M.scalar y)
  | .copy src _ _ => M.scalar src

def Atom.cmd : Atom S→Cmd S A
  | .const d n => .const d n
  | .assign op d x y => .assign op d x y
  | .copy src d hn => .copy src d hn

variable [DecidableEq S] [DecidableEq A]

def Atom.apply (a : Atom S) (M : Registers S A) : Registers S A := M.setScalar a.dst (a.value M)

theorem Atom.exec (a : Atom S) (M : Registers S A) (B : ℕ) (h : Bounded B M) (hv : a.value M≤B) :
    Exec B a.cmd M (a.apply M) 1 := by
  cases a with
  | const d n => exact .const _ _ _ h hv
  | assign op d x y => exact .assign _ _ _ _ _ h
  | copy src d hd => exact .copy _ _ _ hd h

def atomsCmd : List (Atom S)→Cmd S A
  | [] => .skip
  | a::as => .seq a.cmd (atomsCmd as)

def atomsState (M : Registers S A) : List (Atom S)→Registers S A
  | [] => M
  | a::as => atomsState (a.apply M) as

def AtomsGood (B : ℕ) (M : Registers S A) : List (Atom S)→Prop
  | [] => True
  | a::as => a.value M≤B ∧ AtomsGood B (a.apply M) as

theorem atoms_exec (as : List (Atom S)) (M : Registers S A) (B : ℕ) (h : Bounded B M) (hg : AtomsGood B M as) :
    Exec B (atomsCmd as) M (atomsState M as) (as.length+1) ∧ Bounded B (atomsState M as) := by
  induction as generalizing M with
  | nil => exact ⟨.skip _,h⟩
  | cons a as ih =>
    have h₁ := a.exec M B h hg.1
    have hA := h.setScalar a.dst (a.value M) hg.1
    obtain ⟨h₂,hb⟩ := ih (a.apply M) hA hg.2
    exact ⟨by simpa [atomsCmd,atomsState,Nat.add_comm,Nat.add_left_comm] using Exec.seq h₁ h₂,hb⟩

omit [DecidableEq A] in
theorem atomsState_array (M : Registers S A) (as : List (Atom S)) :
    (atomsState M as).array=M.array := by
  induction as generalizing M with
  | nil => rfl
  | cons a as ih => exact ih _

omit [DecidableEq A] in
theorem atomsState_scalar (M : Registers S A) (as : List (Atom S)) (x : S)
    (h : ∀ a∈as,a.dst≠x) : (atomsState M as).scalar x=M.scalar x := by
  induction as generalizing M with
  | nil => rfl
  | cons a as ih =>
    calc
      _ = (a.apply M).scalar x := ih _ (fun b hb => h b (List.mem_cons_of_mem _ hb))
      _ = _ := Registers.scalar_set_ne _ (Ne.symm (h a List.mem_cons_self)) _

omit [DecidableEq A] in
theorem atomsState_append (M : Registers S A) (as bs : List (Atom S)) :
    atomsState M (as++bs)=atomsState (atomsState M as) bs := by
  induction as generalizing M with
  | nil => rfl
  | cons a as ih => exact ih _

omit [DecidableEq A] in
theorem atomsGood_append (B : ℕ) (M : Registers S A) (as bs : List (Atom S)) :
    AtomsGood B M (as++bs) ↔ AtomsGood B M as ∧ AtomsGood B (atomsState M as) bs := by
  induction as generalizing M with
  | nil => simp [AtomsGood,atomsState]
  | cons a as ih => simp only [List.cons_append,AtomsGood,ih,atomsState,and_assoc]

end TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage
