module

public import TruthMines.Core.Complexity.SubexponentialSAT.ExpressionProgramFrames

/-! Sequential finite register setup with fixed expression syntax.
Unlike a mathematical simultaneous assignment, each value is
evaluated in the preceding state. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage.Expression

open FiniteStackTM2.Structured
variable {S A : Type} [DecidableEq S] [DecidableEq A]

def setMany : List (S×Expr S A)→Stmt S A
  | [] => .skip
  | (s,e)::xs => .seq (.set s e) (setMany xs)

def setManyState : List (S×Expr S A)→Registers S A→Registers S A
  | [],M => M
  | (s,e)::xs,M => setManyState xs (M.setScalar s (e.eval M))

def setManyCost : List (S×Expr S A)→ℕ
  | [] => 1
  | (_,e)::xs => e.slots+1+setManyCost xs

def setManyGood (B : ℕ) : List (S×Expr S A)→Registers S A→Prop
  | [],_ => True
  | (s,e)::xs,M => e.Good B M ∧ setManyGood B xs (M.setScalar s (e.eval M))

theorem setMany_run (xs : List (S×Expr S A)) (M : Registers S A) (B : ℕ)
    (h : setManyGood B xs M) : Run B (setMany xs) M (setManyState xs M) (setManyCost xs) := by
  induction xs generalizing M with
  | nil => exact Run.skip M
  | cons x xs ih =>
    rcases x with ⟨s,e⟩
    exact Run.seq (Run.set M s e h.1) (ih _ h.2)

omit [DecidableEq S] [DecidableEq A] in
theorem setMany_writesScalar (xs : List (S×Expr S A)) (x : S) :
    (setMany xs).writesScalar x↔∃ e,(x,e)∈xs := by
  induction xs with
  | nil => simp [setMany,Stmt.writesScalar]
  | cons y ys ih =>
    rcases y with ⟨s,e⟩
    simp only [setMany,Stmt.writesScalar,ih,List.mem_cons,Prod.mk.injEq]
    constructor
    · rintro (rfl|⟨e',he⟩)
      · exact ⟨e,Or.inl ⟨rfl,rfl⟩⟩
      · exact ⟨e',Or.inr he⟩
    · rintro ⟨e',⟨h,_⟩|h⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨e',h⟩

omit [DecidableEq S] [DecidableEq A] in
theorem setMany_writesArray (xs : List (S×Expr S A)) (a : A) :
    ¬(setMany xs).writesArray a := by
  induction xs with
  | nil => simp [setMany,Stmt.writesArray]
  | cons x xs ih => rcases x with ⟨s,e⟩; simp [setMany,Stmt.writesArray,ih]

end TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage.Expression
