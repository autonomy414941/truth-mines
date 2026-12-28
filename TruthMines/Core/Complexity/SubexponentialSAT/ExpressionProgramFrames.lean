module

public import TruthMines.Core.Complexity.SubexponentialSAT.ExpressionProgram

/-! Frame properties for compiled compound-expression programs.
These let a nested enumeration retain its own counter and digit
array while an inner program evaluates a payload. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage.Expression

variable {S A R : Type}

def Stmt.writesScalar (x : S) : Stmt S A→Prop
  | .primitive p => p.writesScalar x
  | .set r _ => r=x
  | .seq u v | .ifNonzero _ u v => u.writesScalar x ∨ v.writesScalar x
  | .whileNonzero _ u => u.writesScalar x
  | _ => False

def Stmt.writesArray (a : A) : Stmt S A→Prop
  | .primitive p => p.writesArray a
  | .put b _ _ | .clear b => b=a
  | .seq u v | .ifNonzero _ u v => u.writesArray a ∨ v.writesArray a
  | .whileNonzero _ u => u.writesArray a
  | _ => False

theorem Stmt.compile_writesScalar (b : S ↪ R) (p : Stmt S A) (r : Fin p.slots ↪ R)
    (hd : ∀ i y,r i≠b y) (x : S) (h : ¬p.writesScalar x) :
    ¬(p.compile b r hd).writesScalar (b x) := by
  induction p with
  | skip => simp [Stmt.compile,BoundedLanguage.Cmd.writesScalar]
  | primitive p => exact BoundedLanguage.Cmd.relabel_writesScalar b p x h
  | set y e => exact writeScalar_writesScalar b y e r hd x h
  | put a i e => exact writeCell_writesScalar b a i e _ _ _ _ _ x
  | clear a => simp [Stmt.compile,BoundedLanguage.Cmd.writesScalar]
  | seq u v ihu ihv =>
    simp only [Stmt.writesScalar,not_or] at h
    simp only [Stmt.compile,BoundedLanguage.Cmd.writesScalar,not_or]
    exact ⟨ihu _ _ h.1,ihv _ _ h.2⟩
  | ifNonzero x u v ihu ihv =>
    simp only [Stmt.writesScalar,not_or] at h
    simp only [Stmt.compile,BoundedLanguage.Cmd.writesScalar,not_or]
    exact ⟨ihu _ _ h.1,ihv _ _ h.2⟩
  | whileNonzero x u ihu => exact ihu _ _ h

theorem Stmt.compile_writesArray (b : S ↪ R) (p : Stmt S A) (r : Fin p.slots ↪ R)
    (hd : ∀ i y,r i≠b y) (a : A) (h : ¬p.writesArray a) :
    ¬(p.compile b r hd).writesArray a := by
  induction p with
  | skip => simp [Stmt.compile,BoundedLanguage.Cmd.writesArray]
  | primitive p => exact BoundedLanguage.Cmd.relabel_writesArray b p a h
  | set x e => exact writeScalar_writesArray b x e r hd a
  | put x i e => exact writeCell_writesArray b x i e _ _ _ _ _ a h
  | clear x => exact h
  | seq u v ihu ihv =>
    simp only [Stmt.writesArray,not_or] at h
    simp only [Stmt.compile,BoundedLanguage.Cmd.writesArray,not_or]
    exact ⟨ihu _ _ h.1,ihv _ _ h.2⟩
  | ifNonzero x u v ihu ihv =>
    simp only [Stmt.writesArray,not_or] at h
    simp only [Stmt.compile,BoundedLanguage.Cmd.writesArray,not_or]
    exact ⟨ihu _ _ h.1,ihv _ _ h.2⟩
  | whileNonzero x u ihu => exact ihu _ _ h

open FiniteStackTM2.Structured
variable [DecidableEq S] [DecidableEq A]

theorem Run.scalar_preserved {B : ℕ} {p : Stmt S A} {M N : Registers S A} {t : ℕ}
    (h : Run B p M N t) (x : S) (hx : ¬p.writesScalar x) : N.scalar x=M.scalar x := by
  induction h with
  | skip => rfl
  | primitive h _ => exact h.scalar_preserved x hx
  | set M y e hg => exact Registers.scalar_set_ne _ (Ne.symm hx) _
  | put => rfl
  | clear => rfl
  | seq _ _ ihu ihv => exact (ihv (fun hh => hx (Or.inr hh))).trans (ihu (fun hh => hx (Or.inl hh)))
  | ifTrue _ _ ih => exact ih (fun hh => hx (Or.inl hh))
  | ifFalse _ _ ih => exact ih (fun hh => hx (Or.inr hh))
  | whileFalse => rfl
  | whileTrue _ _ _ ihu ihv => exact (ihv hx).trans (ihu hx)

theorem Run.array_preserved {B : ℕ} {p : Stmt S A} {M N : Registers S A} {t : ℕ}
    (h : Run B p M N t) (a : A) (ha : ¬p.writesArray a) : N.array a=M.array a := by
  induction h with
  | skip => rfl
  | primitive h _ => exact h.array_preserved a ha
  | set => rfl
  | put M b i e hi he hb => exact Registers.array_set_ne _ (Ne.symm ha) _
  | clear M b => exact Registers.array_set_ne _ (Ne.symm ha) _
  | seq _ _ ihu ihv => exact (ihv (fun hh => ha (Or.inr hh))).trans (ihu (fun hh => ha (Or.inl hh)))
  | ifTrue _ _ ih => exact ih (fun hh => ha (Or.inl hh))
  | ifFalse _ _ ih => exact ih (fun hh => ha (Or.inr hh))
  | whileFalse => rfl
  | whileTrue _ _ _ ihu ihv => exact (ihv ha).trans (ihu ha)

end TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage.Expression
