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
  | .set r _ => r=x
  | .seq u v | .ifNonzero _ u v => u.writesScalar x ∨ v.writesScalar x
  | .whileNonzero _ u => u.writesScalar x
  | _ => False

def Stmt.writesArray (a : A) : Stmt S A→Prop
  | .put b _ _ | .clear b => b=a
  | .seq u v | .ifNonzero _ u v => u.writesArray a ∨ v.writesArray a
  | .whileNonzero _ u => u.writesArray a
  | _ => False

theorem Stmt.compile_writesScalar (b : S ↪ R) (p : Stmt S A) (r : Fin p.slots ↪ R)
    (hd : ∀ i y,r i≠b y) (x : S) (h : ¬p.writesScalar x) :
    ¬(p.compile b r hd).writesScalar (b x) := by
  induction p with
  | skip => simp [Stmt.compile,BoundedLanguage.Cmd.writesScalar]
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

end TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage.Expression
