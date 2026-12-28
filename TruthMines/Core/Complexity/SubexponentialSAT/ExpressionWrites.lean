module

public import TruthMines.Core.Complexity.SubexponentialSAT.BoundedExpression
public import TruthMines.Core.Complexity.SubexponentialSAT.BoundedLoops

/-! Compound logical updates implemented by actual bounded expressions.
The scratch part is disjoint, and the exact logical update is recorded as
one state equality. This avoids duplicating register-frame arguments. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage.Expression

open FiniteStackTM2.Structured RegisterBinary
open BoundedLanguage

variable {S A R : Type} [DecidableEq S] [DecidableEq R] [DecidableEq A]

omit [DecidableEq A] in
@[simp] theorem viewState_setScalar (b : S ↪ R) (M : Registers R A) (x : S) (v : ℕ) :
    viewState b (M.setScalar (b x) v)=(viewState b M).setScalar x v := by
  have hsc : (fun y => (M.setScalar (b x) v).scalar (b y))=(fun y => ((viewState b M).setScalar x v).scalar y) := by
    funext y
    by_cases h : y=x
    · subst y; simp
    · rw [Registers.scalar_set_ne _ (fun he => h (b.injective he)),Registers.scalar_set_ne _ h]
      rfl
  unfold viewState at hsc ⊢
  unfold Registers.setScalar at hsc ⊢
  congr 1

omit [DecidableEq S] [DecidableEq R] in
@[simp] theorem viewState_setArray (b : S ↪ R) (M : Registers R A) (a : A) (xs : List ℕ) :
    viewState b (M.setArray a xs)=(viewState b M).setArray a xs := rfl

omit [DecidableEq S] [DecidableEq R] [DecidableEq A] in
theorem viewState_bounded (b : S ↪ R) {M : Registers R A} {B : ℕ} (h : Bounded B M) :
    Bounded B (viewState b M) := ⟨fun x => h.scalar (b x),h.length,h.cell⟩

/-- Evaluate a compound expression and write its value to one logical register. -/
def writeScalar (b : S ↪ R) (x : S) (e : Expr S A) (r : Fin e.slots ↪ R)
    (h : ∀ i y,r i≠b y) : BoundedLanguage.Cmd R A :=
  .seq (e.compile b r h) (.copy (r e.zero) (b x) (h _ _))

theorem writeScalar_exec (b : S ↪ R) (x : S) (e : Expr S A) (r : Fin e.slots ↪ R)
    (h : ∀ i y,r i≠b y) (B : ℕ) (M : Registers R A)
    (hM : Bounded B M) (hg : e.Good B (viewState b M)) :
    ∃ N,BoundedLanguage.Exec B (writeScalar b x e r h) M N (e.slots+1) ∧
      Bounded B N ∧ viewState b N=(viewState b M).setScalar x (e.eval (viewState b M)) := by
  obtain ⟨P,hP,hPb,hv⟩ := e.compile_exec b r h B M hM hg
  let N := P.setScalar (b x) (e.eval (viewState b M))
  have he : BoundedLanguage.Exec B (.copy (r e.zero) (b x) (h _ _)) P N 1 := by
    simpa only [N,hv] using BoundedLanguage.Exec.copy P (r e.zero) (b x) (h _ _) hPb
  exact ⟨N,BoundedLanguage.Exec.seq hP he,hPb.setScalar _ _ (Expr.good_bound hg),
    by simp only [N,viewState_setScalar,view_of_exec hP]⟩

omit [DecidableEq S] [DecidableEq R] [DecidableEq A] in
theorem writeScalar_writesScalar (b : S ↪ R) (x : S) (e : Expr S A) (r : Fin e.slots ↪ R)
    (h : ∀ i y,r i≠b y) (y : S) (hne : x≠y) :
    ¬(writeScalar b x e r h).writesScalar (b y) := by
  simp [writeScalar,BoundedLanguage.Cmd.writesScalar,e.compile_writesScalar b r h _ (fun i => h i y),
    show b x≠b y from fun he => hne (b.injective he)]

omit [DecidableEq S] [DecidableEq R] [DecidableEq A] in
theorem writeScalar_writesArray (b : S ↪ R) (x : S) (e : Expr S A) (r : Fin e.slots ↪ R)
    (h : ∀ i y,r i≠b y) (a : A) : ¬(writeScalar b x e r h).writesArray a := by
  simp [writeScalar,BoundedLanguage.Cmd.writesArray,e.compile_writesArray b r h]

/-- Two scratch expressions are evaluated without disturbing either the
logical state or the first expression's value. -/
def writeCell (b : S ↪ R) (a : A) (i e : Expr S A)
    (u : Fin i.slots ↪ R) (v : Fin e.slots ↪ R)
    (hu : ∀ j y,u j≠b y) (hv : ∀ j y,v j≠b y) (hd : ∀ j k,v j≠u k) :
    BoundedLanguage.Cmd R A :=
  .seq (i.compile b u hu) (.seq (e.compile b v hv)
    (.put a (u i.zero) (v e.zero) (hd _ _).symm))

omit [DecidableEq S] in
theorem writeCell_exec (b : S ↪ R) (a : A) (i e : Expr S A)
    (u : Fin i.slots ↪ R) (v : Fin e.slots ↪ R)
    (hu : ∀ j y,u j≠b y) (hv : ∀ j y,v j≠b y) (hd : ∀ j k,v j≠u k)
    (B : ℕ) (M : Registers R A) (hM : Bounded B M)
    (hi : i.Good B (viewState b M)) (he : e.Good B (viewState b M))
    (ha : i.eval (viewState b M)<(M.array a).length) :
    ∃ N,BoundedLanguage.Exec B (writeCell b a i e u v hu hv hd) M N (i.slots+(e.slots+1)) ∧
      Bounded B N ∧ viewState b N=(viewState b M).setArray a
        ((M.array a).set (i.eval (viewState b M)) (e.eval (viewState b M))) := by
  obtain ⟨P,hP,hPb,hi'⟩ := i.compile_exec b u hu B M hM hi
  have hvP := view_of_exec hP
  obtain ⟨Q,hQ,hQb,he'⟩ := e.compile_exec b v hv B P hPb (by rw [hvP]; exact he)
  have hvQ := (view_of_exec hQ).trans hvP
  have hiQ : Q.scalar (u i.zero)=i.eval (viewState b M) :=
    (hQ.scalar_preserved _ (e.compile_writesScalar b v hv _ (fun j => hd j _))).trans hi'
  have heQ : Q.scalar (v e.zero)=e.eval (viewState b M) := he'.trans (by rw [hvP])
  have hqa : Q.array a=M.array a := congrFun (congrArg Registers.array hvQ) a
  let N := Q.setArray a ((M.array a).set (i.eval (viewState b M)) (e.eval (viewState b M)))
  have hp : Q.scalar (u i.zero)<(Q.array a).length := by rwa [hiQ,hqa]
  have hstep : BoundedLanguage.Exec B (.put a (u i.zero) (v e.zero) (hd _ _).symm) Q N 1 := by
    simpa only [N,hiQ,heQ,hqa] using BoundedLanguage.Exec.put Q a (u i.zero) (v e.zero) (hd _ _).symm hQb hp
  have hNb : Bounded B N := by
    simpa only [N,hqa] using hQb.setCell a (i.eval (viewState b M)) (e.eval (viewState b M)) (Expr.good_bound he)
  exact ⟨N,BoundedLanguage.Exec.seq hP (BoundedLanguage.Exec.seq hQ hstep),hNb,
    by simp only [N,viewState_setArray,hvQ]⟩

omit [DecidableEq S] [DecidableEq R] [DecidableEq A] in
theorem writeCell_writesScalar (b : S ↪ R) (a : A) (i e : Expr S A)
    (u : Fin i.slots ↪ R) (v : Fin e.slots ↪ R)
    (hu : ∀ j y,u j≠b y) (hv : ∀ j y,v j≠b y) (hd : ∀ j k,v j≠u k)
    (y : S) : ¬(writeCell b a i e u v hu hv hd).writesScalar (b y) := by
  simp [writeCell,BoundedLanguage.Cmd.writesScalar,i.compile_writesScalar b u hu _ (fun j => hu j y),
    e.compile_writesScalar b v hv _ (fun j => hv j y)]

omit [DecidableEq S] [DecidableEq R] [DecidableEq A] in
theorem writeCell_writesArray (b : S ↪ R) (a : A) (i e : Expr S A)
    (u : Fin i.slots ↪ R) (v : Fin e.slots ↪ R)
    (hu : ∀ j y,u j≠b y) (hv : ∀ j y,v j≠b y) (hd : ∀ j k,v j≠u k)
    (a' : A) (hne : a≠a') : ¬(writeCell b a i e u v hu hv hd).writesArray a' := by
  simp [writeCell,BoundedLanguage.Cmd.writesArray,i.compile_writesArray b u hu,
    e.compile_writesArray b v hv,hne]

end TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage.Expression
