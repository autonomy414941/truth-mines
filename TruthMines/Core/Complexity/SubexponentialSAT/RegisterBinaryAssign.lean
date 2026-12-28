module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterBinary

/-! Aliasing-safe binary arithmetic on the payload registers. A
disjoint fixed scratch bank is restored after every instruction. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterBinary

open FiniteStackTM2.Structured

variable {S A : Type} [DecidableEq S] [DecidableEq A]

def scratchRoles : Roles (S ⊕ Fin 5) := ⟨Sum.inr,fun _ _ h => Sum.inr.inj h⟩

omit [DecidableEq S] [DecidableEq A] in
@[simp] theorem scratchRoles_apply (i : Fin 5) : (scratchRoles : Roles (S ⊕ Fin 5)) i=.inr i := rfl

def liftState (M : Registers S A) : Registers (S ⊕ Fin 5) A :=
  ⟨Sum.elim M.scalar (fun _ => 0),M.array⟩

def project (M : Registers (S ⊕ Fin 5) A) : Registers S A :=
  ⟨fun x => M.scalar (.inl x),M.array⟩

omit [DecidableEq S] [DecidableEq A] in
@[simp] theorem liftState_inl (M : Registers S A) (x : S) : (liftState M).scalar (.inl x)=M.scalar x := rfl
omit [DecidableEq S] [DecidableEq A] in
@[simp] theorem liftState_inr (M : Registers S A) (i : Fin 5) : (liftState M).scalar (.inr i)=0 := rfl
omit [DecidableEq S] [DecidableEq A] in
@[simp] theorem liftState_array (M : Registers S A) : (liftState M).array=M.array := rfl

omit [DecidableEq A] in
theorem liftState_setScalar (M : Registers S A) (x : S) (v : ℕ) :
    liftState (M.setScalar x v)=(liftState M).setScalar (.inl x) v := by
  cases M
  simp only [liftState,Registers.setScalar]
  congr 1
  funext q
  cases q with
  | inl q =>
    by_cases h : q=x <;> simp [h]
  | inr i => simp

omit [DecidableEq S] in
theorem liftState_setArray (M : Registers S A) (a : A) (xs : List ℕ) :
    liftState (M.setArray a xs)=(liftState M).setArray a xs := rfl

def prepare (x y : S) : RegCmd (S ⊕ Fin 5) A :=
  .seq (.copy (.inl x) (.inr 0) (by simp)) (.copy (.inl y) (.inr 1) (by simp))

def clearScratch : RegCmd (S ⊕ Fin 5) A :=
  .seq (.clear (.inr 0)) (.seq (.clear (.inr 1)) (.seq (.clear (.inr 2))
    (.seq (.clear (.inr 3)) (.clear (.inr 4)))))

def assign (op : Op) (dst x y : S) : RegCmd (S ⊕ Fin 5) A :=
  .seq (prepare x y) (.seq (core scratchRoles op)
    (.seq (.copy (.inr 2) (.inl dst) (by simp)) clearScratch))

private theorem clearScratch_exec (M : Registers (S ⊕ Fin 5) A) :
    RegExec clearScratch M (liftState (project M))
      ((2*M.scalar (.inr 0)+1)+((2*M.scalar (.inr 1)+1)+((2*M.scalar (.inr 2)+1)+
        ((2*M.scalar (.inr 3)+1)+(2*M.scalar (.inr 4)+1))))) := by
  let N := ((((M.setScalar (.inr 0) 0).setScalar (.inr 1) 0).setScalar
    (.inr 2) 0).setScalar (.inr 3) 0).setScalar (.inr 4) 0
  have he : N=liftState (project M) := by
    cases M
    dsimp [N,liftState,project,Registers.setScalar]
    congr 1
    funext q
    cases q with
    | inl q => simp
    | inr i =>
      fin_cases i <;> simp
  rw [← he]
  apply RegCmd.evalStraight_correct
  simp [clearScratch,RegCmd.evalStraight,N,Registers.scalar_set_ne]

def assignCost (B : ℕ) : ℕ := coreCost B+40*(B+3)^2

/-- Binary arithmetic is executable even when the output aliases an
operand; the payload state satisfies exactly the natural operation. -/
theorem assign_exec (M : Registers S A) (op : Op) (dst x y : S) (B : ℕ)
    (hb : ∀ q : S, M.scalar q≤B) :
    ∃ t≤assignCost B,
      RegExec (assign op dst x y) (liftState M)
        (liftState (M.setScalar dst (op.eval (M.scalar x) (M.scalar y)))) t := by
  let P := ((liftState M).setScalar (.inr 0) (M.scalar x)).setScalar (.inr 1) (M.scalar y)
  have h₁ : RegExec (prepare x y) (liftState M) P ((5*M.scalar x+3)+(5*M.scalar y+3)) := by
    apply RegCmd.evalStraight_correct
    simp [prepare,P,RegCmd.evalStraight,Registers.scalar_set_ne]; omega
  have hx : P.scalar (scratchRoles 0)=M.scalar x := by
    simp [P,Registers.scalar_set_ne]
  have hy : P.scalar (scratchRoles 1)=M.scalar y := by simp [P]
  have h2 : P.scalar (scratchRoles 2)=0 := by simp [P,Registers.scalar_set_ne]
  have h3 : P.scalar (scratchRoles 3)=0 := by simp [P,Registers.scalar_set_ne]
  have h4 : P.scalar (scratchRoles 4)=0 := by simp [P,Registers.scalar_set_ne]
  obtain ⟨Q,u,hu,h₂,hQout,hQb⟩ := core_exec scratchRoles op P B
    (hx.symm ▸ hb x) (hy.symm ▸ hb y) h2 h3 h4
  rw [hx,hy] at hQout
  let V := Q.setScalar (.inl dst) (Q.scalar (.inr 2))
  have h₃ := RegExec.copy Q (.inr 2) (.inl dst) (by simp)
  have h₄ := clearScratch_exec V
  have hmain (q : S) : Q.scalar (.inl q)=M.scalar q := by
    rw [h₂.scalar_preserved _ (core_writesScalar scratchRoles op (.inl q) (fun i => by simp))]
    simp [P,Registers.scalar_set_ne]
  have hA : Q.array=M.array := funext fun a =>
    (h₂.array_preserved a (core_writesArray scratchRoles op a)).trans rfl
  have hV : project V=M.setScalar dst (op.eval (M.scalar x) (M.scalar y)) := by
    change Registers.mk (fun q => V.scalar (.inl q)) V.array=_
    congr 1
    · funext q
      by_cases hq : q=dst
      · subst q
        simpa [V] using hQout
      · simp [V,Registers.scalar_set_ne,hq,hmain]
  rw [hV] at h₄
  refine ⟨_,?_,RegExec.seq h₁ (RegExec.seq h₂ (RegExec.seq h₃ h₄))⟩
  have hVb (i : Fin 5) : V.scalar (.inr i)≤(B+1)^2 := by
    simpa [V,Registers.scalar_set_ne] using hQb i
  have hV0 := hVb 0
  have hV1 := hVb 1
  have hV2 := hVb 2
  have hV3 := hVb 3
  have hV4 := hVb 4
  have hout := hQb 2
  change Q.scalar (.inr 2)≤(B+1)^2 at hout
  unfold assignCost
  rw [hmain dst]
  have hbx := hb x
  have hby := hb y
  have hbd := hb dst
  nlinarith

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterBinary
