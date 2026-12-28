module

public import TruthMines.Core.Complexity.SubexponentialSAT.ExpressionSetup

/-! A finite parameter-dependent family of programs is unrolled in
the code once, not allocated as a program depending on the input. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage.Expression

open FiniteStackTM2.Structured

variable {S A : Type} [DecidableEq S] [DecidableEq A]

def unroll : (n : ℕ)→(Fin n→Stmt S A)→Stmt S A
  | 0,_ => .skip
  | n+1,f => .seq (f 0) (unroll n (fun i => f i.succ))

theorem unroll_run (n : ℕ) (f : Fin n→Stmt S A) (B cost : ℕ)
    (P : ℕ→Registers S A→Prop)
    (h : ∀ i : Fin n,∀ M : Registers S A,Bounded B M→P i.val M→
      ∃ N t,t≤cost ∧ Run B (f i) M N t ∧ Bounded B N ∧ P (i.val+1) N)
    (M : Registers S A) (hM : Bounded B M) (hp : P 0 M) :
    ∃ N t,t≤cost*n+1 ∧ Run B (unroll n f) M N t ∧ Bounded B N ∧ P n N := by
  induction n generalizing M P with
  | zero => exact ⟨M,1,by simp,.skip M,hM,hp⟩
  | succ n ih =>
    obtain ⟨N,t,ht,hN,hNb,hP⟩ := h 0 M hM hp
    obtain ⟨Z,u,hu,hZ,hZb,hFinal⟩ := ih (fun i => f i.succ) (fun j N => P (j+1) N)
      (fun i M hM hP => by
        have hp' : P i.succ.val M := by simpa using hP
        exact h i.succ M hM hp') N hNb hP
    refine ⟨Z,t+u,?_,Run.seq hN hZ,hZb,hFinal⟩
    rw [Nat.mul_succ]
    omega

omit [DecidableEq S] [DecidableEq A] in
theorem unroll_writesScalar (n : ℕ) (f : Fin n→Stmt S A) (x : S)
    (h : ∀ i,¬(f i).writesScalar x) : ¬(unroll n f).writesScalar x := by
  induction n with
  | zero => simp [unroll,Stmt.writesScalar]
  | succ n ih => exact fun hh => hh.elim (h 0) (ih _ (fun i => h i.succ))

omit [DecidableEq S] [DecidableEq A] in
theorem unroll_writesArray (n : ℕ) (f : Fin n→Stmt S A) (a : A)
    (h : ∀ i,¬(f i).writesArray a) : ¬(unroll n f).writesArray a := by
  induction n with
  | zero => simp [unroll,Stmt.writesArray]
  | succ n ih => exact fun hh => hh.elim (h 0) (ih _ (fun i => h i.succ))

end TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage.Expression
