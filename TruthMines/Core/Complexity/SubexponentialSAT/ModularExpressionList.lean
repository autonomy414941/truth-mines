module

public import TruthMines.Core.Complexity.SubexponentialSAT.GuardedTerm

/-! Fixed-length modular arithmetic expressions used in the
exceptional-mode part. Every sum and multiplication is reduced before
the next arithmetic operation. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage.Expression

open FiniteStackTM2.Structured RegisterBinary ModularRegister
open scoped BigOperators

variable {S A : Type}

def modMul (p : S) (u v : Expr S A) : Expr S A :=
  .binary .mod (.binary .mul u v) (.reg p)
def modAdd (p : S) (u v : Expr S A) : Expr S A :=
  .binary .mod (.binary .add u v) (.reg p)

def modSum (p : S) : List (Expr S A)→Expr S A
  | [] => .constant 0
  | u::us => modAdd p u (modSum p us)

theorem modMul_correct {p : ℕ} [NeZero p] (pr : S) (u v : Expr S A) (x y : ZMod p)
    (M : Registers S A) (B : ℕ) (hM : BoundedLanguage.Bounded B M) (hP : M.scalar pr=p)
    (hB : p*p≤B) (hu : u.Good B M) (hv : v.Good B M) (huV : u.eval M=x.val) (hvV : v.eval M=y.val) :
    (modMul pr u v).Good B M ∧ (modMul pr u v).eval M=(x*y).val := by
  have hL : u.eval M*v.eval M≤B := by
    rw [huV,hvV]
    exact (Nat.mul_le_mul (ZMod.val_lt x).le (ZMod.val_lt y).le).trans hB
  refine ⟨⟨⟨hu,hv,hL⟩,hM.scalar _,(Nat.mod_le _ _).trans hL⟩,?_⟩
  change (u.eval M*v.eval M)%M.scalar pr=_
  rw [huV,hvV,hP,val_mul_mod]

theorem modAdd_correct {p : ℕ} [NeZero p] (pr : S) (u v : Expr S A) (x y : ZMod p)
    (M : Registers S A) (B : ℕ) (hM : BoundedLanguage.Bounded B M) (hP : M.scalar pr=p)
    (hB : 2*p≤B) (hu : u.Good B M) (hv : v.Good B M) (huV : u.eval M=x.val) (hvV : v.eval M=y.val) :
    (modAdd pr u v).Good B M ∧ (modAdd pr u v).eval M=(x+y).val := by
  have hL : u.eval M+v.eval M≤B := by
    rw [huV,hvV]
    have := ZMod.val_lt x
    have := ZMod.val_lt y
    omega
  refine ⟨⟨⟨hu,hv,hL⟩,hM.scalar _,(Nat.mod_le _ _).trans hL⟩,?_⟩
  change (u.eval M+v.eval M)%M.scalar pr=_
  rw [huV,hvV,hP,val_add_mod]

theorem modSum_correct {p : ℕ} [NeZero p] (pr : S) (xs : List (Expr S A)) (ys : List (ZMod p))
    (M : Registers S A) (B : ℕ) (hM : BoundedLanguage.Bounded B M) (hP : M.scalar pr=p) (hB : 2*p≤B)
    (h : List.Forall₂ (fun e y => e.Good B M ∧ e.eval M=y.val) xs ys) :
    (modSum pr xs).Good B M ∧ (modSum pr xs).eval M=ys.sum.val := by
  induction h with
  | nil => exact ⟨Nat.zero_le _,by simp [modSum,Expr.eval]⟩
  | cons h _ ih =>
    exact modAdd_correct pr _ _ _ _ M B hM hP hB h.1 ih.1 h.2 ih.2

theorem modSum_ofFn_correct {p n : ℕ} [NeZero p] (pr : S) (f : Fin n→Expr S A) (y : Fin n→ZMod p)
    (M : Registers S A) (B : ℕ) (hM : BoundedLanguage.Bounded B M) (hP : M.scalar pr=p) (hB : 2*p≤B)
    (h : ∀ i,(f i).Good B M ∧ (f i).eval M=(y i).val) :
    (modSum pr (List.ofFn f)).Good B M ∧ (modSum pr (List.ofFn f)).eval M=(∑ i,y i).val := by
  have hf : List.Forall₂ (fun e v => e.Good B M ∧ e.eval M=v.val) (List.ofFn f) (List.ofFn y) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.ofFn_succ,List.ofFn_succ]
      exact .cons (h 0) (ih (fun i => f i.succ) (fun i => y i.succ) (fun i => h i.succ))
  simpa [List.sum_ofFn] using modSum_correct pr (List.ofFn f) (List.ofFn y) M B hM hP hB hf

end TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage.Expression
