module

public import TruthMines.Core.Complexity.SubexponentialSAT.CoefficientTable
public import TruthMines.Core.Complexity.SubexponentialSAT.ModularExpressionFold

/-! Boolean guards of a summand are multiplied into its residue. Every
guard is bounded by one, including those on inactive physical slots. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage.Expression

open FiniteStackTM2.Structured RegisterBinary

variable {S A : Type}

def guardedTerm (e : Expr S A) : List (Expr S A)→Expr S A
  | [] => e
  | u::us => .binary .mul u (guardedTerm e us)

theorem guardedTerm_eval (e : Expr S A) (xs : List (Expr S A)) (M : Registers S A) :
    (guardedTerm e xs).eval M=(xs.map (Expr.eval M)).prod*e.eval M := by
  induction xs with
  | nil => simp [guardedTerm]
  | cons u us ih => simp [guardedTerm,Expr.eval,Op.eval,ih,mul_assoc]

theorem guardedTerm_good (e : Expr S A) (xs : List (Expr S A)) (M : Registers S A) (B p : ℕ)
    (he : e.Good B M) (hE : e.eval M < p) (hpB : p≤B)
    (hXs : ∀ x∈xs,x.Good B M ∧ x.eval M≤1) :
    (guardedTerm e xs).Good B M ∧ (guardedTerm e xs).eval M < p := by
  induction xs with
  | nil => exact ⟨he,hE⟩
  | cons u us ih =>
    obtain ⟨hu,hu1⟩ := hXs u (by simp)
    obtain ⟨hg,hv⟩ := ih (fun x hx => hXs x (by simp [hx]))
    have hle : u.eval M*(guardedTerm e us).eval M≤(guardedTerm e us).eval M :=
      (Nat.mul_le_mul_right _ hu1).trans_eq (one_mul _)
    exact ⟨⟨hu,hg,hle.trans (hv.le.trans hpB)⟩,hle.trans_lt hv⟩

theorem guardedTerm_zero (e : Expr S A) (xs : List (Expr S A)) (M : Registers S A)
    (x : Expr S A) (hx : x∈xs) (hZ : x.eval M=0) :
    (guardedTerm e xs).eval M=0 := by
  rw [guardedTerm_eval]
  have hh : 0∈xs.map (Expr.eval M) := List.mem_map.mpr ⟨x,hx,hZ⟩
  rw [List.prod_eq_zero hh,zero_mul]

theorem guardedTerm_one (e : Expr S A) (xs : List (Expr S A)) (M : Registers S A)
    (h : ∀ x∈xs,x.eval M=1) : (guardedTerm e xs).eval M=e.eval M := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    change u.eval M*(guardedTerm e us).eval M=e.eval M
    rw [h u (by simp),one_mul,ih (fun x hx => h x (by simp [hx]))]

end TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage.Expression
