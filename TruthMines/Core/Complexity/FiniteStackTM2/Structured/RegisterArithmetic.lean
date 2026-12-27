module

public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.RegisterLanguage
public import Mathlib.Tactic.Ring

/-! Scalar natural-number arithmetic programs, composed from the
verified register primitives. All costs are actual upper bounds on
the lowered finite-stack machine's symbol steps. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.FiniteStackTM2.Structured

variable {S A : Type} [DecidableEq S] [DecidableEq A]

omit [DecidableEq A] in
@[simp] theorem Registers.scalar_set_same (M : Registers S A) (r : S) (v : ℕ) :
    (M.setScalar r v).scalar r = v := by simp [Registers.setScalar]

omit [DecidableEq A] in
theorem Registers.scalar_set_ne (M : Registers S A) {r q : S} (h : q ≠ r) (v : ℕ) :
    (M.setScalar r v).scalar q = M.scalar q := by simp [Registers.setScalar,h]

omit [DecidableEq A] in
@[simp] theorem Registers.array_setScalar (M : Registers S A) (r : S) (v : ℕ) :
    (M.setScalar r v).array = M.array := rfl

omit [DecidableEq S] in
@[simp] theorem Registers.scalar_setArray (M : Registers S A) (a : A) (v : List ℕ) :
    (M.setArray a v).scalar = M.scalar := rfl

omit [DecidableEq A] in
@[simp] theorem Registers.setScalar_self (M : Registers S A) (r : S) :
    M.setScalar r (M.scalar r) = M := by cases M; simp [Registers.setScalar]

omit [DecidableEq A] in
@[simp] theorem Registers.setScalar_idem (M : Registers S A) (r : S) (x y : ℕ) :
    (M.setScalar r x).setScalar r y = M.setScalar r y := by
  cases M
  simp [Registers.setScalar]

omit [DecidableEq A] in
theorem Registers.setScalar_comm (M : Registers S A) {r q : S} (h : r ≠ q) (x y : ℕ) :
    (M.setScalar r x).setScalar q y = (M.setScalar q y).setScalar r x := by
  cases M
  simp [Registers.setScalar, Function.update_comm h]

/-- A fixed sequence of increments, whose count is part of the finite
program text, not an unbounded primitive. -/
def incMany (r : S) : ℕ → RegCmd S A
  | 0 => .skip
  | n+1 => .seq (.inc r) (incMany r n)

theorem incMany_exec (M : Registers S A) (r : S) (n : ℕ) :
    RegExec (incMany r n) M (M.setScalar r (M.scalar r+n)) (n+1) := by
  induction n generalizing M with
  | zero => simpa [incMany] using RegExec.skip M
  | succ n ih =>
      let N := M.setScalar r (M.scalar r+1)
      have h := RegExec.seq (RegExec.inc M r) (ih N)
      simpa [incMany, N, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

def setConstant (r : S) (n : ℕ) : RegCmd S A :=
  .seq (.clear r) (incMany r n)

theorem setConstant_exec (M : Registers S A) (r : S) (n : ℕ) :
    RegExec (setConstant r n) M (M.setScalar r n) (2*M.scalar r+1+(n+1)) := by
  have h := RegExec.seq (RegExec.clear M r) (incMany_exec (M.setScalar r 0) r n)
  simpa [setConstant] using h

/-- Add a fixed scalar into the destination as many times as indicated
by the separate countdown register. -/
def mulLoop (src counter dst : S) : RegCmd S A :=
  .whileNonzero counter (.seq (.add src dst) (.dec counter))

theorem mulLoop_exec (M : Registers S A) (src counter dst : S)
    (hsc : src ≠ counter) (hsd : src ≠ dst) (hcd : counter ≠ dst) :
    RegExec (mulLoop src counter dst) M
      ((M.setScalar counter 0).setScalar dst (M.scalar dst+M.scalar counter*M.scalar src))
      ((7*M.scalar src+5)*M.scalar counter+1) := by
  generalize hm : M.scalar counter = m
  induction m generalizing M with
  | zero =>
      have he : M.setScalar counter 0 = M := by rw [← hm, Registers.setScalar_self]
      rw [he, zero_mul, Nat.add_zero, Registers.setScalar_self]
      exact RegExec.whileFalse hm
  | succ m ih =>
      let M₁ := M.setScalar dst (M.scalar src+M.scalar dst)
      let M₂ := M₁.setScalar counter m
      have hm1c : M₁.scalar counter = m+1 := by
        rw [Registers.scalar_set_ne _ hcd, hm]
      have hm2c : M₂.scalar counter = m := by simp [M₂]
      have hm2s : M₂.scalar src = M.scalar src := by
        rw [Registers.scalar_set_ne _ hsc, Registers.scalar_set_ne _ hsd]
      have hm2d : M₂.scalar dst = M.scalar src+M.scalar dst := by
        rw [Registers.scalar_set_ne _ (Ne.symm hcd), Registers.scalar_set_same]
      have hr := ih M₂ hm2c
      have he : (M₂.setScalar counter 0).setScalar dst (M₂.scalar dst+m*M₂.scalar src) =
          (M.setScalar counter 0).setScalar dst (M.scalar dst+(m+1)*M.scalar src) := by
        rw [hm2s, hm2d]
        dsimp [M₂,M₁]
        rw [Registers.setScalar_idem, Registers.setScalar_comm M (Ne.symm hcd),
          Registers.setScalar_idem]
        rw [show M.scalar src+M.scalar dst+m*M.scalar src =
          M.scalar dst+(m+1)*M.scalar src by ring]
      rw [he, hm2s] at hr
      have hd : RegExec (.dec counter) M₁ M₂ 1 := by
        have h := RegExec.dec M₁ counter
        rw [hm1c, show m+1-1=m by omega] at h
        exact h
      have h := RegExec.whileTrue (show 0 < M.scalar counter by omega)
        (RegExec.seq (RegExec.add M src dst) hd) hr
      simpa only [mulLoop,
        show (7*M.scalar src+5)*(m+1)+1 =
          1+((7*M.scalar src+3)+1)+((7*M.scalar src+5)*m+1) by ring] using h

/-- Multiplication by repeated addition, with bounded unary inputs.
The countdown is restored to zero. The multiplier may coincide with the source or destination; the
repeated-addition source is distinct from the destination. -/
def mulRegister (src multiplier dst counter : S) (hm : multiplier ≠ counter) : RegCmd S A :=
  .seq (.copy multiplier counter hm)
    (.seq (.clear dst) (mulLoop src counter dst))

theorem mulRegister_exec (M : Registers S A) (src multiplier dst counter : S)
    (hsc : src ≠ counter) (hsd : src ≠ dst) (hmc : multiplier ≠ counter)
    (hcd : counter ≠ dst) (hc : M.scalar counter = 0) :
    RegExec (mulRegister src multiplier dst counter hmc) M
      (M.setScalar dst (M.scalar multiplier*M.scalar src))
      ((5*M.scalar multiplier+3)+(2*M.scalar dst+1)+((7*M.scalar src+5)*M.scalar multiplier+1)) := by
  let M₁ := M.setScalar counter (M.scalar multiplier)
  let M₂ := M₁.setScalar dst 0
  have h₁ := RegExec.copy M multiplier counter hmc
  rw [hc, mul_zero, zero_add] at h₁
  have h₁d : M₁.scalar dst = M.scalar dst := Registers.scalar_set_ne _ (Ne.symm hcd) _
  have h₂ := RegExec.clear M₁ dst
  rw [h₁d] at h₂
  have h₃ := mulLoop_exec M₂ src counter dst hsc hsd hcd
  have h2s : M₂.scalar src = M.scalar src := by
    rw [Registers.scalar_set_ne _ hsd, Registers.scalar_set_ne _ hsc]
  have h2c : M₂.scalar counter = M.scalar multiplier := by
    rw [Registers.scalar_set_ne _ hcd, Registers.scalar_set_same]
  have h2d : M₂.scalar dst = 0 := by simp [M₂]
  rw [h2s,h2c,h2d,zero_add] at h₃
  have he : (M₂.setScalar counter 0).setScalar dst (M.scalar multiplier*M.scalar src) =
      M.setScalar dst (M.scalar multiplier*M.scalar src) := by
    dsimp [M₂,M₁]
    rw [Registers.setScalar_comm _ (Ne.symm hcd)]
    simp only [Registers.setScalar_idem]
    rw [← hc, Registers.setScalar_self]
  rw [he] at h₃
  have h := RegExec.seq h₁ (RegExec.seq h₂ h₃)
  have ht : (1+(5*M.scalar multiplier+2))+((2*M.scalar dst+1)+
          ((7*M.scalar src+5)*M.scalar multiplier+1)) =
      (5*M.scalar multiplier+3)+(2*M.scalar dst+1)+((7*M.scalar src+5)*M.scalar multiplier+1) := by ring
  rw [ht] at h
  exact h

end TruthMines.Core.Complexity.FiniteStackTM2.Structured

