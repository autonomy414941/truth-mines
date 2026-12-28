module

public import TruthMines.Core.Complexity.SubexponentialSAT.BoundedStraight
public import TruthMines.Core.Complexity.SubexponentialSAT.ClauseEncoding

/-! Bounded actual digit-membership routine for fixed-width clauses.
Each repeated division and equality check is a verified bounded
instruction in the native machine lowering. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.BoundedDigits

open FiniteStackTM2.Structured BoundedLanguage RegisterBinary

variable {S A : Type} [DecidableEq S] [DecidableEq A]

abbrev Roles (S : Type) := Fin 6 ↪ S

omit [DecidableEq S] in
theorem ne (r : Roles S) {i j : Fin 6} (h : i≠j) : r i≠r j := fun he => h (r.injective he)

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 6} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

-- quotient, base, query digit, found, current digit, equality flag
def step (r : Roles S) : BoundedLanguage.Cmd S A :=
  .seq (.assign .mod (r 4) (r 0) (r 1))
    (.seq (.assign .div (r 0) (r 0) (r 1))
      (.seq (.assign .eq (r 5) (r 4) (r 2))
        (.ifNonzero (r 5) (.const (r 3) 1) .skip)))

def steps (r : Roles S) : ℕ→BoundedLanguage.Cmd S A
  | 0 => .skip
  | k+1 => .seq (step r) (steps r k)

structure Data (r : Roles S) (M : Registers S A) (B b q x : ℕ) (found : Bool) : Prop where
  bounded : Bounded B M
  base : M.scalar (r 1)=b
  query : M.scalar (r 2)=q
  code : M.scalar (r 0)=x
  marker : M.scalar (r 3)=found.toNat

omit [DecidableEq S] [DecidableEq A] in
theorem steps_writesScalar (r : Roles S) (k : ℕ) (x : S) (h0 : r 0≠x) (h3 : r 3≠x)
    (h4 : r 4≠x) (h5 : r 5≠x) : ¬(steps r k : BoundedLanguage.Cmd S A).writesScalar x := by
  induction k with
  | zero => simp [steps,BoundedLanguage.Cmd.writesScalar]
  | succ k ih => simp [steps,step,BoundedLanguage.Cmd.writesScalar,h0,h3,h4,h5,ih]

omit [DecidableEq S] [DecidableEq A] in
theorem steps_writesArray (r : Roles S) (k : ℕ) (a : A) :
    ¬(steps r k : BoundedLanguage.Cmd S A).writesArray a := by
  induction k with
  | zero => simp [steps,BoundedLanguage.Cmd.writesArray]
  | succ k ih => simp [steps,step,BoundedLanguage.Cmd.writesArray,ih]

theorem step_exec (r : Roles S) (M : Registers S A) (B b q x : ℕ) (hB : 1≤B)
    (found : Bool) (h : Data r M B b q x found) :
    ∃ N, BoundedLanguage.Exec B (step r) M N 5 ∧ Data r N B b q (x/b) (found || decide (x%b=q)) := by
  let P := M.setScalar (r 4) (x%b)
  let Q := P.setScalar (r 0) (x/b)
  let U := Q.setScalar (r 5) (if x%b=q then 1 else 0)
  have hx : x≤B := h.code ▸ h.bounded.scalar (r 0)
  have hP : Bounded B P := h.bounded.setScalar _ _ ((Nat.mod_le _ _).trans hx)
  have hQ : Bounded B Q := hP.setScalar _ _ ((Nat.div_le_self _ _).trans hx)
  have hU : Bounded B U := hQ.setScalar _ _ (by split <;> omega)
  have h₁ : BoundedLanguage.Exec B (.assign .mod (r 4) (r 0) (r 1)) M P 1 := by
    simpa [P,Op.eval,h.code,h.base] using BoundedLanguage.Exec.assign M .mod (r 4) (r 0) (r 1) h.bounded
  have h₂ : BoundedLanguage.Exec B (.assign .div (r 0) (r 0) (r 1)) P Q 1 := by
    simpa [P,Q,Op.eval,h.code,h.base] using BoundedLanguage.Exec.assign P .div (r 0) (r 0) (r 1) hP
  have h₃ : BoundedLanguage.Exec B (.assign .eq (r 5) (r 4) (r 2)) Q U 1 := by
    simpa [P,Q,U,Op.eval,h.query] using BoundedLanguage.Exec.assign Q .eq (r 5) (r 4) (r 2) hQ
  by_cases he : x%b=q
  · let N := U.setScalar (r 3) 1
    have h₄ : BoundedLanguage.Exec B (.ifNonzero (r 5) (.const (r 3) 1) .skip) U N 2 :=
      BoundedLanguage.Exec.ifTrue (by simp [U,he]) (BoundedLanguage.Exec.const U (r 3) 1 hU hB)
    exact ⟨N,BoundedLanguage.Exec.seq h₁ (BoundedLanguage.Exec.seq h₂ (BoundedLanguage.Exec.seq h₃ h₄)),
      ⟨hU.setScalar _ _ hB,by simp [N,U,Q,P,h.base],by simp [N,U,Q,P,h.query],by simp [N,U,Q],
        by simp [N,he]⟩⟩
  · have h₄ : BoundedLanguage.Exec B (.ifNonzero (r 5) (.const (r 3) 1) .skip) U U 2 :=
      BoundedLanguage.Exec.ifFalse (by simp [U,he]) (BoundedLanguage.Exec.skip U)
    exact ⟨U,BoundedLanguage.Exec.seq h₁ (BoundedLanguage.Exec.seq h₂ (BoundedLanguage.Exec.seq h₃ h₄)),
      ⟨hU,by simp [U,Q,P,h.base],by simp [U,Q,P,h.query],by simp [U,Q],by simp [U,Q,P,h.marker,he]⟩⟩

theorem steps_exec (r : Roles S) (M : Registers S A) (B b q x k : ℕ) (hB : 1≤B)
    (found : Bool) (h : Data r M B b q x found) :
    ∃ N, BoundedLanguage.Exec B (steps r k) M N (5*k+1) ∧
      Bounded B N ∧ N.scalar (r 3)=(found || decide (q∈positionalDigits b k x)).toNat := by
  induction k generalizing M x found with
  | zero => exact ⟨M,by simp [steps]; exact BoundedLanguage.Exec.skip M,h.bounded,by simp [positionalDigits,h.marker]⟩
  | succ k ih =>
    obtain ⟨N,h₁,hN⟩ := step_exec r M B b q x hB found h
    obtain ⟨P,h₂,hPb,hP⟩ := ih N (x/b) (found || decide (x%b=q)) hN
    refine ⟨P,?_,hPb,?_⟩
    · have hh := BoundedLanguage.Exec.seq h₁ h₂
      simpa [steps,show 5*(k+1)+1=5+(5*k+1) by omega] using hh
    · by_cases he : x%b=q <;> by_cases hm : q∈positionalDigits b k (x/b) <;>
        simpa [positionalDigits,List.mem_cons,eq_comm,he,hm] using hP

end TruthMines.Core.Complexity.SubexponentialSAT.BoundedDigits
