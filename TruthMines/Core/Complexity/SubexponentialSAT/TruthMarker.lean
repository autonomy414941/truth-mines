module

public import TruthMines.Core.Complexity.SubexponentialSAT.ExpressionArraySpec
public import TruthMines.Core.Complexity.SubexponentialSAT.ClauseTruthScan

/-! Actual clause-truth marker scan at a given binary assignment. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.TruthMarker

open FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary
open BoundedLanguage Sparsification

variable {S A : Type} [DecidableEq S] [DecidableEq A]

abbrev Roles (S : Type) := Fin 6 ↪ S
-- index, remainder, one, 2*d (literal capacity), two, test bit

omit [DecidableEq S] in
theorem ne (r : Roles S) {i j : Fin 6} (h : i≠j) : r i≠r j := fun he => h (r.injective he)

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 6} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

private theorem bool_le (b : Bool) : b.toNat≤1 := by cases b <;> decide

def lit (r : Roles S) : Expr S A := .binary .mod (.reg (r 0)) (.reg (r 3))
def varIndex (r : Roles S) : Expr S A := .binary .div (lit r) (.reg (r 4))
def signBit (r : Roles S) : Expr S A := .binary .mod (lit r) (.reg (r 4))
def factorIndex (r : Roles S) : Expr S A := .binary .div (.reg (r 0)) (.reg (r 3))
def test (r : Roles S) (bits assignment : A) : Expr S A :=
  .binary .mul (.lookup bits (.reg (r 0))) (.binary .eq (.lookup assignment (varIndex r)) (signBit r))

def step (r : Roles S) (bits assignment flags : A) : Stmt S A :=
  .seq (.set (r 5) (test r bits assignment))
    (.ifNonzero (r 5) (.put flags (factorIndex r) (.constant 1)) .skip)

structure Data {d k : ℕ} (hd : 0 < d) (r : Roles S) (bits assignment flags : A)
    (G : ClauseFamily (Fin d×Bool)) (x : Fin d→Bool) (M : Registers S A) (B j : ℕ) : Prop where
  bounded : Bounded B M
  bitData : ArraySpec (fun i => (rectActive (k:=k) G i).toNat) (M.array bits)
  assignmentData : ArraySpec (fun i => (x i).toNat) (M.array assignment)
  flagData : ArraySpec (fun c : Fin ((clauseBase (2*d))^k) => if truthPrefix (k:=k) hd G x j c then 1 else 0) (M.array flags)
  literals : M.scalar (r 3)=2*d
  one : M.scalar (r 2)=1
  two : M.scalar (r 4)=2

omit [DecidableEq S] [DecidableEq A] in
theorem test_eval {d k : ℕ} (hd : 0 < d) (r : Roles S) (bits assignment flags : A)
    (G : ClauseFamily (Fin d×Bool)) (x : Fin d→Bool) (M : Registers S A) (B j : ℕ)
    (hj : j < (clauseBase (2*d))^k*(2*d)) (hI : M.scalar (r 0)=j)
    (h : Data (k:=k) hd r bits assignment flags G x M B j) :
    (test r bits assignment).Good B M ∧ (test r bits assignment).eval M=(slotTruth hd G x ⟨j,hj⟩).toNat := by
  let i : Fin ((clauseBase (2*d))^k*(2*d)) := ⟨j,hj⟩
  let v := rectVariable hd i
  have hB : 2≤B := h.two ▸ h.bounded.scalar (r 4)
  have hlit : (lit (A:=A) r).eval M=j%(2*d) := by simp [lit,Expr.eval,Op.eval,hI,h.literals]
  have hv : (varIndex (A:=A) r).eval M=v.val := by simp [varIndex,lit,Expr.eval,Op.eval,hI,h.literals,h.two,v,rectVariable,i]
  have hs : (signBit (A:=A) r).eval M=(rectSign i).toNat := by
    have hm : j%(2*d)%2 < 2 := Nat.mod_lt _ (by decide)
    change M.scalar (r 0)%M.scalar (r 3)%M.scalar (r 4)=(rectSign i).toNat
    rw [hI,h.literals,h.two]
    by_cases he : j%(2*d)%2=1
    · simp [rectSign,i,he]
    · have hz : j%(2*d)%2=0 := by omega
      simp [rectSign,i,hz]
  have hlGood : (lit (A:=A) r).Good B M :=
    ⟨h.bounded.scalar _ ,h.bounded.scalar _,(Nat.mod_le _ _).trans (h.bounded.scalar _)⟩
  have hvGood : (varIndex (A:=A) r).Good B M :=
    ⟨hlGood,h.bounded.scalar _,by
      change (varIndex (A:=A) r).eval M≤B
      rw [hv]
      have hh := h.bounded.length assignment
      rw [h.assignmentData.length] at hh
      exact v.isLt.le.trans hh⟩
  have hsGood : (signBit (A:=A) r).Good B M :=
    ⟨hlGood,h.bounded.scalar _,by change (signBit (A:=A) r).eval M≤B; rw [hs]; have := bool_le (rectSign i); omega⟩
  obtain ⟨hbGood,hbVal⟩ := lookup_index M B bits (r 0) h.bounded h.bitData i hI
  have haVal : (Expr.lookup assignment (varIndex r)).eval M=(x v).toNat := by
    change (M.array assignment)[(varIndex r).eval M]?.getD 0=(x v).toNat
    rw [hv]
    exact h.assignmentData.value v
  have haGood : (Expr.lookup assignment (varIndex r)).Good B M := by
    refine ⟨hvGood,?_,?_⟩
    · rw [hv,h.assignmentData.length]; exact v.isLt
    · rw [haVal]; have := bool_le (x v); omega
  have hEq : (Expr.binary .eq (.lookup assignment (varIndex r)) (signBit r)).eval M=
      (x v==rectSign i).toNat := by
    change Op.eval .eq ((Expr.lookup assignment (varIndex r)).eval M) ((signBit r).eval M)=_
    rw [haVal,hs]
    cases x v <;> cases rectSign i <;> decide
  have hVal : (test r bits assignment).eval M=(slotTruth hd G x i).toNat := by
    change ((Expr.lookup bits (.reg (r 0))).eval M) *
      ((Expr.binary .eq (.lookup assignment (varIndex r)) (signBit r)).eval M)=_
    rw [hbVal,hEq]
    unfold slotTruth
    cases rectActive (k:=k) G i <;> cases (x v==rectSign i) <;> rfl
  refine ⟨⟨hbGood,⟨haGood,hsGood,?_⟩,?_⟩,hVal⟩
  · change (Expr.binary .eq (.lookup assignment (varIndex r)) (signBit r)).eval M≤B
    rw [hEq]
    have := bool_le (x v==rectSign i)
    omega
  · change (test r bits assignment).eval M≤B
    rw [hVal]
    have := bool_le (slotTruth hd G x i)
    omega

theorem step_run {d k : ℕ} (hd : 0 < d) (r : Roles S) (bits assignment flags : A)
    (hfb : flags≠bits) (hfa : flags≠assignment)
    (G : ClauseFamily (Fin d×Bool)) (x : Fin d→Bool) (M : Registers S A) (B j : ℕ)
    (hj : j < (clauseBase (2*d))^k*(2*d)) (hI : M.scalar (r 0)=j)
    (hRem : M.scalar (r 1)=(clauseBase (2*d))^k*(2*d)-j)
    (h : Data (k:=k) hd r bits assignment flags G x M B j) :
    ∃ N t,t≤30 ∧ Run B (step r bits assignment flags) M N t ∧
      N.scalar (r 0)=j ∧ N.scalar (r 1)=(clauseBase (2*d))^k*(2*d)-j ∧
      Data (k:=k) hd r bits assignment flags G x N B (j+1) := by
  let i : Fin ((clauseBase (2*d))^k*(2*d)) := ⟨j,hj⟩
  let c := rectFactor hd i
  let P := M.setScalar (r 5) (slotTruth hd G x i).toNat
  obtain ⟨hg,hv⟩ := test_eval hd r bits assignment flags G x M B j hj hI h
  have h₁ : Run B (.set (r 5) (test r bits assignment)) M P ((test r bits assignment).slots+1) := by
    simpa only [P,hv] using Run.set M (r 5) _ hg
  have hP := h₁.bounded h.bounded
  have hc : (factorIndex (A:=A) r).eval P=c.val := by simp [factorIndex,Expr.eval,Op.eval,P,hI,h.literals,c,rectFactor,i]
  by_cases ht : slotTruth hd G x i=true
  · let N := P.setArray flags ((M.array flags).set c.val 1)
    have hgI : (factorIndex (A:=A) r).Good B P :=
      ⟨hP.scalar _,hP.scalar _,(Nat.div_le_self _ _).trans (hP.scalar _)⟩
    have hgV : (Expr.constant 1 : Expr S A).Good B P := by exact h.one ▸ h.bounded.scalar (r 2)
    have hi : (factorIndex (A:=A) r).eval P < (P.array flags).length := by
      change (factorIndex (A:=A) r).eval P < (M.array flags).length
      rw [hc,h.flagData.length]; exact c.isLt
    have h₂ : Run B (.put flags (factorIndex r) (.constant 1)) P N ((factorIndex (A:=A) r).slots+(1+1)) := by
      simpa [N,P,hc,Expr.eval,Expr.slots] using Run.put P flags (factorIndex r) (.constant 1) hgI hgV hi
    refine ⟨N,_,?_,Run.seq h₁ (Run.ifTrue (by simp [P,ht]) h₂),by simp [N,P,hI],
      by simp [N,P,hRem],⟨h₂.bounded hP,?_,?_,?_,by simp [N,P,h.literals],by simp [N,P,h.one],by simp [N,P,h.two]⟩⟩
    · norm_num [test,varIndex,lit,signBit,factorIndex,Expr.slots]
    · simpa [N,P,Registers.array_set_ne _ hfb.symm] using h.bitData
    · simpa [N,P,Registers.array_set_ne _ hfa.symm] using h.assignmentData
    · have hSet := h.flagData.set c 1
      rw [show N.array flags=(M.array flags).set c.val 1 by simp [N]]
      apply hSet.congr
      intro a
      simp only [truthPrefix_succ hd G x j hj a]
      by_cases he : a=c
      · subst a; simp [c,i,ht]
      · have hh : rectFactor hd (⟨j,hj⟩ : Fin ((clauseBase (2*d))^k*(2*d)))≠a := Ne.symm he
        simp [he,hh]
  · refine ⟨P,_,?_,Run.seq h₁ (Run.ifFalse (by simp [P,ht]) (Run.skip P)),by simp [P,hI],
      by simp [P,hRem],⟨hP,h.bitData,h.assignmentData,?_,by simp [P,h.literals],by simp [P,h.one],by simp [P,h.two]⟩⟩
    · norm_num [test,varIndex,lit,signBit,Expr.slots]
    · apply h.flagData.congr
      intro a
      simp only [truthPrefix_succ hd G x j hj a]
      simp [show slotTruth hd G x (⟨j,hj⟩ : Fin ((clauseBase (2*d))^k*(2*d)))≠true from ht]

end TruthMines.Core.Complexity.SubexponentialSAT.TruthMarker
