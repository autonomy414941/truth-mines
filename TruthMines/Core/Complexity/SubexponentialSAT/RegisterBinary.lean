module

public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.RegisterDivision
public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.RegisterEquality
public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.StraightExecution

/-! Bounded arithmetic instructions used by the finite modular
counting machine. Every arithmetic action is lowered to ordinary
register commands with an explicit magnitude-dependent step bound. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterBinary

open FiniteStackTM2.Structured

inductive Op
  | add | sub | mul | div | mod | eq | le
  deriving DecidableEq

def Op.eval : Op → ℕ → ℕ → ℕ
  | .add => (·+·)
  | .sub => (·-·)
  | .mul => (·*·)
  | .div => (·/·)
  | .mod => (·%·)
  | .eq => fun x y => if x=y then 1 else 0
  | .le => fun x y => if x≤y then 1 else 0

theorem Op.eval_le (op : Op) (B x y : ℕ) (hx : x≤B) (hy : y≤B) :
    op.eval x y≤(B+1)^2 := by
  cases op <;> simp only [Op.eval]
  · nlinarith
  · exact (Nat.sub_le _ _).trans (by nlinarith)
  · exact (Nat.mul_le_mul hx hy).trans (by nlinarith)
  · exact (Nat.div_le_self _ _).trans (by nlinarith)
  · exact (Nat.mod_le _ _).trans (by nlinarith)
  · split <;> nlinarith
  · split <;> nlinarith

variable {S A : Type} [DecidableEq S] [DecidableEq A]

abbrev Roles (S : Type) := Fin 5 ↪ S

omit [DecidableEq S] in
theorem ne (r : Roles S) {i j : Fin 5} (h : i≠j) : r i≠r j := fun he => h (r.injective he)

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 5} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

/-- Operands in slots 0 and 1, output in slot 2, slots 3 and 4
scratch. A natural zero divisor has the usual total Nat semantics. -/
def core (r : Roles S) : Op → RegCmd S A
  | .add => .seq (.copy (r 0) (r 2) (ne r (by decide))) (.add (r 1) (r 2))
  | .sub => .seq (.copy (r 0) (r 2) (ne r (by decide))) (.sub (r 1) (r 2))
  | .mul => mulRegister (r 0) (r 1) (r 2) (r 3) (ne r (by decide))
  | .div => .ifNonzero (r 1) (RegisterDivision.divide r) .skip
  | .mod => .seq (.ifNonzero (r 1) (RegisterDivision.divide r) .skip) (.copy (r 0) (r 2) (ne r (by decide)))
  | .eq => markEQ (r 0) (r 1) (r 2) (r 3) (ne r (by decide)) (ne r (by decide))
  | .le => markGE (r 1) (r 0) (r 2) (r 3) (ne r (by decide))

omit [DecidableEq S] [DecidableEq A] in
theorem core_writesScalar (r : Roles S) (op : Op) (x : S) (h : ∀ i, r i≠x) :
    ¬ (core r op : RegCmd S A).writesScalar x := by
  cases op <;> simp [core,RegCmd.writesScalar,mulRegister,mulLoop,RegisterDivision.divide,
    RegisterDivision.loop,markGE,markEQ,h 0,h 2,h 3,h 4]

omit [DecidableEq S] [DecidableEq A] in
theorem core_writesArray (r : Roles S) (op : Op) (a : A) : ¬(core r op : RegCmd S A).writesArray a := by
  cases op <;> simp [core,RegCmd.writesArray,mulRegister,mulLoop,RegisterDivision.divide,
    RegisterDivision.loop,markGE,markEQ]

def coreCost (B : ℕ) : ℕ := 200*(B+3)^2

theorem division_exec (r : Roles S) (M : Registers S A) (B : ℕ)
    (hx : M.scalar (r 0)≤B) (hy : M.scalar (r 1)≤B)
    (h2 : M.scalar (r 2)=0) (h3 : M.scalar (r 3)=0) (h4 : M.scalar (r 4)=0) :
    ∃ N t, t≤100*(B+3)^2 ∧
      RegExec (.ifNonzero (r 1) (RegisterDivision.divide r) .skip) M N t ∧
      N.scalar (r 0)=M.scalar (r 0)%M.scalar (r 1) ∧
      N.scalar (r 1)=M.scalar (r 1) ∧
      N.scalar (r 2)=M.scalar (r 0)/M.scalar (r 1) ∧
      N.scalar (r 3)=0 ∧ N.scalar (r 4)=0 := by
  by_cases hp : M.scalar (r 1)=0
  · refine ⟨M,2,by nlinarith,RegExec.ifFalse hp (RegExec.skip M),?_,rfl,?_,h3,h4⟩
    · simp [hp]
    · simp [hp,h2]
  · obtain ⟨N,t,ht,hN,hxN,hyN,hq,hf,hs⟩ :=
      RegisterDivision.divide_exec r M (Nat.pos_of_ne_zero hp) h4 h3 h2
    refine ⟨N,1+t,?_,RegExec.ifTrue (Nat.pos_of_ne_zero hp) hN,hxN,hyN,hq,hf,hs⟩
    have ht' : t≤35*(2*B+3)*(B+1) := ht.trans (by gcongr; omega)
    nlinarith

private theorem all5 {f : Fin 5 → ℕ} {L : ℕ} (h0 : f 0≤L) (h1 : f 1≤L)
    (h2 : f 2≤L) (h3 : f 3≤L) (h4 : f 4≤L) : ∀ i, f i≤L := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

set_option maxHeartbeats 650000 in
/-- Actual bounded core execution. The only growing scalar is the
product or sum; quotient and remainder remain bounded by the dividend. -/
theorem core_exec (r : Roles S) (op : Op) (M : Registers S A) (B : ℕ)
    (hx : M.scalar (r 0)≤B) (hy : M.scalar (r 1)≤B)
    (h2 : M.scalar (r 2)=0) (h3 : M.scalar (r 3)=0) (h4 : M.scalar (r 4)=0) :
    ∃ N t, t≤coreCost B ∧ RegExec (core r op) M N t ∧
      N.scalar (r 2)=op.eval (M.scalar (r 0)) (M.scalar (r 1)) ∧
      (∀ i : Fin 5, N.scalar (r i)≤(B+1)^2) := by
  have hbound : ∀ i : Fin 5, M.scalar (r i)≤(B+1)^2 :=
    all5 (hx.trans (by nlinarith)) (hy.trans (by nlinarith)) (by simp [h2]) (by simp [h3]) (by simp [h4])
  cases op with
  | add =>
    let N := M.setScalar (r 2) (M.scalar (r 0)+M.scalar (r 1))
    let t := ((2*M.scalar (r 2)+1)+(5*M.scalar (r 0)+2))+(7*M.scalar (r 1)+3)
    refine ⟨N,t,?_,?_,by simp [N,Op.eval],?_⟩
    · dsimp [t,coreCost]; nlinarith
    · apply RegCmd.evalStraight_correct
      simp [core,RegCmd.evalStraight,N,t,Nat.add_comm]
    · apply all5 <;> simp [N] <;> nlinarith
  | sub =>
    let N := M.setScalar (r 2) (M.scalar (r 0)-M.scalar (r 1))
    let t := ((2*M.scalar (r 2)+1)+(5*M.scalar (r 0)+2))+(8*M.scalar (r 1)+3)
    refine ⟨N,t,?_,?_,by simp [N,Op.eval],?_⟩
    · dsimp [t,coreCost]; nlinarith
    · apply RegCmd.evalStraight_correct
      simp [core,RegCmd.evalStraight,N,t]
    · apply all5 <;> simp [N] <;> nlinarith [Nat.sub_le (M.scalar (r 0)) (M.scalar (r 1))]
  | mul =>
    have h := mulRegister_exec M (r 0) (r 1) (r 2) (r 3)
      (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) h3
    refine ⟨_,_,?_,h,by simp [Op.eval,Nat.mul_comm],?_⟩
    · have hm := Nat.mul_le_mul hx hy
      unfold coreCost; nlinarith
    · apply all5 <;> simp [h3,h4] <;>
        nlinarith [Nat.mul_le_mul hx hy]
  | div =>
    obtain ⟨N,t,ht,hN,hxN,hyN,hq,hf,hs⟩ := division_exec r M B hx hy h2 h3 h4
    refine ⟨N,t,by unfold coreCost; nlinarith,hN,hq,?_⟩
    apply all5 <;> simp [hxN,hyN,hq,hf,hs] <;>
      nlinarith [Nat.mod_le (M.scalar (r 0)) (M.scalar (r 1)),Nat.div_le_self (M.scalar (r 0)) (M.scalar (r 1))]
  | mod =>
    obtain ⟨P,t,ht,hP,hxP,hyP,hq,hf,hs⟩ := division_exec r M B hx hy h2 h3 h4
    let N := P.setScalar (r 2) (P.scalar (r 0))
    have h₁ := RegExec.copy P (r 0) (r 2) (ne r (by decide))
    refine ⟨N,t+((2*P.scalar (r 2)+1)+(5*P.scalar (r 0)+2)),?_,RegExec.seq hP h₁,?_,?_⟩
    · rw [hq,hxP]
      unfold coreCost
      nlinarith [Nat.mod_le (M.scalar (r 0)) (M.scalar (r 1)),Nat.div_le_self (M.scalar (r 0)) (M.scalar (r 1))]
    · simp [N,hxP,Op.eval]
    · apply all5 <;> simp [N,hxP,hyP,hf,hs] <;>
        nlinarith [Nat.mod_le (M.scalar (r 0)) (M.scalar (r 1))]
  | eq =>
    obtain ⟨t,ht,h⟩ := markEQ_exec M (r 0) (r 1) (r 2) (r 3)
      (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) h3
    refine ⟨_,t,by unfold coreCost; nlinarith,h,by simp [Op.eval],?_⟩
    intro i; by_cases hi : i=2
    · subst i; simp only [Registers.scalar_set_same]
      split <;> nlinarith
    exact (set_ne r _ hi _).symm ▸ hbound i
  | le =>
    obtain ⟨t,ht,h⟩ := markGE_exec M (r 1) (r 0) (r 2) (r 3)
      (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) h3
    refine ⟨_,t,by unfold coreCost; nlinarith,h,by simp [Op.eval],?_⟩
    intro i; by_cases hi : i=2
    · subst i; simp only [Registers.scalar_set_same]
      split <;> nlinarith
    exact (set_ne r _ hi _).symm ▸ hbound i

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterBinary
