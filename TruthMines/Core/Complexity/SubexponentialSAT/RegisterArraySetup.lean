module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterSetup

/-! Allocate actual zero buffers of the input-dependent lengths,
and form the fixed-width exponential-in-k but polynomial-in-n
clause-code capacity by k ordinary multiplications. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterSetup

open FiniteStackTM2.Structured

variable {S A : Type} [DecidableEq S] [DecidableEq A]

def fillZeros (r : RegisterArrayOps.Roles S) (a : A) (len : Source S) : RegCmd S A :=
  .seq (writes [(r 2,len),(r 1,.constant 0)]) (.seq (.clearArray a) (RegisterArrayOps.fillArray r a))

omit [DecidableEq A] in
theorem fillZeros_writesScalar (r : RegisterArrayOps.Roles S) (a : A) (len : Source S) (x : S)
    (h1 : r 1≠x) (h2 : r 2≠x) : ¬(fillZeros r a len : RegCmd S A).writesScalar x := by
  have hw := writes_writesScalar (A := A) [(r 2,len),(r 1,.constant 0)] x (by simp [h1,h2])
  simp [fillZeros,RegCmd.writesScalar,RegisterArrayOps.fillArray,hw,h2]

omit [DecidableEq A] in
theorem fillZeros_writesArray (r : RegisterArrayOps.Roles S) (a : A) (len : Source S) (b : A)
    (hne : a≠b) : ¬(fillZeros r a len).writesArray b := by
  simp [fillZeros,RegCmd.writesArray,RegisterArrayOps.fillArray,writes_writesArray,hne]

theorem fillZeros_exec (r : RegisterArrayOps.Roles S) (a : A) (len : Source S)
    (M : Registers S A) (B : ℕ) (hb : ∀ x, M.scalar x≤B)
    (hl : len.bounded B) (hA : (M.array a).length≤B) (hV : ∀ x∈M.array a,x≤B) :
    ∃ N t, t≤60*(B+3)^2 ∧ RegExec (fillZeros r a len) M N t ∧
      N.array a=List.replicate (len.value M) 0 ∧ (∀ x, N.scalar x≤B) := by
  obtain ⟨t,ht,h₁,hP⟩ := writes_exec (A := A) [(r 2,len),(r 1,.constant 0)] M B hb (by intro p hp; simp at hp; rcases hp with rfl|rfl; exact hl; simp [Source.bounded])
  let P := (M.setScalar (r 2) (len.value M)).setScalar (r 1) 0
  have h₁' : RegExec (writes [(r 2,len),(r 1,.constant 0)]) M P t := h₁
  let Q := P.setArray a []
  have h₂ := RegExec.clearArray P a
  obtain ⟨N,h₃,hNa,hN2⟩ := RegisterArrayOps.fillArray_exec r a Q
  have hQ1 : Q.scalar (r 1)=0 := by simp [Q,P]
  have hQ2 : Q.scalar (r 2)=len.value M := by
    simp [Q,P,Registers.scalar_set_ne _ (RegisterArrayOps.role_ne r (by decide : (2:Fin 3)≠1))]
  have hQa : Q.array a=[] := by simp [Q]
  rw [hQ1,hQ2] at h₃ hNa
  rw [hQa,List.append_nil] at hNa
  have hN (x : S) : N.scalar x≤B := by
    by_cases he : r 2=x
    · subst x; simp [hN2]
    · rw [h₃.scalar_preserved x (by simp [RegisterArrayOps.fillArray,RegCmd.writesScalar,he])]
      exact hP x
  refine ⟨N,_,?_,RegExec.seq h₁' (RegExec.seq h₂ h₃),hNa,hN⟩
  have hlen := (encodeCells_length_le_of_all_le _ B hV).trans (Nat.mul_le_mul_left _ hA)
  have hm := Source.value_le hb len hl
  change t≤10*(B+3)*3 at ht
  change t+((2*(encodeCells (M.array a)).length+1)+((5*0+5)*len.value M+1))≤60*(B+3)^2
  nlinarith

abbrev PowerRoles (S : Type) := Fin 4 ↪ S

omit [DecidableEq S] in
theorem pn (r : PowerRoles S) {i j : Fin 4} (h : i≠j) : r i≠r j := fun he => h (r.injective he)

omit [DecidableEq A] in
private theorem psn (M : Registers S A) (r : PowerRoles S) {i j : Fin 4} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (pn r h) _
attribute [local simp] psn

/-- base slot 0, accumulator 1, product scratch 2, zero countdown 3. -/
def powerSteps (r : PowerRoles S) : ℕ→RegCmd S A
  | 0 => .skip
  | k+1 => .seq (mulRegister (r 0) (r 1) (r 2) (r 3) (pn r (by decide)))
      (.seq (.copy (r 2) (r 1) (pn r (by decide))) (powerSteps r k))

omit [DecidableEq S] [DecidableEq A] in
theorem powerSteps_writesScalar (r : PowerRoles S) (k : ℕ) (x : S) (h : ∀ i : Fin 4, r i≠x) :
    ¬(powerSteps r k : RegCmd S A).writesScalar x := by
  induction k with
  | zero => simp [powerSteps,RegCmd.writesScalar]
  | succ k ih => simp [powerSteps,RegCmd.writesScalar,mulRegister,mulLoop,h 1,h 2,h 3,ih]

omit [DecidableEq S] [DecidableEq A] in
theorem powerSteps_writesArray (r : PowerRoles S) (k : ℕ) (a : A) :
    ¬(powerSteps r k : RegCmd S A).writesArray a := by
  induction k with
  | zero => simp [powerSteps,RegCmd.writesArray]
  | succ k ih => simp [powerSteps,RegCmd.writesArray,mulRegister,mulLoop,ih]

theorem powerSteps_exec (r : PowerRoles S) (k : ℕ) (M : Registers S A) (B b v : ℕ)
    (hB : ∀ x, M.scalar x≤B) (hb : 1≤b) (hpow : v*b^k≤B)
    (h0 : M.scalar (r 0)=b) (h1 : M.scalar (r 1)=v) (h3 : M.scalar (r 3)=0) :
    ∃ N t, t≤50*(B+3)^2*(k+1) ∧ RegExec (powerSteps r k) M N t ∧
      N.scalar (r 0)=b ∧ N.scalar (r 1)=v*b^k ∧ N.scalar (r 3)=0 ∧
      (∀ x, N.scalar x≤B) := by
  induction k generalizing M v with
  | zero => exact ⟨M,1,by simp; nlinarith,RegExec.skip M,h0,by simpa using h1,h3,hB⟩
  | succ k ih =>
    have hprod : v*b≤B := by
      have hh : v*b≤v*b*b^k := Nat.le_mul_of_pos_right _ (by positivity)
      rw [show v*b*b^k=v*b^(k+1) by rw [pow_succ]; ring] at hh
      exact hh.trans hpow
    let P := M.setScalar (r 2) (v*b)
    have h₁ := mulRegister_exec M (r 0) (r 1) (r 2) (r 3) (pn r (by decide)) (pn r (by decide))
      (pn r (by decide)) (pn r (by decide)) h3
    rw [h0,h1] at h₁
    let Q := P.setScalar (r 1) (v*b)
    have h₂ : RegExec (.copy (r 2) (r 1) (pn r (by decide))) P Q
        ((2*v+1)+(5*(v*b)+2)) := by
      simpa [P,Q,h1] using RegExec.copy P (r 2) (r 1) (pn r (by decide))
    have hQ (x : S) : Q.scalar x≤B := by
      by_cases h' : x=r 1
      · subst x; simp [Q,hprod]
      by_cases h'' : x=r 2
      · subst x; simp [Q,P,hprod]
      rw [Registers.scalar_set_ne _ h',Registers.scalar_set_ne _ h'']; exact hB x
    have hpow' : (v*b)*b^k≤B := by rwa [show v*b*b^k=v*b^(k+1) by rw [pow_succ]; ring]
    obtain ⟨N,t,ht,h₃,hN0,hN1,hN3,hN⟩ := ih Q (v*b) hQ hpow' (by simp [Q,P,h0])
      (by simp [Q]) (by simp [Q,P,h3])
    refine ⟨N,_,?_,RegExec.seq h₁ (RegExec.seq h₂ h₃),hN0,?_,hN3,hN⟩
    · have hbB := hB (r 0)
      have hvB := hB (r 1)
      have h2B := hB (r 2)
      rw [h0] at hbB; rw [h1] at hvB
      have he : (5*v+3)+(2*M.scalar (r 2)+1)+((7*b+5)*v+1)+((2*v+1)+(5*(v*b)+2))≤50*(B+3)^2 := by
        nlinarith [Nat.mul_le_mul hbB hvB]
      rw [show k+1+1=k+1+1 by rfl,Nat.mul_succ]
      omega
    · rwa [show v*b*b^k=v*b^(k+1) by rw [pow_succ]; ring] at hN1

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterSetup
