module

public import TruthMines.Core.Complexity.SubexponentialSAT.BoundedLoops

/-! Compute an explicit binary code width and its power of two by
successive division. The final power is at most twice the input plus
two, so seed lengths and the seed family remain polynomial. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.BitWidth

open FiniteStackTM2.Structured BoundedLanguage RegisterBinary

variable {S A : Type} [DecidableEq S] [DecidableEq A]

abbrev Roles (S : Type) := Fin 5 ↪ S

omit [DecidableEq S] in
theorem ne (r : Roles S) {i j : Fin 5} (h : i≠j) : r i≠r j := fun he => h (r.injective he)

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 5} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

def step (r : Roles S) : BoundedLanguage.Cmd S A :=
  .seq (.assign .div (r 0) (r 0) (r 3))
    (.seq (.assign .add (r 1) (r 1) (r 4)) (.assign .mul (r 2) (r 2) (r 3)))

def loop (r : Roles S) : BoundedLanguage.Cmd S A := .whileNonzero (r 0) (step r)

structure Data (r : Roles S) (M : Registers S A) (B n w q : ℕ) : Prop where
  bounded : Bounded B M
  quotient : M.scalar (r 0)=q
  width : M.scalar (r 1)=w
  power : M.scalar (r 2)=2^w
  two : M.scalar (r 3)=2
  one : M.scalar (r 4)=1
  divEq : q=n/2^w
  sumBound : w+q≤n
  powerBound : 2^w≤2*(n+1)

theorem step_exec (r : Roles S) (M : Registers S A) (B n w q : ℕ)
    (hB : 2*(n+1)≤B) (hq : 0 < q) (h : Data r M B n w q) :
    ∃ N,BoundedLanguage.Exec B (step r) M N 3 ∧ Data r N B n (w+1) (q/2) := by
  let P := M.setScalar (r 0) (q/2)
  let Q := P.setScalar (r 1) (w+1)
  let N := Q.setScalar (r 2) (2^(w+1))
  have hw : 2^w≤n := by
    by_contra hh
    have hn : n < 2^w := by omega
    rw [h.divEq,Nat.div_eq_of_lt hn] at hq
    omega
  have hpow : 2^(w+1)≤2*(n+1) := by
    rw [pow_succ]
    omega
  have hsmall : q/2 < q := Nat.div_lt_self hq (by decide)
  have hsum : w+1+q/2≤n := by have := h.sumBound; omega
  have hP : Bounded B P := h.bounded.setScalar _ _ (by have := h.sumBound; omega)
  have hQ : Bounded B Q := hP.setScalar _ _ (by omega)
  have hN : Bounded B N := hQ.setScalar _ _ (hpow.trans hB)
  have h₁ : BoundedLanguage.Exec B (.assign .div (r 0) (r 0) (r 3)) M P 1 := by
    simpa [P,Op.eval,h.quotient,h.two] using BoundedLanguage.Exec.assign M .div (r 0) (r 0) (r 3) h.bounded
  have h₂ : BoundedLanguage.Exec B (.assign .add (r 1) (r 1) (r 4)) P Q 1 := by
    simpa [P,Q,Op.eval,h.width,h.one] using BoundedLanguage.Exec.assign P .add (r 1) (r 1) (r 4) hP
  have h₃ : BoundedLanguage.Exec B (.assign .mul (r 2) (r 2) (r 3)) Q N 1 := by
    simpa [P,Q,N,Op.eval,h.power,h.two,pow_succ] using BoundedLanguage.Exec.assign Q .mul (r 2) (r 2) (r 3) hQ
  exact ⟨N,BoundedLanguage.Exec.seq h₁ (BoundedLanguage.Exec.seq h₂ h₃),
    ⟨hN,by simp [N,Q,P],by simp [N,Q],by simp [N],by simp [N,Q,P,h.two],
      by simp [N,Q,P,h.one],by rw [h.divEq,Nat.div_div_eq_div_mul,pow_succ],hsum,hpow⟩⟩

theorem loop_exec (r : Roles S) (M : Registers S A) (B n w q : ℕ)
    (hB : 2*(n+1)≤B) (h : Data r M B n w q) :
    ∃ N t u,t≤4*q+1 ∧ BoundedLanguage.Exec B (loop r) M N t ∧ Data r N B n u 0 := by
  induction q using Nat.strong_induction_on generalizing M w with
  | h q ih =>
    by_cases he : q=0
    · subst q
      exact ⟨M,1,w,by simp,BoundedLanguage.Exec.whileFalse h.quotient,h⟩
    · have hq : 0 < q := by omega
      obtain ⟨P,hP,hDat⟩ := step_exec r M B n w q hB hq h
      obtain ⟨N,t,u,ht,hN,hD⟩ := ih (q/2) (Nat.div_lt_self hq (by decide)) P (w+1) hDat
      exact ⟨N,1+3+t,u,by have := Nat.div_lt_self hq (by decide : 1<2); omega,
        BoundedLanguage.Exec.whileTrue (by rw [h.quotient]; exact hq) hP hN,hD⟩

theorem initial_run (r : Roles S) (M : Registers S A) (B n : ℕ) (hB : 2*(n+1)≤B)
    (hM : Bounded B M) (hQ : M.scalar (r 0)=n) (hW : M.scalar (r 1)=0)
    (hP : M.scalar (r 2)=1) (hTwo : M.scalar (r 3)=2) (hOne : M.scalar (r 4)=1) :
    ∃ N t w,t≤4*n+1 ∧ BoundedLanguage.Exec B (loop r) M N t ∧ Bounded B N ∧
      N.scalar (r 1)=w ∧ N.scalar (r 2)=2^w ∧ n < 2^w ∧ 2^w≤2*(n+1) := by
  obtain ⟨N,t,w,ht,hN,hDat⟩ := loop_exec r M B n 0 n hB
    ⟨hM,hQ,hW,by simpa using hP,hTwo,hOne,by simp,by simp,by simp; omega⟩
  have hn : n < 2^w := by
    by_contra he
    have hle : 2^w≤n := by omega
    have hh := Nat.div_pos hle (by positivity : 0<2^w)
    rw [← hDat.divEq] at hh
    omega
  exact ⟨N,t,w,ht,hN,hDat.bounded,hDat.width,hDat.power,hn,hDat.powerBound⟩

end TruthMines.Core.Complexity.SubexponentialSAT.BitWidth
