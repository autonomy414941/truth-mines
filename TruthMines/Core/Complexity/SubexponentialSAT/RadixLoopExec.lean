module

public import TruthMines.Core.Complexity.SubexponentialSAT.RadixTickExec
public import TruthMines.Core.Complexity.SubexponentialSAT.RadixScan

/-! Complete actual radix scan and reusable successor. The compiled
execution inspects at most the length of the current word. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RadixMachine

open FiniteStackTM2.Structured BoundedLanguage

variable {S A : Type} [DecidableEq S] [DecidableEq A]

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 9} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

def scan (r : Roles S) (a : A) : BoundedLanguage.Cmd S A :=
  BoundedLanguage.forRange (r 0) (r 1) (r 6) (tick r a)

theorem scan_exec (r : Roles S) (a : A) (M : Registers S A) (B q D : ℕ) (hq : 1<q)
    (s : WordState) (hD : s.digits.length=D) (hDB : D≤B)
    (hi : M.scalar (r 0)=0) (hr : M.scalar (r 1)=D) (h : Data r a M B q s) :
    ∃ N t, t≤13*D+1 ∧ BoundedLanguage.Exec B (scan r a) M N t ∧
      Data r a N B q (ticks q 0 s D) := by
  let P (i : ℕ) (M : Registers S A) := Data r a M B q (ticks q 0 s i)
  have hbody : ∀ i<D, ∀ M : Registers S A, M.scalar (r 0)=i → M.scalar (r 1)=D-i →
      M.scalar (r 6)=1 → Bounded B M → P i M →
      ∃ N t, t≤10 ∧ BoundedLanguage.Exec B (tick r a) M N t ∧ Bounded B N ∧
        P (i+1) ((N.setScalar (r 0) (i+1)).setScalar (r 1) (D-(i+1))) := by
    intro i hi M hI hR hO hM hP
    have hl := (ticks_valid q 0 hq s h.valid i (by rw [hD]; omega)).2.1
    obtain ⟨N,t,ht,h₁,hN⟩ := tick_exec r a M B q hq (ticks q 0 s i) i (by rw [hl,hD]; exact hi) hI hP
    have hN' : Data r a N B q (ticks q 0 s (i+1)) := by simpa [ticks] using hN
    let U := (N.setScalar (r 0) (i+1)).setScalar (r 1) (D-(i+1))
    have hU : Bounded B U := (hN'.bounded.setScalar _ _ (by omega)).setScalar _ _ (by omega)
    refine ⟨N,t,ht,h₁,hN'.bounded,⟨hU,hN'.digits,?_,?_,?_,?_,hN'.valid,hN'.capacity⟩⟩ <;>
      simp [hN'.free,hN'.done,hN'.radix,hN'.one]
  have hframe (i : Fin 9) (h2 : i≠2) (h3 : i≠3) (h4 : i≠4) (h7 : i≠7) (h8 : i≠8) :
      ¬(tick r a).writesScalar (r i) :=
    tick_writesScalar r a _ (ne r h2.symm) (ne r h3.symm) (ne r h4.symm) (ne r h7.symm) (ne r h8.symm)
  obtain ⟨N,t,ht,hN,_,_,_,_,hP⟩ := BoundedLanguage.forRange_exec (r 0) (r 1) (r 6)
    (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (tick r a) B D 10 hDB P
    (hframe 0 (by decide) (by decide) (by decide) (by decide) (by decide))
    (hframe 1 (by decide) (by decide) (by decide) (by decide) (by decide))
    (hframe 6 (by decide) (by decide) (by decide) (by decide) (by decide))
    hbody M 0 (by omega) hi (by simpa) h.one h.bounded h
  exact ⟨N,t,by simpa using ht,hN,hP⟩

def prepare (r : Roles S) (len : S) (hne : len≠r 1) : BoundedLanguage.Cmd S A :=
  .seq (.const (r 0) 0) (.seq (.copy len (r 1) hne) (.const (r 4) 0))

def next (r : Roles S) (a : A) (len : S) (hne : len≠r 1) : BoundedLanguage.Cmd S A :=
  .seq (prepare r len hne) (scan r a)

omit [DecidableEq S] [DecidableEq A] in
theorem next_writesScalar (r : Roles S) (a : A) (len x : S) (hne : len≠r 1) (h : ∀ i : Fin 9,r i≠x) :
    ¬(next r a len hne).writesScalar x := by
  have ht := tick_writesScalar r a x (h 2) (h 3) (h 4) (h 7) (h 8)
  simp [next,prepare,scan,BoundedLanguage.forRange,BoundedLanguage.Cmd.writesScalar,h 0,h 1,h 4,ht]

omit [DecidableEq S] [DecidableEq A] in
theorem next_writesArray (r : Roles S) (a b : A) (len : S) (hne : len≠r 1) (hab : a≠b) :
    ¬(next r a len hne).writesArray b := by
  simp [next,prepare,scan,BoundedLanguage.forRange,BoundedLanguage.Cmd.writesArray,tick_writesArray r a b hab]

/-- The output state is an exact finite-word successor, or reports
exhaustion after clearing a maximal word. -/
theorem next_exec (r : Roles S) (a : A) (len : S) (hne : ∀ i : Fin 9,r i≠len)
    (M : Registers S A) (B q D R : ℕ) (hq : 1<q) (hDB : D≤B)
    (xs : List ℕ) (hD : xs.length=D) (hL : M.scalar len=D) (hR : radixWeight xs≤R)
    (h : Data r a M B q ⟨xs,R-radixWeight xs,true⟩) :
    ∃ N t, t≤13*D+4 ∧ BoundedLanguage.Exec B (next r a len (hne 1).symm) M N t ∧
      match radixSuccessor q (R-radixWeight xs) xs with
      | none => Data r a N B q ⟨List.replicate D 0,R,false⟩
      | some (ys,r') => Data r a N B q ⟨ys,r',true⟩ := by
  let P := M.setScalar (r 0) 0
  let Q := P.setScalar (r 1) D
  let U := Q.setScalar (r 4) 0
  have hP : Bounded B P := h.bounded.setScalar _ _ (by omega)
  have hQ : Bounded B Q := hP.setScalar _ _ hDB
  have hU : Bounded B U := hQ.setScalar _ _ (by omega)
  have h₁ := BoundedLanguage.Exec.const M (r 0) 0 h.bounded (by omega)
  have h₂ : BoundedLanguage.Exec B (.copy len (r 1) (hne 1).symm) P Q 1 := by
    simpa [P,Q,Registers.scalar_set_ne _ (hne 0).symm,hL] using BoundedLanguage.Exec.copy P len (r 1) (hne 1).symm hP
  have h₃ := BoundedLanguage.Exec.const Q (r 4) 0 hQ (by omega)
  have hData : Data r a U B q ⟨xs,R-radixWeight xs,false⟩ :=
    ⟨hU,h.digits,by simp [U,Q,P,h.free],by simp [U],by simp [U,Q,P,h.radix],
      by simp [U,Q,P,h.one],h.valid,h.capacity⟩
  obtain ⟨N,t,ht,h₄,hN⟩ := scan_exec r a U B q D hq ⟨xs,R-radixWeight xs,false⟩ hD hDB
    (by simp [U,Q,P]) (by simp [U,Q]) hData
  refine ⟨N,3+t,by omega,BoundedLanguage.Exec.seq (BoundedLanguage.Exec.seq h₁ (BoundedLanguage.Exec.seq h₂ h₃)) h₄,?_⟩
  have he := ticks_eq_successor q hq [] xs h.valid (R-radixWeight xs)
  simp only [List.length_nil,List.nil_append] at he
  rw [hD] at he
  rw [he] at hN
  cases hs : radixSuccessor q (R-radixWeight xs) xs with
  | none => simpa [hs,Nat.sub_add_cancel hR] using hN
  | some pair => rcases pair with ⟨ys,f⟩; simpa [hs] using hN

end TruthMines.Core.Complexity.SubexponentialSAT.RadixMachine
