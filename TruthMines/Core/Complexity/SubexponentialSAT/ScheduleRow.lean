module

public import TruthMines.Core.Complexity.SubexponentialSAT.RadixPack
public import TruthMines.Core.Complexity.SubexponentialSAT.ModularRegister
public import TruthMines.Core.Complexity.SubexponentialSAT.BoundedLoops

/-! Evaluate a genuine binary seed row on a native dense index. The
index quotient is divided by two at each position; no large lookup
or nonuniform seed evaluation is used. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.ScheduleRow

open FiniteStackTM2.Structured BoundedLanguage RegisterBinary ModularRegister Finset
open scoped BigOperators

variable {S A : Type} [DecidableEq S] [DecidableEq A]

abbrev Roles (S : Type) := Fin 11 ↪ S

omit [DecidableEq S] in
theorem ne (r : Roles S) {i j : Fin 11} (h : i≠j) : r i≠r j := fun he => h (r.injective he)

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 11} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

def rowPartial {d : ℕ} (row : Fin d→ZMod 2) (n i : ℕ) : ZMod 2 :=
  ∑ j : Fin d,if j.val < i then row j * ((n/2^j.val%2 : ℕ) : ZMod 2) else 0

theorem rowPartial_succ {d : ℕ} (row : Fin d→ZMod 2) (n i : ℕ) (hi : i < d) :
    rowPartial row n (i+1)=rowPartial row n i+row ⟨i,hi⟩*((n/2^i%2 : ℕ) : ZMod 2) := by
  classical
  unfold rowPartial
  have he : (univ.filter fun j : Fin d => j.val < i+1)=
      insert (⟨i,hi⟩ : Fin d) (univ.filter fun j : Fin d => j.val < i) := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
    omega
  rw [← Finset.sum_filter,← Finset.sum_filter,he,Finset.sum_insert (by simp)]
  exact add_comm _ _

theorem rowPartial_full {d : ℕ} (row : Fin d→ZMod 2) (n : Fin (2^d)) :
    rowPartial row n.val d=binaryDot row (binaryIndex d n) := by
  simp [rowPartial,binaryDot,binaryIndex]

-- position, countdown, one, two, remaining quotient, row offset,
-- seed index, index bit, row bit, product, parity accumulator
def step (r : Roles S) (a : A) : BoundedLanguage.Cmd S A :=
  .seq (.assign .add (r 6) (r 5) (r 0))
    (.seq (.get a (r 6) (r 8) (ne r (by decide)))
      (.seq (.assign .mod (r 7) (r 4) (r 3))
        (.seq (.assign .div (r 4) (r 4) (r 3))
          (.seq (.assign .mul (r 9) (r 7) (r 8))
            (.seq (.assign .add (r 10) (r 10) (r 9))
              (.assign .mod (r 10) (r 10) (r 3)))))))

structure Data (r : Roles S) (a : A) (M : Registers S A) (B d n i off : ℕ)
    (row : Fin d→ZMod 2) : Prop where
  bounded : Bounded B M
  length : off+d ≤ (M.array a).length
  entries : ∀ j : Fin d,(M.array a)[off+j.val]?.getD 0=(row j).val
  one : M.scalar (r 2)=1
  two : M.scalar (r 3)=2
  quotient : M.scalar (r 4)=n/2^i
  offset : M.scalar (r 5)=off
  accumulator : M.scalar (r 10)=(rowPartial row n i).val

omit [DecidableEq S] [DecidableEq A] in
theorem step_writesScalar (r : Roles S) (a : A) (x : S)
    (h4 : r 4≠x) (h6 : r 6≠x) (h7 : r 7≠x) (h8 : r 8≠x) (h9 : r 9≠x) (h10 : r 10≠x) :
    ¬(step r a).writesScalar x := by
  simp [step,BoundedLanguage.Cmd.writesScalar,h4,h6,h7,h8,h9,h10]

omit [DecidableEq S] [DecidableEq A] in
theorem step_writesArray (r : Roles S) (a b : A) : ¬(step r a).writesArray b := by
  simp [step,BoundedLanguage.Cmd.writesArray]

theorem step_exec (r : Roles S) (a : A) (M : Registers S A) (B d n i off : ℕ)
    (row : Fin d→ZMod 2) (hi : i < d) (hI : M.scalar (r 0)=i) (h : Data r a M B d n i off row) :
    ∃ N, BoundedLanguage.Exec B (step r a) M N 7 ∧ Data r a N B d n (i+1) off row := by
  let rb := (row ⟨i,hi⟩).val
  let xb := n/2^i%2
  let acc := (rowPartial row n i).val
  let P₁ := M.setScalar (r 6) (off+i)
  let P₂ := P₁.setScalar (r 8) rb
  let P₃ := P₂.setScalar (r 7) xb
  let P₄ := P₃.setScalar (r 4) (n/2^(i+1))
  let P₅ := P₄.setScalar (r 9) (xb*rb)
  let P₆ := P₅.setScalar (r 10) (acc+xb*rb)
  let N := P₆.setScalar (r 10) ((acc+xb*rb)%2)
  have hB : 2 ≤ B := h.two ▸ h.bounded.scalar (r 3)
  have hL := h.bounded.length a
  have hpos : off+i < (M.array a).length := by have := h.length; omega
  have hRb : rb < 2 := ZMod.val_lt _
  have hXb : xb < 2 := Nat.mod_lt _ (by decide)
  have hacc : acc < 2 := ZMod.val_lt _
  have hProd : xb*rb ≤ 1 := by
    exact Nat.mul_le_mul (by omega : xb ≤ 1) (by omega : rb ≤ 1)
  have hQ : n/2^i ≤ B := h.quotient ▸ h.bounded.scalar (r 4)
  have hquot : (n/2^i)/2=n/2^(i+1) := by rw [Nat.div_div_eq_div_mul,pow_succ]
  have hP₁ : Bounded B P₁ := h.bounded.setScalar _ _ (by omega)
  have hP₂ : Bounded B P₂ := hP₁.setScalar _ _ (by omega)
  have hP₃ : Bounded B P₃ := hP₂.setScalar _ _ (by omega)
  have hP₄ : Bounded B P₄ := hP₃.setScalar _ _ (by rw [← hquot]; exact (Nat.div_le_self _ _).trans hQ)
  have hP₅ : Bounded B P₅ := hP₄.setScalar _ _ (by omega)
  have hP₆ : Bounded B P₆ := hP₅.setScalar _ _ (by omega)
  have hN : Bounded B N := hP₆.setScalar _ _ ((Nat.mod_lt _ (by decide)).le.trans hB)
  have h₁ : BoundedLanguage.Exec B (.assign .add (r 6) (r 5) (r 0)) M P₁ 1 := by
    simpa [P₁,Op.eval,h.offset,hI] using BoundedLanguage.Exec.assign M .add (r 6) (r 5) (r 0) h.bounded
  have hpos' : P₁.scalar (r 6) < (P₁.array a).length := by simpa [P₁] using hpos
  have hRow : (M.array a)[off+i]'hpos=rb := by
    simpa [rb,List.getElem?_eq_getElem hpos] using h.entries ⟨i,hi⟩
  have h₂ : BoundedLanguage.Exec B (.get a (r 6) (r 8) (ne r (by decide))) P₁ P₂ 1 := by
    simpa [P₁,P₂,hRow] using BoundedLanguage.Exec.get P₁ a (r 6) (r 8) (ne r (by decide)) hP₁ hpos'
  have h₃ : BoundedLanguage.Exec B (.assign .mod (r 7) (r 4) (r 3)) P₂ P₃ 1 := by
    simpa [P₁,P₂,P₃,Op.eval,h.quotient,h.two,xb] using BoundedLanguage.Exec.assign P₂ .mod (r 7) (r 4) (r 3) hP₂
  have h₄ : BoundedLanguage.Exec B (.assign .div (r 4) (r 4) (r 3)) P₃ P₄ 1 := by
    simpa [P₁,P₂,P₃,P₄,Op.eval,h.quotient,h.two,hquot] using BoundedLanguage.Exec.assign P₃ .div (r 4) (r 4) (r 3) hP₃
  have h₅ : BoundedLanguage.Exec B (.assign .mul (r 9) (r 7) (r 8)) P₄ P₅ 1 := by
    simpa [P₂,P₃,P₄,P₅,Op.eval] using BoundedLanguage.Exec.assign P₄ .mul (r 9) (r 7) (r 8) hP₄
  have h₆ : BoundedLanguage.Exec B (.assign .add (r 10) (r 10) (r 9)) P₅ P₆ 1 := by
    simpa [P₁,P₂,P₃,P₄,P₅,P₆,Op.eval,h.accumulator,acc] using BoundedLanguage.Exec.assign P₅ .add (r 10) (r 10) (r 9) hP₅
  have h₇ : BoundedLanguage.Exec B (.assign .mod (r 10) (r 10) (r 3)) P₆ N 1 := by
    simpa [P₁,P₂,P₃,P₄,P₅,P₆,N,Op.eval,h.two] using BoundedLanguage.Exec.assign P₆ .mod (r 10) (r 10) (r 3) hP₆
  have hacc' : (acc+xb*rb)%2=(rowPartial row n (i+1)).val := by
    have he : ((acc+xb*rb : ℕ) : ZMod 2)=rowPartial row n (i+1) := by
      rw [Nat.cast_add,Nat.cast_mul,rowPartial_succ _ _ _ hi]
      simp [acc,xb,rb,mul_comm]
    simpa only [ZMod.val_natCast] using congrArg ZMod.val he
  exact ⟨N,BoundedLanguage.Exec.seq h₁ (BoundedLanguage.Exec.seq h₂ (BoundedLanguage.Exec.seq h₃
    (BoundedLanguage.Exec.seq h₄ (BoundedLanguage.Exec.seq h₅ (BoundedLanguage.Exec.seq h₆ h₇))))),
    ⟨hN,h.length,h.entries,by simp [N,P₆,P₅,P₄,P₃,P₂,P₁,h.one],
      by simp [N,P₆,P₅,P₄,P₃,P₂,P₁,h.two],by simp [N,P₆,P₅,P₄],
      by simp [N,P₆,P₅,P₄,P₃,P₂,P₁,h.offset],by simp [N,hacc']⟩⟩

def loop (r : Roles S) (a : A) : BoundedLanguage.Cmd S A :=
  BoundedLanguage.forRange (r 0) (r 1) (r 2) (step r a)

theorem loop_exec (r : Roles S) (a : A) (M : Registers S A) (B d n off : ℕ)
    (row : Fin d→ZMod 2) (hI : M.scalar (r 0)=0) (hR : M.scalar (r 1)=d) (h : Data r a M B d n 0 off row) :
    ∃ N t,t ≤ 10*d+1 ∧ BoundedLanguage.Exec B (loop r a) M N t ∧ Data r a N B d n d off row := by
  let I (i : ℕ) (N : Registers S A) := Data r a N B d n i off row
  have hdB : d ≤ B := by have := h.length; have := h.bounded.length a; omega
  have hbody : ∀ i < d,∀ M : Registers S A,M.scalar (r 0)=i → M.scalar (r 1)=d-i →
      M.scalar (r 2)=1 → Bounded B M → I i M →
      ∃ N t,t ≤ 7 ∧ BoundedLanguage.Exec B (step r a) M N t ∧ Bounded B N ∧
        I (i+1) ((N.setScalar (r 0) (i+1)).setScalar (r 1) (d-(i+1))) := by
    intro i hi M hi' hr ho hb hd
    obtain ⟨N,hN,hDat⟩ := step_exec r a M B d n i off row hi hi' hd
    have hU := (hDat.bounded.setScalar (r 0) (i+1) (by omega)).setScalar (r 1) (d-(i+1)) (by omega)
    exact ⟨N,7,le_rfl,hN,hDat.bounded,⟨hU,hDat.length,hDat.entries,by simp [hDat.one],
      by simp [hDat.two],by simp [hDat.quotient],by simp [hDat.offset],by simp [hDat.accumulator]⟩⟩
  have hframe (i : Fin 11) (h4 : i≠4) (h6 : i≠6) (h7 : i≠7) (h8 : i≠8) (h9 : i≠9) (h10 : i≠10) :
      ¬(step r a).writesScalar (r i) := step_writesScalar r a _ (ne r h4.symm) (ne r h6.symm)
      (ne r h7.symm) (ne r h8.symm) (ne r h9.symm) (ne r h10.symm)
  obtain ⟨N,t,ht,hN,_,_,_,_,hD⟩ := BoundedLanguage.forRange_exec (r 0) (r 1) (r 2)
    (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (step r a) B d 7 hdB I
    (hframe 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hframe 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hframe 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    hbody M 0 (by omega) hI (by simpa) h.one h.bounded h
  exact ⟨N,t,by simpa using ht,hN,hD⟩

end TruthMines.Core.Complexity.SubexponentialSAT.ScheduleRow
