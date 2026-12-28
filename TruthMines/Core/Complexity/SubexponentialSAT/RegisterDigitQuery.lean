module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterDigits
public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.StraightExecution

/-! A frame-preserving actual clause-membership subroutine. Source
code, base and query registers are separate from the nine scratch
roles. Every call initializes its scratch, so repeated use in scans is
sound. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterDigitQuery

open FiniteStackTM2.Structured RegisterDigits

variable {S A : Type} [DecidableEq S] [DecidableEq A]

abbrev Roles (S : Type) := Fin 12 ↪ S

omit [DecidableEq S] in
theorem ne (r : Roles S) {i j : Fin 12} (h : i ≠ j) : r i ≠ r j := fun he => h (r.injective he)

def digitRoles (r : Roles S) : RegisterDigits.Roles S :=
  ⟨fun i => r ⟨i.val,by omega⟩,fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 12 → ℕ) (r.injective h))⟩

omit [DecidableEq S] in
@[simp] theorem digitRoles_apply (r : Roles S) (i : Fin 9) :
    digitRoles r i = r ⟨i.val,by omega⟩ := rfl

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 12} (h : i ≠ j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i) = M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

def prepare (r : Roles S) : RegCmd S A :=
  .seq (.copy (r 9) (r 0) (ne r (by decide)))
  (.seq (.copy (r 10) (r 1) (ne r (by decide)))
  (.seq (.copy (r 11) (r 5) (ne r (by decide)))
  (.seq (.clear (r 2)) (.seq (.clear (r 3)) (.seq (.clear (r 4))
  (.seq (.clear (r 6)) (.seq (.clear (r 7)) (.clear (r 8)))))))))

def query (r : Roles S) (k : ℕ) : RegCmd S A :=
  .seq (prepare r) (containsDigits (digitRoles r) k)

omit [DecidableEq S] [DecidableEq A] in
theorem query_writesScalar (r : Roles S) (k : ℕ) (x : S)
    (hx : ∀ i : Fin 12, i.val < 9 → r i ≠ x) : ¬ (query r k : RegCmd S A).writesScalar x := by
  have hn (i : Fin 12) (hi : i.val < 9) := hx i hi
  have h0 := hn 0 (by decide); have h1 := hn 1 (by decide); have h2 := hn 2 (by decide)
  have h3 := hn 3 (by decide); have h4 := hn 4 (by decide); have h5 := hn 5 (by decide)
  have h6 := hn 6 (by decide); have h7 := hn 7 (by decide); have h8 := hn 8 (by decide)
  have hs : ¬ (prepare r : RegCmd S A).writesScalar x := by
    simp [prepare,RegCmd.writesScalar,h0,h1,h2,h3,h4,h5,h6,h7,h8]
  have hd : ¬ (digitStep (digitRoles r) : RegCmd S A).writesScalar x := by
    simp [digitStep,RegisterDivision.divide,RegisterDivision.loop,markEQ,markGE,
      setConstant,incMany,RegCmd.writesScalar,h0,h2,h3,h4,h6,h7,h8]
  unfold query
  have h' : ∀ l, ¬ (containsDigits (digitRoles r) l : RegCmd S A).writesScalar x := by
    intro l
    induction l with
    | zero => simp [containsDigits,RegCmd.writesScalar]
    | succ l ih => simp [containsDigits,RegCmd.writesScalar,hd,ih]
  simp [RegCmd.writesScalar,hs,h' k]

omit [DecidableEq S] [DecidableEq A] in
theorem query_writesArray (r : Roles S) (k : ℕ) (a : A) :
    ¬ (query r k : RegCmd S A).writesArray a := by
  have h : ∀ l, ¬ (containsDigits (digitRoles r) l : RegCmd S A).writesArray a := by
    intro l
    induction l with
    | zero => simp [containsDigits,RegCmd.writesArray]
    | succ l ih => simp [containsDigits,RegCmd.writesArray,ih,digitStep,
        RegisterDivision.divide,RegisterDivision.loop,markEQ,markGE,setConstant,incMany]
  simp [query,prepare,RegCmd.writesArray,h k]

/-- The query computes the actual finite positional digit membership
with quadratic-in-the-code cost; all source and unrelated registers
and arrays are preserved. -/
theorem query_exec (r : Roles S) (k B : ℕ) (M : Registers S A)
    (hb : ∀ i, M.scalar (r i) ≤ B) (hpos : 0 < M.scalar (r 10)) :
    ∃ N t, t ≤ 300*(B+3)*(B+3)*(k+1) ∧ RegExec (query r k) M N t ∧
      (∀ i, N.scalar (r i) ≤ B) ∧
      N.scalar (r 6) = (if M.scalar (r 11) ∈
        positionalDigits (M.scalar (r 10)) k (M.scalar (r 9)) then 1 else 0) ∧
      (∀ x : S, (∀ i : Fin 12, i.val < 9 → r i ≠ x) → N.scalar x = M.scalar x) ∧
      (∀ a : A, N.array a = M.array a) := by
  let P := ((((((((M.setScalar (r 0) (M.scalar (r 9))).setScalar (r 1) (M.scalar (r 10))).setScalar
      (r 5) (M.scalar (r 11))).setScalar (r 2) 0).setScalar (r 3) 0).setScalar
      (r 4) 0).setScalar (r 6) 0).setScalar (r 7) 0).setScalar (r 8) 0
  let t := ((2*M.scalar (r 0)+1)+(5*M.scalar (r 9)+2))+
      (((2*M.scalar (r 1)+1)+(5*M.scalar (r 10)+2))+
      (((2*M.scalar (r 5)+1)+(5*M.scalar (r 11)+2))+
      ((2*M.scalar (r 2)+1)+((2*M.scalar (r 3)+1)+((2*M.scalar (r 4)+1)+
      ((2*M.scalar (r 6)+1)+((2*M.scalar (r 7)+1)+(2*M.scalar (r 8)+1))))))))
  have h₁ : RegExec (prepare r) M P t := by
    apply RegCmd.evalStraight_correct
    simp [prepare,RegCmd.evalStraight,P,t]
  have hP : RegisterDigits.Data (digitRoles r) P B := by
    constructor <;> simp [P,digitRoles_apply,hb,hpos]
  obtain ⟨N,u,hu,h₂,hN,hbase,hquery,hseen⟩ := containsDigits_exec (digitRoles r) P B k hP
  have hh : RegExec (query r k) M N (t+u) := RegExec.seq h₁ h₂
  have hframe (x : S) (hx : ∀ i : Fin 12, i.val < 9 → r i ≠ x) :
      N.scalar x = M.scalar x := hh.scalar_preserved x (query_writesScalar r k x hx)
  refine ⟨N,t+u,?_,hh,?_,?_,hframe,fun a => hh.array_preserved a (query_writesArray r k a)⟩
  · have hb0 := hb 0; have hb1 := hb 1; have hb2 := hb 2; have hb3 := hb 3
    have hb4 := hb 4; have hb5 := hb 5; have hb6 := hb 6; have hb7 := hb 7
    have hb8 := hb 8; have hb9 := hb 9; have hb10 := hb 10; have hb11 := hb 11
    have ht : t ≤ 100*(B+3) := by dsimp [t]; omega
    have ht' := ht.trans ((Nat.le_mul_of_pos_right _ (by omega : 0<B+3)).trans
      (Nat.le_mul_of_pos_right _ (by omega : 0<k+1)))
    rw [show 300*(B+3)*(B+3)*(k+1)=100*(B+3)*(B+3)*(k+1)+200*(B+3)*(B+3)*(k+1) by ring]
    omega
  · intro i
    have hpB : 1 ≤ B := by have := hb 10; omega
    fin_cases i
    · simpa using hN.code
    · simpa using hN.base
    · change N.scalar (r 2) ≤ B
      have he : N.scalar (r 2) = 0 := by simpa using hN.quotient_zero
      omega
    · change N.scalar (r 3) ≤ B
      have he : N.scalar (r 3) = 0 := by simpa using hN.divflag_zero
      omega
    · change N.scalar (r 4) ≤ B
      have he : N.scalar (r 4) = 0 := by simpa using hN.divtmp_zero
      omega
    · simpa using hN.query
    · exact (by simpa using hN.seen : N.scalar (r 6) ≤ 1).trans hpB
    · exact (by simpa using hN.eqflag : N.scalar (r 7) ≤ 1).trans hpB
    · change N.scalar (r 8) ≤ B
      have he : N.scalar (r 8) = 0 := by simpa using hN.eqtmp_zero
      omega
    all_goals
      rw [hframe _ (fun i hi he => by
        have hh := r.injective he
        rw [hh] at hi
        contradiction)]
      exact hb _
  · simpa [P] using hseen

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterDigitQuery

