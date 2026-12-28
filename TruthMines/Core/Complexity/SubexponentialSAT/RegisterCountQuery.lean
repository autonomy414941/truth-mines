module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterFamilyCountLoop

/-! Resettable whole-family count. The actual scan computes the
fixed clause cardinality as well as the eligible count. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterCountQuery

open FiniteStackTM2.Structured Sparsification Finset

variable {S A : Type} [DecidableEq S] [DecidableEq A]

abbrev Roles (S : Type) := Fin 27 ↪ S

omit [DecidableEq S] in
theorem ne (r : Roles S) {i j : Fin 27} (h : i≠j) : r i≠r j := fun he => h (r.injective he)

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 27} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

def scanRoles (r : Roles S) : RegisterFamilyCount.Roles S :=
  ⟨fun i => r ⟨i.val,by omega⟩,fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 27 → ℕ) (r.injective h))⟩

def fixed (side : Bool) : Fin 27 := if side then 9 else 12
def fixedCard (side : Bool) : Fin 27 := if side then 13 else 14

omit [DecidableEq S] in
@[simp] theorem scanRoles_apply (r : Roles S) (i : Fin 26) :
    scanRoles r i=r ⟨i.val,by omega⟩ := rfl

def prepare (r : Roles S) : RegCmd S A :=
  .seq (.clear (r 19)) (.seq (.copy (r 26) (r 21) (ne r (by decide)))
    (.seq (.clear (r 22)) (.clear (r 25))))

def count (r : Roles S) (a : A) (side : Bool) (k : ℕ) : RegCmd S A :=
  .seq (prepare r) (RegisterFamilyCount.scan (scanRoles r) a side k)

omit [DecidableEq S] [DecidableEq A] in
theorem count_writesScalar (r : Roles S) (a : A) (side : Bool) (k : ℕ) (x : S)
    (h : ∀ i : Fin 27, i.val<26 → i≠10 → i≠18 → i≠23 → i≠fixed side → r i≠x) :
    ¬ (count r a side k : RegCmd S A).writesScalar x := by
  have hn := RegisterFamilyCount.step_writesScalar (scanRoles r) a side k x
    (fun i hi h10 hf => h ⟨i.val,by omega⟩ (by change i.val<26; omega)
      (fun he => h10 (Fin.ext (congrArg (Fin.val : Fin 27 → ℕ) he)))
      (fun he => by have hv := congrArg (Fin.val : Fin 27 → ℕ) he; change i.val=18 at hv; omega)
      (fun he => by have hv := congrArg (Fin.val : Fin 27 → ℕ) he; change i.val=23 at hv; omega)
      (fun he => hf (Fin.ext (by cases side <;> exact congrArg (Fin.val : Fin 27 → ℕ) he))))
    (h 20 (by decide) (by decide) (by decide) (by decide) (by cases side <;> decide))
    (h 22 (by decide) (by decide) (by decide) (by decide) (by cases side <;> decide))
    (h 24 (by decide) (by decide) (by decide) (by decide) (by cases side <;> decide))
    (h 25 (by decide) (by decide) (by decide) (by decide) (by cases side <;> decide))
  have h19 := h 19 (by decide) (by decide) (by decide) (by decide) (by cases side <;> decide)
  have h21 := h 21 (by decide) (by decide) (by decide) (by decide) (by cases side <;> decide)
  have h22 := h 22 (by decide) (by decide) (by decide) (by decide) (by cases side <;> decide)
  have h25 := h 25 (by decide) (by decide) (by decide) (by decide) (by cases side <;> decide)
  simp [count,prepare,RegisterFamilyCount.scan,forRange,RegCmd.writesScalar,hn,h19,h21,h22,h25]

omit [DecidableEq S] [DecidableEq A] in
theorem count_writesArray (r : Roles S) (a : A) (side : Bool) (k : ℕ) (x : A) :
    ¬ (count r a side k : RegCmd S A).writesArray x := by
  simp [count,prepare,RegisterFamilyCount.scan,forRange,RegCmd.writesArray,RegisterFamilyCount.step_writesArray]

def countCost (B m k : ℕ) : ℕ :=
  30*(B+3)+(RegisterFamilyCount.stepCost B m k+3)*B+1

theorem count_exec (r : Roles S) (a : A) (side : Bool) (k B m c j : ℕ)
    (F : ClauseFamily (Fin m)) (hw : ∀ D∈F, D.card≤k) (M : Registers S A)
    (hF : FamilyBits k F (M.array a)) (hB : (clauseBase m)^k≤B) (hmB : m+2≤B)
    (h : ∀ i, M.scalar (r i)≤B)
    (hm : M.scalar (r 18)=m) (hb : M.scalar (r 10)=clauseBase m)
    (hc : M.scalar (r (fixed side))=c) (hj : M.scalar (r 23)=j)
    (hU : M.scalar (r 26)=(clauseBase m)^k) :
    ∃ N t, t ≤ countCost B m k ∧ RegExec (count r a side k) M N t ∧
      (∀ i, N.scalar (r i)≤B) ∧ (∀ a, N.array a=M.array a) ∧
      N.scalar (r 22)=(RegisterFamilyCount.eligibleClauses k F side c j).card ∧
      N.scalar (r (fixedCard side))=(decodeClause m k c).card := by
  let P := (((M.setScalar (r 19) 0).setScalar (r 21) (M.scalar (r 26))).setScalar (r 22) 0).setScalar (r 25) 0
  let t := (2*M.scalar (r 19)+1)+(((2*M.scalar (r 21)+1)+(5*M.scalar (r 26)+2))+
    ((2*M.scalar (r 22)+1)+(2*M.scalar (r 25)+1)))
  have h₁ : RegExec (prepare r) M P t := by
    apply RegCmd.evalStraight_correct
    simp [prepare,RegCmd.evalStraight,P,t]
  have hP (i : Fin 27) : P.scalar (r i)≤B := by
    by_cases h19 : i=19
    · subst i; simp [P]
    by_cases h21 : i=21
    · subst i; simpa [P] using h 26
    by_cases h22 : i=22
    · subst i; simp [P]
    by_cases h25 : i=25
    · subst i; simp [P]
    simpa [P,h19,h21,h22,h25] using h i
  have hPd : RegisterFamilyCount.Data (scanRoles r) P B m c j side := by
    constructor
    · intro i; exact hP ⟨i.val,by omega⟩
    · change P.scalar (r 18)=m
      simp [P,hm]
    · change P.scalar (r 10)=clauseBase m
      simp [P,hb]
    · cases side <;> simp [RegisterFamilyCount.fixed,fixed,P] at hc ⊢ <;> exact hc
    · change P.scalar (r 23)=j
      simp [P,hj]
    · change P.scalar (r 25)=0
      simp [P]
  obtain ⟨N,u,hu,h₂,hN,hFN,hcount,hcard⟩ := RegisterFamilyCount.scan_exec (scanRoles r) a side k B m c j F hw P
    hF hB hmB hPd (by change P.scalar (r 19)=0; simp [P])
    (by change P.scalar (r 21)=_; simp [P,hU]) (by change P.scalar (r 22)=0; simp [P])
  have hh : RegExec (count r a side k) M N (t+u) := RegExec.seq h₁ h₂
  refine ⟨N,t+u,?_,hh,?_,fun a => hh.array_preserved a (count_writesArray r _ side k a),
    hcount,by cases side <;> exact hcard⟩
  · have h19 := h 19; have h21 := h 21; have h22 := h 22; have h25 := h 25; have h26 := h 26
    have ht : t≤30*(B+3) := by dsimp [t]; omega
    have hu' := hu.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hB) _)
    unfold countCost
    omega
  · intro i
    by_cases hi : i.val<26
    · exact hN.bound ⟨i.val,hi⟩
    · have he : i=26 := Fin.ext (by have := i.isLt; omega)
      subst i
      rw [hh.scalar_preserved _ (count_writesScalar r a side k _ (fun l hl _ _ _ _ => ne r
        (fun he => by have hv := congrArg Fin.val he; omega)))]
      exact h 26

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterCountQuery
