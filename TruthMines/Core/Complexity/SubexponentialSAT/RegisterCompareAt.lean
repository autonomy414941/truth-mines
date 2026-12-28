module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterClauseCompare
public import TruthMines.Core.Complexity.SubexponentialSAT.FamilyBits

/-! Exact statistics for one indexed bitset element against a fixed
clause. The bitset is read-only and every numerical operation is
lowered to the actual register machine. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterCompareAt

open FiniteStackTM2.Structured Sparsification

variable {S A : Type} [DecidableEq S] [DecidableEq A]

abbrev Roles (S : Type) := Fin 21 ↪ S

omit [DecidableEq S] in
theorem ne (r : Roles S) {i j : Fin 21} (h : i≠j) : r i≠r j := fun he => h (r.injective he)

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 21} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

def compareRoles (r : Roles S) : RegisterClauseCompare.Roles S :=
  ⟨fun i => r ⟨i.val,by omega⟩,fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 21 → ℕ) (r.injective h))⟩

omit [DecidableEq S] in
@[simp] theorem compareRoles_apply (r : Roles S) (i : Fin 19) :
    compareRoles r i=r ⟨i.val,by omega⟩ := rfl

/-- True: fixed clause is the first argument; false: second. -/
def varying (side : Bool) : Fin 21 := if side then 12 else 9
def fixed (side : Bool) : Fin 21 := if side then 9 else 12

def load (r : Roles S) (a : A) (side : Bool) : RegCmd S A :=
  .seq (.get a (r 19) (r 20) (ne r (by decide)))
    (.copy (r 19) (r (varying side)) (ne r (by cases side <;> decide)))

def compareAt (r : Roles S) (a : A) (side : Bool) (k : ℕ) : RegCmd S A :=
  .seq (load r a side) (RegisterClauseCompare.compare (compareRoles r) k)

omit [DecidableEq S] [DecidableEq A] in
theorem compareAt_writesScalar (r : Roles S) (a : A) (side : Bool) (k : ℕ) (x : S)
    (h : ∀ i : Fin 21, i.val<18 → i≠10 → i≠fixed side → r i≠x) (h20 : r 20≠x) :
    ¬ (compareAt r a side k : RegCmd S A).writesScalar x := by
  have hc := RegisterClauseCompare.compare_writesScalar (A := A) (compareRoles r) k x
    (fun i hi h9 h10 h12 => h ⟨i.val,by omega⟩ hi (fun he => h10 (Fin.ext (congrArg (Fin.val : Fin 21 → ℕ) he)))
      (fun he => by cases side
                    · apply h12
                      exact Fin.ext (congrArg (Fin.val : Fin 21 → ℕ) he)
                    · apply h9
                      exact Fin.ext (congrArg (Fin.val : Fin 21 → ℕ) he)))
  have hv : r (varying side)≠x := h _ (by cases side <;> decide) (by cases side <;> decide) (by cases side <;> decide)
  simp [compareAt,load,RegCmd.writesScalar,hc,hv,h20]

omit [DecidableEq S] [DecidableEq A] in
theorem compareAt_writesArray (r : Roles S) (a : A) (side : Bool) (k : ℕ) (x : A) :
    ¬ (compareAt r a side k : RegCmd S A).writesArray x := by
  simp [compareAt,load,RegCmd.writesArray,RegisterClauseCompare.compare_writesArray]

def atCost (B m k : ℕ) : ℕ := RegisterClauseCompare.compareCost B m k+50*(B+3)

theorem compareAt_exec (r : Roles S) (a : A) (side : Bool) (B m k : ℕ)
    (F : ClauseFamily (Fin m)) (M : Registers S A)
    (hF : FamilyBits k F (M.array a)) (hB : (clauseBase m)^k≤B) (hmB : m+2≤B)
    (hb : ∀ i, M.scalar (r i)≤B) (hm : M.scalar (r 18)=m)
    (hbase : M.scalar (r 10)=clauseBase m) (i c : ℕ)
    (hi : M.scalar (r 19)=i) (hidx : i<(M.array a).length) (hc : M.scalar (r (fixed side))=c) :
    let z := if side then c else i
    let w := if side then i else c
    ∃ N t, t ≤ atCost B m k ∧ RegExec (compareAt r a side k) M N t ∧
      (∀ i, N.scalar (r i)≤B) ∧ (∀ a, N.array a=M.array a) ∧
      N.scalar (r 20)=(if i∈familyCodes k F then 1 else 0) ∧
      N.scalar (r 13)=(decodeClause m k z).card ∧
      N.scalar (r 14)=(decodeClause m k w).card ∧
      (N.scalar (r 15)=0 ↔ decodeClause m k z ⊆ decodeClause m k w) := by
  dsimp
  let bit := if i∈familyCodes k F then 1 else 0
  let P := (M.setScalar (r 20) bit).setScalar (r (varying side)) i
  have hbit : (M.array a)[i]'hidx=bit := by
    have he := hF.value i hidx
    simpa [List.getElem?_eq_getElem hidx,bit] using he
  have hv20 : varying side≠20 := by cases side <;> decide
  have hv19 : varying side≠19 := by cases side <;> decide
  have hv18 : varying side≠18 := by cases side <;> decide
  have hv10 : varying side≠10 := by cases side <;> decide
  let t := ((2*M.scalar (r 20)+1)+(9*(encodeCells (M.array a)).length+10*i+10))+
    ((2*M.scalar (r (varying side))+1)+(5*i+2))
  have h₁ : RegExec (load r a side) M P t := by
    apply RegCmd.evalStraight_correct
    have hne19 : r 19≠r 20 := ne r (by decide)
    have hneVar : r (varying side)≠r 20 := ne r hv20
    simp [load,RegCmd.evalStraight,P,t,hi,hidx,hbit,Registers.scalar_set_ne _ hneVar]
  have hP (j : Fin 21) : P.scalar (r j)≤B := by
    by_cases he : j=varying side
    · subst j
      simp [P]
      exact hi ▸ hb 19
    by_cases h20 : j=20
    · subst j
      rw [show P.scalar (r 20)=bit by simp [P,Registers.scalar_set_ne _ (ne r hv20.symm)]]
      dsimp [bit]; split <;> omega
    rw [show P.scalar (r j)=M.scalar (r j) by simp [P,he,h20]]
    exact hb j
  have hPm : P.scalar (r 18)=m := by simp [P,hm,Registers.scalar_set_ne _ (ne r hv18.symm)]
  have hPb : P.scalar (r 10)=clauseBase m := by simp [P,hbase,Registers.scalar_set_ne _ (ne r hv10.symm)]
  have hPz : P.scalar (r 9)=(if side then c else i) := by
    cases side <;> simp [P,varying,fixed] at hc ⊢; exact hc
  have hPw : P.scalar (r 12)=(if side then i else c) := by
    cases side <;> simp [P,varying,fixed] at hc ⊢; exact hc
  obtain ⟨N,u,hu,h₂,hN,_,_,_,_,hc1,hc2,hs⟩ :=
    RegisterClauseCompare.compare_exec (compareRoles r) k B m _ _ hmB P
      (fun j => hP ⟨j.val,by omega⟩) hPm hPz hPw hPb
  have hh : RegExec (compareAt r a side k) M N (t+u) := RegExec.seq h₁ h₂
  have hAt (j : Fin 21) (hj : 18 ≤ j.val) :
      N.scalar (r j)=P.scalar (r j) :=
    h₂.scalar_preserved _ (RegisterClauseCompare.compare_writesScalar _ k _ (fun l hl _ _ _ =>
      ne r (fun he => by have hv := congrArg Fin.val he; change l.val=j.val at hv; omega)))
  have h20 : N.scalar (r 20)=bit := by
    rw [hAt 20 (by decide)]
    simp [P,Registers.scalar_set_ne _ (ne r hv20.symm)]
  refine ⟨N,t+u,?_,hh,?_,fun a => hh.array_preserved a (compareAt_writesArray r _ side k a),
    h20,hc1,hc2,hs⟩
  · have hs := hF.size
    have hbi := hb 19
    have hb20 := hb 20
    have hbvar := hb (varying side)
    have ht : t≤50*(B+3) := by dsimp [t]; omega
    unfold atCost
    omega
  · intro j
    by_cases hj : j.val<19
    · exact hN ⟨j.val,hj⟩
    · rw [hAt j (by omega)]; exact hP j

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterCompareAt
