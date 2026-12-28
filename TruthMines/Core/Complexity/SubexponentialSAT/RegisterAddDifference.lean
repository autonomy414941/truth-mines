module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterDifferenceQuery
public import TruthMines.Core.Complexity.SubexponentialSAT.FamilyBits

/-! Actual insertion of the canonical code for a difference of two
decoded clauses. Both heart insertion and petal insertion use this
same bounded arithmetic routine. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterAddDifference

open FiniteStackTM2.Structured Sparsification Finset

variable {S A : Type} [DecidableEq S] [DecidableEq A]

abbrev Roles (S : Type) := Fin 22 ↪ S

omit [DecidableEq S] in
theorem ne (r : Roles S) {i j : Fin 22} (h : i≠j) : r i≠r j := fun he => h (r.injective he)

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 22} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

def diffRoles (r : Roles S) : RegisterDifferenceQuery.Roles S :=
  ⟨fun i => r ⟨i.val,by omega⟩,fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 22 → ℕ) (r.injective h))⟩

omit [DecidableEq S] in
@[simp] theorem diffRoles_apply (r : Roles S) (i : Fin 21) :
    diffRoles r i=r ⟨i.val,by omega⟩ := rfl

def mark (r : Roles S) (dst : A) : RegCmd S A :=
  .seq (.clear (r 21)) (.seq (.inc (r 21)) (.put dst (r 13) (r 21) (ne r (by decide))))

def add (r : Roles S) (dst : A) (k : ℕ) : RegCmd S A :=
  .seq (RegisterDifferenceQuery.difference (diffRoles r) k) (mark r dst)

omit [DecidableEq S] [DecidableEq A] in
theorem add_writesScalar (r : Roles S) (dst : A) (k : ℕ) (x : S)
    (h : ∀ i : Fin 22, i.val<20 → i≠9 → i≠10 → i≠12 → r i≠x) (h21 : r 21≠x) :
    ¬ (add r dst k : RegCmd S A).writesScalar x := by
  have hd := RegisterDifferenceQuery.difference_writesScalar (A := A) (diffRoles r) k x
    (fun i hi h9 h10 h12 => h ⟨i.val,by omega⟩ hi
      (fun he => h9 (Fin.ext (congrArg (Fin.val : Fin 22 → ℕ) he)))
      (fun he => h10 (Fin.ext (congrArg (Fin.val : Fin 22 → ℕ) he)))
      (fun he => h12 (Fin.ext (congrArg (Fin.val : Fin 22 → ℕ) he))))
  simp [add,mark,RegCmd.writesScalar,hd,h21]

omit [DecidableEq S] [DecidableEq A] in
theorem add_writesArray (r : Roles S) (dst : A) (k : ℕ) (a : A) (ha : dst≠a) :
    ¬ (add r dst k : RegCmd S A).writesArray a := by
  simp [add,mark,RegCmd.writesArray,RegisterDifferenceQuery.difference_writesArray,ha]

def addCost (B m k : ℕ) : ℕ := RegisterDifferenceQuery.diffCost B m k+50*(B+3)

theorem add_exec (r : Roles S) (dst : A) (k B m z w : ℕ)
    (F : ClauseFamily (Fin m)) (M : Registers S A) (hF : FamilyBits k F (M.array dst))
    (hB : (clauseBase m)^k≤B) (hmB : m+2≤B) (h : ∀ i, M.scalar (r i)≤B)
    (hm : M.scalar (r 20)=m) (hb : M.scalar (r 10)=clauseBase m)
    (hz : M.scalar (r 9)=z) (hw : M.scalar (r 12)=w) :
    ∃ N t, t≤addCost B m k ∧ RegExec (add r dst k) M N t ∧
      (∀ i, N.scalar (r i)≤B) ∧ FamilyBits k (insert (decodeClause m k z \ decodeClause m k w) F) (N.array dst) := by
  obtain ⟨P,t,ht,h₁,hP,ha,hcode⟩ := RegisterDifferenceQuery.difference_exec (diffRoles r)
    k B m z w M hB hmB (fun i => h ⟨i.val,by omega⟩) hm hb hz hw
  let c := decodeClause m k z \ decodeClause m k w
  let code := clauseCode k c
  have hc : c.card≤k := (card_le_card sdiff_subset).trans (decodeClause_width m k z)
  have hPcode : P.scalar (r 13)=code := hcode
  have hF' : FamilyBits k F (P.array dst) := by rwa [ha]
  have hix : P.scalar (r 13)<(P.array dst).length := by
    rw [hPcode,hF'.length]
    exact clauseCode_bound hc
  have hP' (i : Fin 22) : P.scalar (r i)≤B := by
    by_cases hi : i.val<21
    · exact hP ⟨i.val,hi⟩
    · rw [h₁.scalar_preserved _ (RegisterDifferenceQuery.difference_writesScalar _ k _ (fun j hj _ _ _ =>
        ne r (fun he => by have hv := congrArg Fin.val he; change j.val=i.val at hv; omega)))]
      exact h i
  let Q := P.setScalar (r 21) 1
  let N := Q.setArray dst ((P.array dst).set code 1)
  let u := (2*P.scalar (r 21)+1)+(1+(6*(encodeCells (P.array dst)).length+10*P.scalar (r 13)+6*1+10))
  have h₂ : RegExec (mark r dst) P N u := by
    apply RegCmd.evalStraight_correct
    simp [mark,RegCmd.evalStraight,Q,N,u,hix]
    rw [hPcode]
  have hNbits : FamilyBits k (insert c F) (N.array dst) := by simpa [N,code] using hF'.insert c hc
  refine ⟨N,t+u,?_,RegExec.seq h₁ h₂,?_,hNbits⟩
  · have hs := hF'.size
    have hb21 := hP' 21
    have hb13 := hP' 13
    have hu : u≤50*(B+3) := by dsimp [u]; omega
    unfold addCost; omega
  · intro i
    by_cases hi : i=21
    · subst i; simp [N,Q]; omega
    simpa [N,Q,hi] using hP' i

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterAddDifference
