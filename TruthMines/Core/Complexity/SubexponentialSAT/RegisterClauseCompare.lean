module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterClauseScan
public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.StraightExecution

/-! Resettable actual clause-cardinality and inclusion test, with
explicit count and input preservation. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterClauseCompare

open FiniteStackTM2.Structured RegisterClauseStats

variable {S A : Type} [DecidableEq S] [DecidableEq A]

abbrev Roles (S : Type) := Fin 19 ↪ S

omit [DecidableEq S] in
theorem ne (r : Roles S) {i j : Fin 19} (h : i≠j) : r i≠r j := fun he => h (r.injective he)

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 19} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

def scanRoles (r : Roles S) : RegisterClauseStats.Roles S :=
  ⟨fun i => r ⟨i.val,by omega⟩,fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 19 → ℕ) (r.injective h))⟩

omit [DecidableEq S] in
@[simp] theorem scanRoles_apply (r : Roles S) (i : Fin 18) :
    scanRoles r i=r ⟨i.val,by omega⟩ := rfl

def prepare (r : Roles S) : RegCmd S A :=
  .seq (.clear (r 11)) (.seq (.inc (r 11))
    (.seq (.copy (r 18) (r 17) (ne r (by decide)))
    (.seq (.clear (r 13)) (.seq (.clear (r 14)) (.clear (r 15))))))

def compare (r : Roles S) (k : ℕ) : RegCmd S A :=
  .seq (prepare r) (RegisterClauseStats.scan (scanRoles r) k)

omit [DecidableEq S] [DecidableEq A] in
theorem compare_writesScalar (r : Roles S) (k : ℕ) (x : S)
    (h : ∀ i : Fin 19, i.val<18 → i≠9 → i≠10 → i≠12 → r i≠x) :
    ¬ (compare r k : RegCmd S A).writesScalar x := by
  have hn := RegisterClauseStats.step_writesScalar (A := A) (scanRoles r) k x
    (fun i hi => h ⟨i.val,by omega⟩ (by change i.val<18; omega) (fun he => by have hh := congrArg Fin.val he; change i.val=9 at hh; omega)
      (fun he => by have hh := congrArg Fin.val he; change i.val=10 at hh; omega)
      (fun he => by have hh := congrArg Fin.val he; change i.val=12 at hh; omega))
    (h 13 (by decide) (by decide) (by decide) (by decide))
    (h 14 (by decide) (by decide) (by decide) (by decide))
    (h 15 (by decide) (by decide) (by decide) (by decide))
    (h 16 (by decide) (by decide) (by decide) (by decide))
  have h11 := h 11 (by decide) (by decide) (by decide) (by decide)
  have h17 := h 17 (by decide) (by decide) (by decide) (by decide)
  have h13 := h 13 (by decide) (by decide) (by decide) (by decide)
  have h14 := h 14 (by decide) (by decide) (by decide) (by decide)
  have h15 := h 15 (by decide) (by decide) (by decide) (by decide)
  simp [compare,prepare,RegisterClauseStats.scan,forRange,RegCmd.writesScalar,hn,h11,h17,h13,h14,h15]

omit [DecidableEq S] [DecidableEq A] in
theorem compare_writesArray (r : Roles S) (k : ℕ) (a : A) :
    ¬ (compare r k : RegCmd S A).writesArray a := by
  simp [compare,prepare,RegisterClauseStats.scan,forRange,RegCmd.writesArray,
    RegisterClauseStats.step_writesArray]

def compareCost (B m k : ℕ) : ℕ := 30*(B+3)+(700*(B+3)*(B+3)*(k+1)+3)*m+1

theorem compare_exec (r : Roles S) (k B m z w : ℕ) (hB : m+2≤B) (M : Registers S A)
    (hb : ∀ i, M.scalar (r i)≤B) (hm : M.scalar (r 18)=m)
    (hz : M.scalar (r 9)=z) (hw : M.scalar (r 12)=w) (hb' : M.scalar (r 10)=clauseBase m) :
    ∃ N t, t ≤ compareCost B m k ∧ RegExec (compare r k) M N t ∧
      (∀ i, N.scalar (r i)≤B) ∧
      N.scalar (r 18)=m ∧ N.scalar (r 9)=z ∧ N.scalar (r 12)=w ∧
      N.scalar (r 10)=clauseBase m ∧
      N.scalar (r 13)=(decodeClause m k z).card ∧
      N.scalar (r 14)=(decodeClause m k w).card ∧
      (N.scalar (r 15)=0 ↔ decodeClause m k z ⊆ decodeClause m k w) := by
  let P := ((((M.setScalar (r 11) 1).setScalar (r 17) m).setScalar (r 13) 0).setScalar (r 14) 0).setScalar (r 15) 0
  let t := (2*M.scalar (r 11)+1)+(1+(((2*M.scalar (r 17)+1)+(5*M.scalar (r 18)+2))+
    ((2*M.scalar (r 13)+1)+((2*M.scalar (r 14)+1)+(2*M.scalar (r 15)+1)))))
  have h₁ : RegExec (prepare r) M P t := by
    apply RegCmd.evalStraight_correct
    simp [prepare,RegCmd.evalStraight,P,t,hm,Registers.setScalar_idem]
  have hPb (i : Fin 19) : P.scalar (r i)≤B := by
    by_cases h11 : i=11
    · subst i; simp [P]; omega
    by_cases h17 : i=17
    · subst i; simp [P]; omega
    by_cases h13 : i=13
    · subst i; simp [P]
    by_cases h14 : i=14
    · subst i; simp [P]
    by_cases h15 : i=15
    · subst i; simp [P]
    simpa [P,h11,h17,h13,h14,h15] using hb i
  have hPdata : ScanData (scanRoles r) P B (clauseBase m) k z w 1 := by
    constructor
    · refine ⟨fun i => hPb ⟨i.val,by omega⟩,?_,?_⟩
      · change 0 < P.scalar (r 10)
        simp [P,hb',clauseBase]
      · simp [P]
    · decide
    · change P.scalar (r 10)=_
      simp [P,hb']
    · change P.scalar (r 9)=z
      simp [P,hz]
    · change P.scalar (r 12)=w
      simp [P,hw]
    · change P.scalar (r 13)=_
      simp [P]
    · change P.scalar (r 14)=_
      simp [P]
    · change P.scalar (r 15)=_
      simp [P]
  obtain ⟨N,u,hu,h₂,hN,hz',hb'',hw',hc1,hc2,hs⟩ := scan_exec (scanRoles r) k B m z w hB P hPdata
    (by change P.scalar (r 11)=1; simp [P]) (by change P.scalar (r 17)=m; simp [P])
  have hh : RegExec (compare r k) M N (t+u) := RegExec.seq h₁ h₂
  have hn18 : N.scalar (r 18)=m :=
    (hh.scalar_preserved _ (compare_writesScalar r k _ (fun i hi _ _ _ =>
      ne r (fun he => by have hv := congrArg Fin.val he; omega)))).trans hm
  refine ⟨N,t+u,?_,hh,?_,hn18,hz',hw',hb'',hc1,hc2,hs⟩
  · have h11 := hb 11; have h17 := hb 17; have h18 := hb 18
    have h13 := hb 13; have h14 := hb 14; have h15 := hb 15
    have ht : t≤30*(B+3) := by dsimp [t]; omega
    unfold compareCost
    omega
  · intro i
    by_cases hi : i.val<18
    · exact hN.bound ⟨i.val,hi⟩
    · have he : i=18 := Fin.ext (by have := i.isLt; omega)
      subst i
      rw [hn18]
      omega

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterClauseCompare
