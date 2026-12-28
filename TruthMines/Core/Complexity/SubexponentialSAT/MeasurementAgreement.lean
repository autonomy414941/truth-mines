module

public import TruthMines.Core.Complexity.SubexponentialSAT.MeasurementLoop
public import TruthMines.Core.Complexity.SubexponentialSAT.ExpressionSetup

/-! Compare a computed centered digit with the enumerated candidate
word. A counted copy loop combines the exact measurement computation
and this comparison for every actual copy of a fixed mode. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.MeasurementMachine

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary LabelExpression GroupLabel
open scoped Classical

variable {S A : Type} [DecidableEq S] [DecidableEq A]

structure AgreementRoles (S A : Type) where
  base : Roles S A
  scanRem : S
  scanAcc : S
  one : S
  copyRem : S
  flag : S
  copies : S
  span : S
  candidates : A

def scanSetup (r : AgreementRoles S A) (D : ℕ) : List (S×Expr S A) :=
  [(r.base.addr.idx,.constant 0),(r.scanRem,.reg r.span),(r.scanAcc,.constant D)]

def candidateAddress (r : AgreementRoles S A) (E m : ℕ) : Expr S A :=
  pairAddress E (.binary .add (.binary .mul (.reg r.base.group) (.reg r.copies)) (.reg r.base.targetCopy))
    (.constant m)

def compareExpr (r : AgreementRoles S A) (E m : ℕ) : Expr S A :=
  .binary .mul (.reg r.flag)
    (.binary .eq (.reg r.scanAcc) (.lookup r.candidates (candidateAddress r E m)))

def step (r : AgreementRoles S A) (D E t m : ℕ) : Stmt S A :=
  .seq (setMany (scanSetup r D))
    (.seq (loop r.base D t m r.scanRem r.one r.scanAcc) (.set r.flag (compareExpr r E m)))

def allCopies (r : AgreementRoles S A) (D E t m : ℕ) : Stmt S A :=
  forRange r.base.targetCopy r.copyRem r.one (step r D E t m)

omit [DecidableEq S] [DecidableEq A] in
theorem comparison_eval {Q g b : ℕ} (r : AgreementRoles S A) (R : ℕ)
    (a : Fin g) (c : Fin b) (m : ↥(exceptionalModes (Fin g) Q R))
    (y : Fin g→GroupMeasurements (Fin g) Q b R)
    (x : MeasurementValue ((g*g)^Q)) (M : Registers S A) (B : ℕ)
    (hM : BoundedLanguage.Bounded B M) (hB : 1≤B)
    (hGroup : M.scalar r.base.group=a.val) (hC : M.scalar r.base.targetCopy=c.val)
    (hCopies : M.scalar r.copies=b) (hAcc : M.scalar r.scanAcc=(measurementDigit ((g*g)^Q) x).val)
    (hWord : ArraySpec (MeasurementTable.value R y) (M.array r.candidates))
    (flag : Bool) (hFlag : M.scalar r.flag=flag.toNat) :
    (compareExpr r (exceptionalModes (Fin g) Q R).card (MeasurementTable.modeEquiv R m).val).Good B M ∧
      (compareExpr r (exceptionalModes (Fin g) Q R).card (MeasurementTable.modeEquiv R m).val).eval M=
        (flag && decide (x=MeasurementTable.measurementCast (y a (c,m)))).toNat := by
  let E := (exceptionalModes (Fin g) Q R).card
  let mi := MeasurementTable.modeEquiv R m
  have hLen := hM.length r.candidates
  rw [hWord.length] at hLen
  have hb : 0 < b := c.isLt.pos
  have hg : 0 < g := a.isLt.pos
  have hE : 0 < E := mi.isLt.pos
  have hgb : g*b≤B := (Nat.le_mul_of_pos_right _ hE).trans hLen
  have heB : E≤B := (Nat.le_mul_of_pos_left _ (Nat.mul_pos hg hb)).trans hLen
  let u : Expr S A := .binary .add (.binary .mul (.reg r.base.group) (.reg r.copies)) (.reg r.base.targetCopy)
  have hu : u.eval M=(addressedGroup a c).val := by
    change M.scalar r.base.group*M.scalar r.copies+M.scalar r.base.targetCopy=_
    rw [hGroup,hCopies,hC]; rfl
  have huG : u.Good B M := ⟨⟨hM.scalar _,hM.scalar _,by
    change M.scalar r.base.group*M.scalar r.copies≤B
    rw [hGroup,hCopies]; exact (Nat.mul_le_mul_right _ a.isLt.le).trans hgb⟩,hM.scalar _,by
    change u.eval M≤B
    rw [hu]; exact (addressedGroup a c).isLt.le.trans hgb⟩
  obtain ⟨hAG,hAV⟩ := pairAddress_good hE u (.constant mi.val) (addressedGroup a c) mi M B huG
    (mi.isLt.le.trans heB) hu rfl hLen
  obtain ⟨hReadG,hReadV⟩ := lookup_expr M B r.candidates (candidateAddress r E mi.val) hM hWord
    (MeasurementTable.index R a c m) hAV hAG
  rw [MeasurementTable.value_index] at hReadV
  let e : Expr S A := .binary .eq (.reg r.scanAcc) (.lookup r.candidates (candidateAddress r E mi.val))
  have heG := eq_good (.reg r.scanAcc) (.lookup r.candidates (candidateAddress r E mi.val)) M B
    (hM.scalar _) hReadG hB
  have heV : e.eval M=if x=MeasurementTable.measurementCast (y a (c,m)) then 1 else 0 := by
    change (if M.scalar r.scanAcc=(Expr.lookup r.candidates (candidateAddress r E mi.val)).eval M then 1 else 0)=_
    rw [hAcc,hReadV]
    have hh : (measurementDigit ((g*g)^Q) x).val=
        (measurementDigit ((g*g)^Q) (MeasurementTable.measurementCast (y a (c,m)))).val↔
        x=MeasurementTable.measurementCast (y a (c,m)) :=
      ⟨fun h => (measurementDigit ((g*g)^Q)).injective (Fin.ext h),fun h => congrArg (fun z => (measurementDigit ((g*g)^Q) z).val) h⟩
    simp only [hh]
  have h1 : e.eval M≤1 := by rw [heV]; split <;> omega
  have hf1 : M.scalar r.flag≤1 := by rw [hFlag]; cases flag <;> decide
  refine ⟨⟨hM.scalar _,heG,(Nat.mul_le_mul hf1 h1).trans (by simpa using hB)⟩,?_⟩
  change M.scalar r.flag*e.eval M=_
  rw [hFlag,heV]
  by_cases hh : x=MeasurementTable.measurementCast (y a (c,m)) <;> cases flag <;> simp [hh]

end TruthMines.Core.Complexity.SubexponentialSAT.MeasurementMachine
