module

public import TruthMines.Core.Complexity.SubexponentialSAT.MeasurementTable
public import TruthMines.Core.Complexity.SubexponentialSAT.ModularExpressionList
public import TruthMines.Core.Complexity.SubexponentialSAT.LocalFormLoop

/-! The exceptional contribution to the constant Taylor coefficient
is a fixed modular expression reading the enumerated measurement
word. There is no variable-size polynomial in this expression. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.ExceptionalMachine

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary LabelExpression GroupLabel
open scoped BigOperators Polynomial Classical

variable {Q g : ℕ}
local notation "D" => ((g*g)^Q)

noncomputable def value (hg : 0 < g) (R : ℕ) (j : Fin (D*(exceptionalModes (Fin g) Q R).card)) : ℤ :=
  let (a,m) := (anyPairEquiv D (exceptionalModes (Fin g) Q R).card).symm j
  integerExceptionalCoefficient R ((packedLabelEquiv hg).symm a) ((MeasurementTable.modeEquiv R).symm m).val

theorem value_index (hg : 0 < g) (R : ℕ) (a : ArrayLabel (Fin Q) (Fin g))
    (m : ↥(exceptionalModes (Fin g) Q R)) :
    value hg R (addressedGroup (labelPack hg a) (MeasurementTable.modeEquiv R m))=
      integerExceptionalCoefficient R a m.val := by
  unfold value
  rw [← anyPairEquiv_apply,Equiv.symm_apply_apply]
  simp

variable {S A : Type}

structure Roles (S A : Type) where
  targetLabel : S
  targetCopy : S
  copies : S
  modulus : S
  magnitudes : A
  signs : A
  measurements : A

/-- The measurement tuple is addressed by (group, copy, mode). -/
def address (r : Roles S A) (E a m : ℕ) : Expr S A :=
  pairAddress E (.binary .add (.binary .mul (.constant a) (.reg r.copies)) (.reg r.targetCopy)) (.constant m)

/-- The digit stores z+D. Subtract D modulo p, keeping every
intermediate value nonnegative and bounded. -/
def center (r : Roles S A) (offset E a m : ℕ) : Expr S A :=
  .binary .mod (.binary .sub (.binary .add (.reg r.modulus)
    (.binary .mod (.lookup r.measurements (address r E a m)) (.reg r.modulus)))
    (.binary .mod (.constant offset) (.reg r.modulus))) (.reg r.modulus)

def coefficient (r : Roles S A) (E m : ℕ) : Expr S A :=
  signedLookup r.magnitudes r.signs (pairAddress E (.reg r.targetLabel) (.constant m)) r.modulus

def term (r : Roles S A) (offset E a m : ℕ) : Expr S A :=
  modMul r.modulus (coefficient r E m) (center r offset E a m)

theorem term_eval {b p : ℕ} [Fact p.Prime] (hg : 0 < g) (r : Roles S A) (R : ℕ)
    (i : ArrayLabel (Fin Q) (Fin g)) (c : Fin b) (a : Fin g) (m : ↥(exceptionalModes (Fin g) Q R))
    (y : Fin g→GroupMeasurements (Fin g) Q b R) (M : Registers S A) (B : ℕ)
    (hM : BoundedLanguage.Bounded B M) (hL : M.scalar r.targetLabel=(labelPack hg i).val)
    (hC : M.scalar r.targetCopy=c.val) (hCopies : M.scalar r.copies=b) (hp : M.scalar r.modulus=p)
    (hMs : ArraySpec (MeasurementTable.value R y) (M.array r.measurements))
    (hMag : ArraySpec (fun j => (value (Q:=Q) hg R j).natAbs) (M.array r.magnitudes))
    (hSign : ArraySpec (fun j => negativeBit (value (Q:=Q) hg R j)) (M.array r.signs))
    (hB : 2*p≤B) (hPB : p*p≤B) (hD : D≤B) (hgB : g≤B) :
    (term r D (exceptionalModes (Fin g) Q R).card a.val (MeasurementTable.modeEquiv R m).val).Good B M ∧
    (term r D (exceptionalModes (Fin g) Q R).card a.val (MeasurementTable.modeEquiv R m).val).eval M=
      ((integerExceptionalCoefficient R i m.val : ZMod p)*(y a (c,m)).val).val := by
  let E := (exceptionalModes (Fin g) Q R).card
  let mi : Fin E := MeasurementTable.modeEquiv R m
  have hE : 0 < E := mi.isLt.pos
  have hLen := hM.length r.measurements
  rw [hMs.length] at hLen
  have hLen' := hM.length r.magnitudes
  rw [hMag.length] at hLen'
  have hE' : E≤B := (Nat.le_mul_of_pos_left _ (by positivity : 0 < D)).trans hLen'
  have hB' : g*b≤B := (Nat.le_mul_of_pos_right _ hE).trans hLen
  have h₁ : (Expr.constant a.val : Expr S A).Good B M := a.isLt.le.trans hgB
  have h₂ : (Expr.constant mi.val : Expr S A).Good B M := mi.isLt.le.trans hE'
  let u : Expr S A := .binary .add (.binary .mul (.constant a.val) (.reg r.copies)) (.reg r.targetCopy)
  have huV : u.eval M=(addressedGroup a c).val := by
    change a.val*M.scalar r.copies+M.scalar r.targetCopy=_
    rw [hCopies,hC]; rfl
  have huG : u.Good B M := ⟨⟨h₁,hM.scalar _,by
    change a.val*M.scalar r.copies≤B
    rw [hCopies]
    exact (Nat.mul_le_mul_right _ a.isLt.le).trans hB'⟩,hM.scalar _,by
    change u.eval M≤B
    rw [huV]
    exact (addressedGroup a c).isLt.le.trans hB'⟩
  obtain ⟨hMG,hMV⟩ := pairAddress_good hE u (.constant mi.val) (addressedGroup a c) mi M B huG h₂ huV rfl hLen
  obtain ⟨hReadG,hReadV⟩ := lookup_expr M B r.measurements (address r E a.val mi.val) hM hMs
    (MeasurementTable.index R a c m) hMV hMG
  rw [MeasurementTable.value_index] at hReadV
  obtain ⟨hIG,hIV⟩ := pairAddress_good hE (.reg r.targetLabel) (.constant mi.val) (labelPack hg i) mi M B
    (hM.scalar _) h₂ hL rfl hLen'
  have hCoeffG := signedLookup_good (p:=p) (value hg R) r.magnitudes r.signs _ r.modulus M
    (addressedGroup (labelPack hg i) mi) B hB hM hIG hIV hp hMag hSign
  have hCoeffV := signedLookup_eval (p:=p) (value hg R) r.magnitudes r.signs _ r.modulus M
    (addressedGroup (labelPack hg i) mi) hIV hp hMag.value hSign.value
  rw [value_index] at hCoeffV
  let read := Expr.lookup r.measurements (address r E a.val mi.val)
  let v := Expr.binary .mod read (.reg r.modulus)
  let u' : Expr S A := .binary .mod (.constant D) (.reg r.modulus)
  let z : ℤ := (y a (c,m)).val
  let w := (measurementDigit D (MeasurementTable.measurementCast (y a (c,m)))).val
  have hw : (w : ℤ)=z+D := measurementDigit_value D _
  have hV : v.eval M=w%p := by
    change read.eval M%M.scalar r.modulus=_
    rw [hp,hReadV]
  have hU : u'.eval M=D%p := by simp [u',Expr.eval,Op.eval,hp]
  have hp' : 0 < p := (Fact.out : p.Prime).pos
  have hvLt : v.eval M<p := by rw [hV]; exact Nat.mod_lt _ hp'
  have huLt : u'.eval M<p := by rw [hU]; exact Nat.mod_lt _ hp'
  have hvGood : v.Good B M := ⟨hReadG,hM.scalar _,hvLt.le.trans (by omega)⟩
  have huGood : u'.Good B M := ⟨hD,hM.scalar _,huLt.le.trans (by omega)⟩
  have hAdd : M.scalar r.modulus+v.eval M≤B := by omega
  have hSub : M.scalar r.modulus+v.eval M-u'.eval M≤B := (Nat.sub_le _ _).trans hAdd
  have hCenterG : (center r D E a.val mi.val).Good B M :=
    ⟨⟨⟨hM.scalar _,hvGood,hAdd⟩,huGood,hSub⟩,hM.scalar _,(Nat.mod_le _ _).trans hSub⟩
  have hCenterV : (center r D E a.val mi.val).eval M=(z : ZMod p).val := by
    change (M.scalar r.modulus+v.eval M-u'.eval M)%M.scalar r.modulus=_
    rw [hp,hV,hU,Nat.add_comm p]
    have he := ModularRegister.val_sub_mod (w : ZMod p) ((D : ℕ) : ZMod p)
    simp only [ZMod.val_natCast] at he
    rw [he]
    congr 1
    have hInt : (w:ℤ)-(D:ℤ)=z := by omega
    simpa only [Int.cast_sub,Int.cast_natCast,Int.cast_pow,Int.cast_mul,Nat.cast_pow,Nat.cast_mul] using congrArg (fun n : ℤ => (n : ZMod p)) hInt
  exact modMul_correct r.modulus _ _ _ _ M B hM hp hPB hCoeffG hCenterG hCoeffV hCenterV

end TruthMines.Core.Complexity.SubexponentialSAT.ExceptionalMachine
