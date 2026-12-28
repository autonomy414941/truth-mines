module

public import TruthMines.Core.Complexity.SubexponentialSAT.BoundedStraight
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Polynomial.Coeff

/-! Genuine prime-residue arithmetic on bounded natural registers.
Only reduced coefficients, and products of two bounded residues,
ever enter the machine's unary scalar stacks. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.ModularRegister

open FiniteStackTM2.Structured BoundedLanguage RegisterBinary

variable {p : ℕ} [Fact p.Prime]

theorem val_add_mod (x y : ZMod p) : (x.val+y.val)%p=(x+y).val := by
  have he : (((x.val+y.val : ℕ) : ZMod p))=x+y := by
    rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  simpa only [ZMod.val_natCast] using congrArg ZMod.val he

theorem val_mul_mod (x y : ZMod p) : (x.val*y.val)%p=(x*y).val := by
  have he : (((x.val*y.val : ℕ) : ZMod p))=x*y := by
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  simpa only [ZMod.val_natCast] using congrArg ZMod.val he

theorem val_sub_mod (x y : ZMod p) : (x.val+p-y.val)%p=(x-y).val := by
  have hy := ZMod.val_lt y
  have he : (((x.val+p-y.val : ℕ) : ZMod p))=x-y := by
    rw [Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    simp
  simpa only [ZMod.val_natCast] using congrArg ZMod.val he

inductive ModOp
  | add | sub | mul
  deriving DecidableEq

def ModOp.eval (op : ModOp) (x y : ZMod p) : ZMod p :=
  match op with | .add => x+y | .sub => x-y | .mul => x*y

variable {S A : Type} [DecidableEq S] [DecidableEq A]

def modBinary (op : ModOp) (dst tmp x y modReg : S) : BoundedLanguage.Cmd S A :=
  .seq (match op with
    | .add => .assign .add tmp x y
    | .sub => .seq (.assign .add tmp x modReg) (.assign .sub tmp tmp y)
    | .mul => .assign .mul tmp x y)
    (.assign .mod dst tmp modReg)

omit [DecidableEq S] [DecidableEq A] in
theorem modBinary_writesScalar (op : ModOp) (dst tmp x y modReg z : S) (hd : dst≠z) (ht : tmp≠z) :
    ¬(modBinary op dst tmp x y modReg : BoundedLanguage.Cmd S A).writesScalar z := by
  cases op <;> simp [modBinary,BoundedLanguage.Cmd.writesScalar,hd,ht]

omit [DecidableEq S] [DecidableEq A] in
theorem modBinary_writesArray (op : ModOp) (dst tmp x y modReg : S) (a : A) :
    ¬(modBinary op dst tmp x y modReg : BoundedLanguage.Cmd S A).writesArray a := by
  cases op <;> simp [modBinary,BoundedLanguage.Cmd.writesArray]

/-- The actual modular arithmetic operation uses at most three
high-level bounded instructions and leaves every nonoutput,
nonscratch scalar and every array unchanged. -/
theorem modBinary_exec (op : ModOp) (dst tmp x y modReg : S) (M : Registers S A)
    (hym : y≠tmp) (hpm : modReg≠tmp)
    (B : ℕ) (hB : (p+1)^2≤B) (hb : Bounded B M) (X Y : ZMod p)
    (hx : M.scalar x=X.val) (hy : M.scalar y=Y.val) (hp : M.scalar modReg=p) :
    ∃ N t, t≤3 ∧ BoundedLanguage.Exec B (modBinary op dst tmp x y modReg) M N t ∧
      Bounded B N ∧ N.scalar dst=(op.eval X Y).val := by
  have hxp := ZMod.val_lt X
  have hyp := ZMod.val_lt Y
  have hpb : p≤B := by nlinarith
  have hres (z : ZMod p) : z.val≤B := (ZMod.val_lt z).le.trans hpb
  cases op with
  | add =>
    let P := M.setScalar tmp (X.val+Y.val)
    let N := P.setScalar dst (X+Y).val
    have hP : Bounded B P := hb.setScalar _ _ (by nlinarith)
    have hN : Bounded B N := hP.setScalar _ _ (hres _)
    have h₁ : BoundedLanguage.Exec B (.assign .add tmp x y) M P 1 := by
      simpa [P,Op.eval,hx,hy] using BoundedLanguage.Exec.assign M .add tmp x y hb
    have h₂ : BoundedLanguage.Exec B (.assign .mod dst tmp modReg) P N 1 := by
      simpa [N,P,Op.eval,Registers.scalar_set_ne _ hpm,hp,val_add_mod] using
        BoundedLanguage.Exec.assign P .mod dst tmp modReg hP
    exact ⟨N,2,by decide,BoundedLanguage.Exec.seq h₁ h₂,hN,by simp [N,ModOp.eval]⟩
  | mul =>
    let P := M.setScalar tmp (X.val*Y.val)
    let N := P.setScalar dst (X*Y).val
    have hP : Bounded B P := hb.setScalar _ _ ((Nat.mul_le_mul hxp.le hyp.le).trans (by nlinarith))
    have hN : Bounded B N := hP.setScalar _ _ (hres _)
    have h₁ : BoundedLanguage.Exec B (.assign .mul tmp x y) M P 1 := by
      simpa [P,Op.eval,hx,hy] using BoundedLanguage.Exec.assign M .mul tmp x y hb
    have h₂ : BoundedLanguage.Exec B (.assign .mod dst tmp modReg) P N 1 := by
      simpa [N,P,Op.eval,Registers.scalar_set_ne _ hpm,hp,val_mul_mod] using
        BoundedLanguage.Exec.assign P .mod dst tmp modReg hP
    exact ⟨N,2,by decide,BoundedLanguage.Exec.seq h₁ h₂,hN,by simp [N,ModOp.eval]⟩
  | sub =>
    let P := M.setScalar tmp (X.val+p)
    let Q := P.setScalar tmp (X.val+p-Y.val)
    let N := Q.setScalar dst (X-Y).val
    have hP : Bounded B P := hb.setScalar _ _ (by nlinarith)
    have hQ : Bounded B Q := hP.setScalar _ _ ((Nat.sub_le _ _).trans (by nlinarith))
    have hN : Bounded B N := hQ.setScalar _ _ (hres _)
    have h₁ : BoundedLanguage.Exec B (.assign .add tmp x modReg) M P 1 := by
      simpa [P,Op.eval,hx,hp] using BoundedLanguage.Exec.assign M .add tmp x modReg hb
    have h₂ : BoundedLanguage.Exec B (.assign .sub tmp tmp y) P Q 1 := by
      simpa [P,Q,Op.eval,Registers.scalar_set_ne _ hym,hy] using
        BoundedLanguage.Exec.assign P .sub tmp tmp y hP
    have h₃ : BoundedLanguage.Exec B (.assign .mod dst tmp modReg) Q N 1 := by
      simpa [P,Q,N,Op.eval,Registers.scalar_set_ne _ hpm,hp,val_sub_mod] using
        BoundedLanguage.Exec.assign Q .mod dst tmp modReg hQ
    exact ⟨N,3,by decide,BoundedLanguage.Exec.seq (BoundedLanguage.Exec.seq h₁ h₂) h₃,hN,by simp [N,ModOp.eval]⟩

end TruthMines.Core.Complexity.SubexponentialSAT.ModularRegister
