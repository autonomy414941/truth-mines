module

public import TruthMines.Core.Complexity.ArithmeticCircuit.WallaceProduct.Target
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Native numerical semantics of three supplied rows

The two outputs of each carry-save cell are the low sum bit and the
outgoing carry. A row's carries are moved to the next position.
The top carry cannot be lost when the combined nonnegative value is
strictly below the row's power-of-two capacity.
-/

@[expose] public section
set_option autoImplicit false
open scoped BigOperators
namespace TruthMines.Core.Complexity.DivisionFree.WallaceProduct

/-- Binary rows in least-significant-first order. -/
abbrev Bits (w : ℕ) := Fin w → Bool

def weight {w : ℕ} (a : Bits w) : ℕ := ∑ i : Fin w, 2^i.val*(a i).toNat

def nativeBits {w : ℕ} (a : BitVec w) : Bits w := fun i => a.getLsbD i.val

def packWord {w : ℕ} (a : Bits w) : BitVec w :=
  (BitVec.ofBoolListLE (List.ofFn a)).cast (by simp)

theorem packWord_bit {w : ℕ} (a : Bits w) (i : Fin w) :
    (packWord a).getLsbD i.val = a i := by
  change (BitVec.ofBoolListLE (List.ofFn a)).getLsbD i.val = a i
  rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD]
  simp

theorem native_pack {w : ℕ} (a : BitVec w) : packWord (nativeBits a)=a := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact packWord_bit (nativeBits a) ⟨j,hj⟩

theorem packWord_weight {w : ℕ} (a : Bits w) : (packWord a).toNat = weight a := by
  induction w with
  | zero =>
    have h0 : (packWord a).toNat<1 := (packWord a).isLt
    have h : (packWord a).toNat=0 := by omega
    simpa [weight] using h
  | succ w ih =>
    unfold packWord weight
    simp only [BitVec.toNat_cast]
    rw [List.ofFn_succ,BitVec.ofBoolListLE,BitVec.toNat_concat,Fin.sum_univ_succ]
    have h := ih (fun j : Fin w => a j.succ)
    simp only [packWord,BitVec.toNat_cast,weight] at h
    rw [h]
    simp only [Fin.val_zero,pow_zero,Nat.one_mul,Fin.val_succ,pow_succ]
    rw [Finset.sum_mul,Nat.add_comm]
    apply congrArg (fun k => (a 0).toNat+k)
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem weight_native {w : ℕ} (a : BitVec w) : weight (nativeBits a)=a.toNat := by
  rw [← packWord_weight,native_pack]

def loBit (a b c : Bool) : Bool := (a ^^ b) ^^ c
def hiBit (a b c : Bool) : Bool := (a && b) ^^ ((a ^^ b) && c)

theorem cell_value (a b c : Bool) :
    a.toNat+b.toNat+c.toNat=(loBit a b c).toNat+2*(hiBit a b c).toNat := by
  cases a <;> cases b <;> cases c <;> decide

theorem raw_three_rows {w : ℕ} (a b c : Bits w) :
    weight a+weight b+weight c =
      weight (fun i => loBit (a i) (b i) (c i))+
        2*weight (fun i => hiBit (a i) (b i) (c i)) := by
  simp only [weight,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = (2 : ℕ)^i.val * ((a i).toNat+(b i).toNat+(c i).toNat) := by ring
    _ = _ := by rw [cell_value]; ring

/-- Move each carry to its next-higher position in the same width. -/
def shiftCarry : {w : ℕ} → Bits w → Bits w
  | 0, v => v
  | _w+1, v => Fin.cases false (fun i => v i.castSucc)

theorem shift_with_top {w : ℕ} (hw : 0<w) (a : Bits w) :
    weight (shiftCarry a)+2^w*(a ⟨w-1,by omega⟩).toNat = 2*weight a := by
  cases w with
  | zero => omega
  | succ w =>
    have eq : (⟨w+1-1,by omega⟩ : Fin (w+1))=Fin.last w := Fin.ext (by simp)
    rw [eq]
    unfold weight
    rw [Fin.sum_univ_succ (f:=fun i => 2^i.val*(shiftCarry a i).toNat),
      Fin.sum_univ_castSucc (f:=fun i => 2^i.val*(a i).toNat)]
    simp only [shiftCarry,Fin.cases_zero,Fin.cases_succ,Bool.toNat_false,mul_zero,zero_add,
      Fin.val_succ,Fin.val_castSucc,Fin.val_last,pow_succ]
    rw [Nat.mul_add,Finset.mul_sum]
    ring_nf

/-- The physical shift discards no information for an in-range,
nonnegative sum of the supplied rows. -/
theorem compress_in_range {w : ℕ} (hw : 0<w) (a b c : Bits w)
    (h : weight a+weight b+weight c<2^w) :
    weight (fun i => loBit (a i) (b i) (c i))+
      weight (shiftCarry (fun i => hiBit (a i) (b i) (c i))) =
      weight a+weight b+weight c := by
  let g : Bits w := fun i => hiBit (a i) (b i) (c i)
  have raw := raw_three_rows a b c
  change weight a+weight b+weight c=weight (fun i => loBit (a i) (b i) (c i))+2*weight g at raw
  have shift := shift_with_top hw g
  by_cases e : g ⟨w-1,by omega⟩ = true
  · rw [e,Bool.toNat_true,mul_one] at shift
    omega
  · have e' : g ⟨w-1,by omega⟩ = false := Bool.eq_false_of_not_eq_true e
    rw [e',Bool.toNat_false,mul_zero,add_zero] at shift
    change weight (fun i => loBit (a i) (b i) (c i))+weight (shiftCarry g) = _
    omega

theorem product_fits {n : ℕ} (x y : BitVec n) : x.toNat*y.toNat<2^(2*n) := by
  have hx := x.isLt
  have hy := y.isLt
  rw [Nat.mul_comm 2 n,pow_mul,pow_two]
  exact Nat.mul_lt_mul_of_lt_of_lt hx hy

theorem fullProduct_value {n : ℕ} (x y : BitVec n) : (fullProduct x y).toNat=x.toNat*y.toNat := by
  simp [fullProduct,Nat.mod_eq_of_lt (product_fits x y)]

end TruthMines.Core.Complexity.DivisionFree.WallaceProduct
