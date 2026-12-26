module

public import TruthMines.Results.CyclicTripleBasis.Blocks
public import TruthMines.Results.CyclicTripleBasis.Digit

/-! # Two levels of a cyclic group, with no coprimality assumption -/

@[expose] public section

namespace TruthMines.Results.CyclicTripleBasis

variable {a b : ℕ}

def down (a b : ℕ) : ZMod (a * b) →+* ZMod a :=
  ZMod.castHom (dvd_mul_right a b) _

def highVal (a : ℕ) (x : ZMod b) : ZMod (a * b) := a * (x.val : ZMod (a * b))

private lemma highVal_cast (a : ℕ) [NeZero b] (z : ℤ) :
    highVal a (z : ZMod b) = a * (z : ZMod (a * b)) := by
  have he : (((z : ZMod b).val : ℤ) : ZMod b) = (z : ZMod b) := by simp
  have h := cast_diff_dvd he
  have hd : ((a * b : ℕ) : ℤ) ∣ a * ((z : ZMod b).val : ℤ) - a * z := by
    rw [← mul_sub, Nat.cast_mul]
    exact mul_dvd_mul_left _ h
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hd
  simpa [highVal] using this.symm

def up (a b : ℕ) [NeZero b] : ZMod b →+ ZMod (a * b) where
  toFun := highVal a
  map_zero' := by simp [highVal]
  map_add' x y := by
    have H := highVal_cast (b := b) a ((x.val : ℤ) + y.val)
    simpa [highVal, mul_add] using H

lemma up_inj [NeZero a] [NeZero b] : Function.Injective (up a b) := by
  intro x y he
  change highVal a x = highVal a y at he
  have hh : (((a : ℤ) * x.val : ℤ) : ZMod (a * b)) = ((a * (y.val : ℤ) : ℤ) : ZMod (a * b)) := by
    simpa only [Int.cast_mul, Int.cast_natCast, highVal] using he
  have hd := cast_diff_dvd hh
  rw [← mul_sub, Nat.cast_mul] at hd
  have hn : (a : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne a
  have H := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr ((mul_dvd_mul_iff_left hn).mp hd)
  simpa using H.symm

def stack (x : ZMod a) (y : ZMod b) [NeZero b] : ZMod (a * b) := x.val + up a b y

lemma down_stack [NeZero a] [NeZero b] (x : ZMod a) (y : ZMod b) :
    down a b (stack x y) = x := by
  change down a b ((x.val : ZMod (a*b)) + a * y.val) = x
  simp

def quotientDigit (x : ZMod (a * b)) [NeZero a] [NeZero b] : Fin b :=
  ⟨x.val / a, Nat.div_lt_of_lt_mul (x.val_lt)⟩

lemma eq_of_digits [NeZero a] [NeZero b] {x y : ZMod (a * b)}
    (hd : down a b x = down a b y) (hu : quotientDigit x = quotientDigit y) : x = y := by
  have he : x.val % a = y.val % a := by
    rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, map_natCast, map_natCast] at hd
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hd
  have hh : x.val / a = y.val / a := congrArg Fin.val hu
  apply ZMod.val_injective
  calc
    x.val = x.val % a + a * (x.val / a) := (Nat.mod_add_div _ _).symm
    _ = y.val := by rw [he, hh, Nat.mod_add_div]

/-- Every signed sum with two positive and two negative terms has an
integer representative in a fixed interval of length four times the base. -/
def fourCode [NeZero a] (x y z w : ZMod a) : Fin (4 * a) :=
  ⟨x.val + z.val + 2 * a - y.val - w.val, by
    have := ZMod.val_lt x
    have := ZMod.val_lt z
    omega⟩

lemma fourCode_eq [NeZero a] {x y z w X Y Z W : ZMod a}
    (h : fourCode x y z w = fourCode X Y Z W) :
    (x.val : ℤ) - y.val + ((z.val : ℤ) - w.val) =
    (X.val : ℤ) - Y.val + ((Z.val : ℤ) - W.val) := by
  have he := congrArg Fin.val h
  simp only [fourCode] at he
  have := y.val_lt
  have := w.val_lt
  have := Y.val_lt
  have := W.val_lt
  omega

end TruthMines.Results.CyclicTripleBasis
