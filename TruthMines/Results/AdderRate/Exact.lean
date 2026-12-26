module

public import TruthMines.Results.AdderRate.Polynomial

/-!
# Rational polynomial arithmetic for the two trajectories
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderRate

open Finset Function Real
open scoped Classical

/-- A common positive denominator for the list of integer coefficients. -/
structure Poly where
  nums : List ℤ
  den : ℕ
  pos : 0 < den

namespace Poly

def val (f : Poly) (x : ℝ) := Coeff.value f.nums x / f.den

def X : Poly := ⟨[0,1],1,Nat.zero_lt_one⟩

instance (n : ℕ) : OfNat Poly n := ⟨⟨[Int.ofNat n],1,Nat.zero_lt_one⟩⟩

def frac (n : ℤ) (d : ℕ) : Poly :=
  ⟨[n], max 1 d, lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)⟩

def add (f g : Poly) : Poly :=
  ⟨Coeff.add (Coeff.scale (Int.ofNat g.den) f.nums) (Coeff.scale (Int.ofNat f.den) g.nums),
   Nat.mul f.den g.den, Nat.mul_pos f.pos g.pos⟩

def sub (f g : Poly) : Poly :=
  ⟨Coeff.add (Coeff.scale (Int.ofNat g.den) f.nums) (Coeff.scale (Int.negOfNat f.den) g.nums),
   Nat.mul f.den g.den, Nat.mul_pos f.pos g.pos⟩

def mul (f g : Poly) : Poly :=
  ⟨Coeff.mul f.nums g.nums, Nat.mul f.den g.den, Nat.mul_pos f.pos g.pos⟩

instance : Add Poly := ⟨add⟩
instance : Sub Poly := ⟨sub⟩
instance : Mul Poly := ⟨mul⟩

def pow (f : Poly) : ℕ → Poly
  | 0 => 1
  | n+1 => pow f n * f

instance : Pow Poly ℕ := ⟨pow⟩

theorem val_X (x : ℝ) : X.val x = x := by simp [X, val, Coeff.value]

theorem val_nat (x : ℝ) (n : ℕ) :
    (ofNat(n) : Poly).val x = (n:ℝ) := by
  change Coeff.value [Int.ofNat n] x / (1:ℕ) = _
  simp [Coeff.value]

theorem val_frac (x : ℝ) (n : ℤ) (d : ℕ) (hd : 0 < d) :
    (frac n d).val x = (n:ℝ)/d := by
  simp only [frac, val, Coeff.value, max_eq_right (show 1 ≤ d from hd), mul_zero, add_zero]

theorem val_add (x : ℝ) (f g : Poly) : (f+g).val x = f.val x + g.val x := by
  have hf : 0 < (f.den:ℝ) := by exact_mod_cast f.pos
  have hg : 0 < (g.den:ℝ) := by exact_mod_cast g.pos
  change (add f g).val x = _
  simp only [add, val, Coeff.value_add, Coeff.value_scale, Int.ofNat_eq_natCast, Int.cast_natCast]
  change _ / ((↑(f.den*g.den)):ℝ) = _
  rw [Nat.cast_mul]
  field_simp

theorem val_sub (x : ℝ) (f g : Poly) : (f-g).val x = f.val x - g.val x := by
  have hf : 0 < (f.den:ℝ) := by exact_mod_cast f.pos
  have hg : 0 < (g.den:ℝ) := by exact_mod_cast g.pos
  change (sub f g).val x = _
  simp only [sub, val, Coeff.value_add, Coeff.value_scale, Int.ofNat_eq_natCast, Int.cast_natCast]
  change (_ + (↑(-(↑f.den:ℤ)):ℝ) * _) / ((↑(f.den*g.den)):ℝ) = _
  rw [Nat.cast_mul, Int.cast_neg, Int.cast_natCast]
  field_simp
  ring

theorem val_mul (x : ℝ) (f g : Poly) : (f*g).val x = f.val x * g.val x := by
  change (mul f g).val x = _
  simp only [mul, val, Coeff.value_mul]
  change _ / ((↑(f.den*g.den)):ℝ) = _
  rw [Nat.cast_mul, div_mul_div_comm]

theorem val_pow (x : ℝ) (f : Poly) (k : ℕ) : (f^k).val x = f.val x^k := by
  induction k with
  | zero => change (1:Poly).val x = _; simp [val_nat]
  | succ k ih =>
    change (f^k*f).val x = _
    rw [val_mul, ih, pow_succ]

def check (f : Poly) := Coeff.check f.nums

theorem nonneg {f : Poly} (h : f.check = true) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    0 ≤ f.val x :=
  div_nonneg (Coeff.sound _ h hx hu) (by positivity)

theorem le {f g : Poly} (h : (g-f).check = true) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    f.val x ≤ g.val x := by
  have hh := nonneg h hx hu
  rwa [val_sub, sub_nonneg] at hh

end Poly

end TruthMines.Results.AdderRate
