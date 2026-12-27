module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpansionGrid
public import TruthMines.Results.SubextremalKerrHorizonGluing.LatitudeEulerAlgebra
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Sparse arithmetic for scalar coefficients
-/

@[expose] public section
noncomputable section

namespace TruthMines.SubextremalKerrHorizonGluing.Expansion

open Substitution Latitude

/-! ## Sparse arithmetic and exact zero tests -/

section ExpansionCode

/-- A missing entry stands for a literal zero and propagates without
constructing a common denominator. -/
inductive Code where
  | zero
  | frac (a : Fraction Size)

namespace Code

instance : Zero Code := ⟨zero⟩
instance : One Code := ⟨frac ⟨1,0⟩⟩
instance : Add Code := ⟨fun a b =>
  match a,b with
  | zero, x => x
  | x, zero => x
  | frac x, frac y => frac (Fraction.add denominators x y)⟩

instance : Neg Code := ⟨fun a => match a with
  | zero => zero
  | frac x => frac x.neg⟩
instance : Sub Code := ⟨fun a b => a + -b⟩
instance : Mul Code := ⟨fun a b =>
  match a,b with
  | zero, _ => zero
  | _, zero => zero
  | frac x, frac y => frac (x.mul y)⟩

def coeff (n : Num) := frac ⟨n,0⟩
def nat (n : ℕ) := coeff (int n)

def single (i : Slot) : Exponents := fun j => if j = i then 1 else 0
def reciprocal (i : Slot) : Code := frac ⟨1, single i⟩

def check : Code → Bool
  | zero => true
  | frac a =>
      a.num.re == 0 && a.num.im == 0 &&
      decide (a.num.size.1 < bz) && decide (a.num.size.2.1 < bb) &&
      decide (a.num.size.2.2.1 < bm)

def represents (e : Data) (x : A) : Code → Prop
  | zero => x = 0
  | frac a => Encodes (basis e) x a

end Code

namespace Code.represents
variable {e : Data} {x y : A} {a b : Code}

lemma zero (e : Data) : represents e 0 0 := rfl
lemma one (e : Data) : represents e 1 1 := Encodes.num (Matches.one _)

lemma coeff {c : Num} (h : Matches (grid e) x c) :
    represents e x (Code.coeff c) := Encodes.num h

lemma nat (e : Data) (n : ℕ) : represents e (n:A) (Code.nat n) := by
  rw [← Int.cast_natCast]
  exact coeff (match_int e _)

lemma add (hx : represents e x a) (hy : represents e y b) : represents e (x+y) (a+b) := by
  cases a with
  | zero => rw [show x = 0 from hx, zero_add]; exact hy
  | frac a =>
    cases b with
    | zero => rw [show y = 0 from hy, add_zero]; exact hx
    | frac b => exact Encodes.add hx hy

lemma neg (hx : represents e x a) : represents e (-x) (-a) := by
  cases a with
  | zero => rw [show x = 0 from hx, neg_zero]; exact zero _
  | frac _ => exact Encodes.neg hx

lemma mul (hx : represents e x a) (hy : represents e y b) : represents e (x*y) (a*b) := by
  cases a with
  | zero => rw [show x = 0 from hx, zero_mul]; exact zero _
  | frac a =>
    cases b with
    | zero => rw [show y = 0 from hy, mul_zero]; exact zero _
    | frac b => exact Encodes.mul hx hy

lemma inverse (i : Slot) (hx : x * factors e i = 1) :
    represents e x (Code.reciprocal i) := by
  have he : factor (factors e) (Code.single i) = factors e i := by
    simp [factor, Code.single]
  change Matches (grid e) (x * factor (factors e) (Code.single i)) 1
  rw [he, hx]
  exact Matches.one _

theorem sound (hx : represents e x a) (ha : a.check = true) : x = 0 := by
  cases a with
  | zero => exact hx
  | frac a =>
    simp only [Code.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ha
    obtain ⟨⟨⟨⟨hr,hi⟩,hz⟩,hb⟩,hm⟩ := ha
    exact Encodes.sound hx hr hi ⟨hz,hb,hm,trivial⟩
end Code.represents

end ExpansionCode

/-! ## Derivatives and finite sums for the coefficient calculation -/

section ExpansionLeibniz

open Finset

def higher (n : ℕ) (f : A) := D^[n] f

@[simp] lemma higher_zero (f : A) : higher 0 f = f := rfl

lemma higher_succ (n : ℕ) (f : A) : higher (n+1) f = D (higher n f) :=
  Function.iterate_succ_apply' _ _ _

lemma higher_shift (n : ℕ) (f : A) : higher (n+1) f = higher n (D f) :=
  Function.iterate_succ_apply _ _ _

@[simp] lemma higher_vanish (n : ℕ) : higher n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [higher_succ, ih, D_zero]

lemma higher_add (n : ℕ) (x y : A) : higher n (x+y) = higher n x + higher n y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [higher_succ, ih, D_add]

lemma higher_neg (n : ℕ) (x : A) : higher n (-x) = -higher n x := by
  have h := higher_add n x (-x)
  simpa using (eq_neg_of_add_eq_zero_left (show higher n (-x)+higher n x = 0 by
    rw [add_comm, ← h, add_neg_cancel, higher_vanish]))

lemma D_sum {ι : Type} (s : Finset ι) (f : ι → A) :
    D (∑ i ∈ s, f i) = ∑ i ∈ s, D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, D_add, ih, sum_insert ha]

lemma leibniz (n : ℕ) (x y : A) :
    higher n (x*y) = ∑ i ∈ range (n+1), (n.choose i : A) * higher i x * higher (n-i) y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [higher_succ, ih, D_sum]
    simp only [D_mul, D_nat, zero_mul, zero_add, ← higher_succ, sum_add_distrib]
    rw [sum_range_succ' (fun i => ((n+1).choose i:A)*higher i x*higher (n+1-i) y),
      sum_range_succ' (fun i => (n.choose i:A)*higher i x*higher (n-i+1) y)]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
      Nat.choose_succ_succ, Nat.cast_add, add_mul, sum_add_distrib, Nat.add_sub_add_right]
    rw [sum_range_succ (fun i => (n.choose (i+1):A)*higher (i+1) x*higher (n-i) y)]
    simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero, add_assoc]
    congr 2
    apply sum_congr rfl
    intro i hi
    rw [show n-(i+1)+1 = n-i by have := mem_range.mp hi; omega]

/-- A sharing-friendly fold for zero testing in the kernel. -/
def total {R : Type} [Add R] [Zero R] (f : ℕ → R) : ℕ → R
  | 0 => 0
  | j+1 => total f j + f j

lemma code_sum {e : Data} (n : ℕ) {f : ℕ → A} {c : ℕ → Code}
    (hf : ∀ i < n, Code.represents e (f i) (c i)) :
    Code.represents e (∑ i ∈ range n, f i) (total c n) := by
  induction n with
  | zero => rw [sum_range_zero]; exact Code.represents.zero _
  | succ n ih =>
    rw [sum_range_succ, total]
    exact (ih (fun i hi => hf i (by omega))).add (hf n (by omega))

def chooseScale (n i : ℕ) (a : Code) : Code :=
  if n.choose i = 1 then a else Code.nat (n.choose i) * a

lemma match_choose {e : Data} {x : A} {a : Code}
    (hx : Code.represents e x a) (n i : ℕ) :
    Code.represents e ((n.choose i:A)*x) (chooseScale n i a) := by
  unfold chooseScale
  split
  · rename_i h
    rwa [h, Nat.cast_one, one_mul]
  · exact (Code.represents.nat e _).mul hx

/-- A derivative of order zero or one does not require a binomial sum. -/
def product (a b : ℕ → Code) : ℕ → Code
  | 0 => a 0*b 0
  | 1 => a 0*b 1 + a 1*b 0
  | n+2 => total (fun i => chooseScale (n+2) i (a i) * b (n+2-i)) (n+3)

lemma product_eq (a b : ℕ → Code) (n : ℕ) : product a b n =
    total (fun i => chooseScale n i (a i) * b (n-i)) (n+1) := by
  rcases n with _|_|n <;> rfl

end ExpansionLeibniz

/-! ## Scalar coefficients with checked codes for all latitude derivatives -/

open Finset

structure Scalar where
  val : Data → A
  code : ℕ → Code
  valid : ∀ e n, Code.represents e (higher n (val e)) (code n)

namespace Scalar

def D₁ (f : Scalar) : Scalar where
  val e := D (f.val e)
  code n := f.code (n+1)
  valid e n := by rw [← higher_shift]; exact f.valid e _

def const (v : Data → A) (c : Code)
    (h : ∀ e, Code.represents e (v e) c) (hd : ∀ e, D (v e) = 0) : Scalar where
  val := v
  code
    | 0 => c
    | _+1 => 0
  valid e n := by
    cases n with
    | zero => exact h e
    | succ n =>
      rw [higher_shift, hd, higher_vanish]
      exact Code.represents.zero _

instance : Zero Scalar :=
  ⟨const (fun _ => 0) 0 Code.represents.zero (fun _ => D_zero)⟩

instance : One Scalar :=
  ⟨const (fun _ => 1) 1 Code.represents.one (fun _ => D_one)⟩

def nat (n : ℕ) :=
  const (fun _ => (n : A)) (Code.nat n) (fun e => Code.represents.nat e n) (fun _ => D_nat _)

instance (n : ℕ) [n.AtLeastTwo] : OfNat Scalar n := ⟨nat n⟩

def spinVar := const (fun e => C e.b) (.coeff rot)
  (fun e => .coeff (match_rot e)) (fun _ => D_C _)

def modeVar := const (fun e => C e.m) (.coeff az)
  (fun e => .coeff (match_az e)) (fun _ => D_C _)

def imaginary := const (fun _ => C Complex.I) (.coeff Number.imag)
  (fun e => .coeff (Matches.imag (grid e))) (fun _ => D_C _)

def latitude : Scalar where
  val _ := Z
  code
    | 0 => .coeff lat
    | 1 => 1
    | _+2 => 0
  valid e n := by
    rcases n with _ | _ | n
    · exact .coeff (match_lat e)
    · rw [higher_shift, D_Z, higher_zero]
      exact .one e
    · rw [higher_shift, D_Z, higher_shift, D_one, higher_vanish]
      exact .zero e

instance : Add Scalar := ⟨fun f g => {
  val := fun e => f.val e + g.val e
  code := fun n => f.code n + g.code n
  valid := fun e n => by rw [higher_add]; exact (f.valid e n).add (g.valid e n) }⟩

instance : Neg Scalar := ⟨fun f => {
  val := fun e => -f.val e
  code := fun n => -f.code n
  valid := fun e n => by rw [higher_neg]; exact (f.valid e n).neg }⟩

instance : Sub Scalar := ⟨fun f g => f + -g⟩

instance : Mul Scalar := ⟨fun f g => {
  val := fun e => f.val e * g.val e
  code := product f.code g.code
  valid := fun e n => by
    rw [leibniz, product_eq]
    exact code_sum _ (fun i _ => (match_choose (f.valid e i) n i).mul (g.valid e _)) }⟩

def power (f : Scalar) : ℕ → Scalar
  | 0 => 1
  | n+1 => power f n * f

instance : Pow Scalar ℕ := ⟨power⟩

@[simp] lemma val_zero (e : Data) : (0:Scalar).val e = 0 := rfl
@[simp] lemma val_one (e : Data) : (1:Scalar).val e = 1 := rfl
@[simp] lemma val_nat (e : Data) (n : ℕ) : (nat n).val e = n := rfl
@[simp] lemma val_ofNat (e : Data) (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : Scalar).val e = (n:A) := rfl
@[simp] lemma val_mul (e : Data) (f g : Scalar) : (f*g).val e = f.val e * g.val e := rfl
@[simp] lemma val_add (e : Data) (f g : Scalar) : (f+g).val e = f.val e + g.val e := rfl
@[simp] lemma val_neg (e : Data) (f : Scalar) : (-f).val e = -f.val e := rfl
@[simp] lemma val_sub (e : Data) (f g : Scalar) : (f-g).val e = f.val e - g.val e :=
  (sub_eq_add_neg _ _).symm
@[simp] lemma val_pow (e : Data) (f : Scalar) (n : ℕ) : (f^n).val e = f.val e ^ n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    change (f^n * f).val e = _
    rw [val_mul, ih, pow_succ]
@[simp] lemma val_D (e : Data) (f : Scalar) : f.D₁.val e = D (f.val e) := rfl
@[simp] lemma val_spin (e : Data) : spinVar.val e = C e.b := rfl
@[simp] lemma val_mode (e : Data) : modeVar.val e = C e.m := rfl
@[simp] lemma val_i (e : Data) : imaginary.val e = C Complex.I := rfl
@[simp] lemma val_lat (e : Data) : latitude.val e = Z := rfl

theorem test (f : Scalar) (h : (f.code 0).check = true) (e : Data) : f.val e = 0 :=
  (f.valid e 0).sound h

end Scalar

end TruthMines.SubextremalKerrHorizonGluing.Expansion
