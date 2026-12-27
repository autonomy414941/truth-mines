module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpansionLeibniz

/-!
# Scalar coefficients with checked codes for all latitude derivatives
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Expansion
open Substitution Latitude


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
