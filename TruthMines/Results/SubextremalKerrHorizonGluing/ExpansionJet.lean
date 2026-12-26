module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpansionLinear
public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpansionInverse
public import TruthMines.Results.SubextremalKerrHorizonGluing.ModeJet

/-!
# Unnormalised normal jets over the scalar and linear coefficient types
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Expansion
open Substitution Latitude


class Values (R : Type) extends Zero R, Add R, Neg R, Sub R where
  get : Data → R → A
  derivZ : R → R
  zero_val : ∀ e, get e 0 = 0
  add_val : ∀ e f g, get e (f+g) = get e f + get e g
  neg_val : ∀ e f, get e (-f) = -get e f
  sub_val : ∀ e f g, get e (f-g) = get e f - get e g
  deriv_val : ∀ e f, get e (derivZ f) = D (get e f)

instance : Values Scalar where
  get e f := f.val e
  derivZ := Scalar.D₁
  zero_val := Scalar.val_zero
  add_val := Scalar.val_add
  neg_val := Scalar.val_neg
  sub_val := Scalar.val_sub
  deriv_val := Scalar.val_D

instance : Values Linear where
  get e f := f.val e
  derivZ := Linear.D₁
  zero_val := Linear.val_zero
  add_val := Linear.val_add
  neg_val := Linear.val_neg
  sub_val := Linear.val_sub
  deriv_val := Linear.val_D

open Values

class Compatible (R S U : Type) [Values R] [Values S] [Values U] [HMul R S U] : Prop where
  product_val : ∀ e (x : R) (y : S), get e (x*y) = get e x * get e y

instance : Compatible Scalar Scalar Scalar := ⟨Scalar.val_mul⟩
instance : Compatible Scalar Linear Linear := ⟨Linear.val_left⟩
instance : Compatible Linear Scalar Linear := ⟨Linear.val_right⟩

structure Jet (R : Type) where
  atOrder : ℕ → R

abbrev SJ := Jet Scalar
abbrev LJ := Jet Linear

namespace Jet
variable {R S U : Type} [Values R] [Values S] [Values U]

def cut (x : R) : Jet R := ⟨fun n => match n with | 0 => x | _+1 => 0⟩
def project (a : Jet R) : Jet R := cut (a.atOrder 0)

instance : Zero (Jet R) := ⟨⟨fun _ => 0⟩⟩
instance : Add (Jet R) := ⟨fun a b => ⟨fun n => a.atOrder n + b.atOrder n⟩⟩
instance : Sub (Jet R) := ⟨fun a b => ⟨fun n => a.atOrder n - b.atOrder n⟩⟩
instance : Neg (Jet R) := ⟨fun a => ⟨fun n => -a.atOrder n⟩⟩

def timesNat [HMul Scalar R R] (k : ℕ) (x : R) : R :=
  if k = 1 then x else Scalar.nat k * x

def convolution [HMul R S U] [HMul Scalar U U] (a : Jet R) (b : Jet S) (n : ℕ) : U :=
  match n with
    | 0 => a.atOrder 0 * b.atOrder 0
    | 1 => a.atOrder 0 * b.atOrder 1 + a.atOrder 1 * b.atOrder 0
    | n+2 => total (fun j => timesNat ((n+2).choose j)
        (a.atOrder j * b.atOrder (n+2-j))) (n+3)

instance [HMul R S U] [HMul Scalar U U] : HMul (Jet R) (Jet S) (Jet U) :=
  ⟨fun a b => ⟨convolution a b⟩⟩

def rateAt (κ α : Scalar) : ℕ → Scalar
  | 0 => α
  | n+1 => α + Scalar.nat (n+1) * κ

def diff [HMul Scalar R R] (a : Jet R) (κ α ω : Scalar) (i : Fin 4) : Jet R :=
  ⟨match i.val with
    | 0 => fun n => a.atOrder (n+1)
    | 1 => fun n => rateAt κ α n * a.atOrder n
    | 2 => fun n => derivZ (a.atOrder n)
    | _ => fun n => ω * a.atOrder n⟩

def normal : SJ := ⟨fun n => if n = 1 then 1 else 0⟩

def sum3 (f : Fin 3 → Jet R) := f 0 + (f 1 + f 2)
def sum4 (f : Fin 4 → Jet R) := f 0 + (f 1 + (f 2 + f 3))

end Jet

def Models {R : Type} [Values R] (e : Data) (a : Jet R) (p : ModeJet.Profile) : Prop :=
  ∀ (n : ℕ) (z : inside), ev z (get e (a.atOrder n)) = p n z

@[simp] lemma get_scalar (e : Data) (x : Scalar) : get e x = x.val e := rfl
@[simp] lemma get_linear (e : Data) (x : Linear) : get e x = x.val e := rfl

end TruthMines.SubextremalKerrHorizonGluing.Expansion
