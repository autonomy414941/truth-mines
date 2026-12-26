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

/-- Missing normal coefficients represent literal zeroes. This matters
for a null frame, where most contractions vanish before differentiation. -/
structure Jet (R : Type) where
  terms : ℕ → Option R

abbrev SJ := Jet Scalar
abbrev LJ := Jet Linear

namespace Jet
variable {R S U : Type} [Values R] [Values S] [Values U]

def entry (x : Option R) : R := x.getD 0

def atOrder (a : Jet R) (n : ℕ) : R := entry (a.terms n)

def plus : Option R → Option R → Option R
  | none, y => y
  | x, none => x
  | some x, some y => some (x+y)

def negate (x : Option R) := x.map Neg.neg

def times [HMul R S U] : Option R → Option S → Option U
  | none, _ | _, none => none
  | some x, some y => some (x*y)

def accumulate (f : ℕ → Option R) : ℕ → Option R
  | 0 => none
  | n+1 => plus (accumulate f n) (f n)

lemma get_plus (e : Data) (a b : Option R) :
    get e (entry (plus a b)) = get e (entry a) + get e (entry b) := by
  cases a <;> cases b <;> simp [entry, plus, zero_val, add_val]

lemma get_negate (e : Data) (a : Option R) :
    get e (entry (negate a)) = -get e (entry a) := by
  cases a <;> simp [entry, negate, zero_val, neg_val]

lemma get_times [HMul R S U] [Compatible R S U] (e : Data) (a : Option R) (b : Option S) :
    get e (entry (times a b)) = get e (entry a) * get e (entry b) := by
  cases a <;> cases b <;> simp [entry, times, zero_val, Compatible.product_val]

lemma get_accumulate (e : Data) (f : ℕ → Option R) (k : ℕ) :
    get e (entry (accumulate f k)) = ∑ i ∈ Finset.range k, get e (entry (f i)) := by
  induction k with
  | zero => simp [entry, accumulate, zero_val]
  | succ k ih => rw [accumulate, get_plus, ih, Finset.sum_range_succ]

lemma get_derivZ (e : Data) (a : Option R) :
    get e (entry (a.map derivZ)) = D (get e (entry a)) := by
  cases a <;> simp [entry, zero_val, deriv_val]

def cut (x : R) : Jet R := ⟨fun n => match n with | 0 => some x | _+1 => none⟩
def project (a : Jet R) : Jet R := ⟨fun n => match n with | 0 => a.terms 0 | _+1 => none⟩

instance : Zero (Jet R) := ⟨⟨fun _ => none⟩⟩
instance : Add (Jet R) := ⟨fun a b => ⟨fun n => plus (a.terms n) (b.terms n)⟩⟩
instance : Neg (Jet R) := ⟨fun a => ⟨fun n => negate (a.terms n)⟩⟩
instance : Sub (Jet R) := ⟨fun a b => a + -b⟩

def timesNat [HMul Scalar R R] (k : ℕ) (x : R) : R :=
  if k = 1 then x else Scalar.nat k * x

def convolution [HMul R S U] [HMul Scalar U U] (a : Jet R) (b : Jet S) (n : ℕ) :
    Option U :=
  let p (i j : ℕ) := times (a.terms i) (b.terms j)
  match n with
  | 0 => p 0 0
  | 1 => plus (p 0 1) (p 1 0)
  | n+2 => accumulate (fun j => (p j (n+2-j)).map (timesNat ((n+2).choose j))) (n+3)

instance [HMul R S U] [HMul Scalar U U] : HMul (Jet R) (Jet S) (Jet U) :=
  ⟨fun a b => ⟨convolution a b⟩⟩

def rateAt (κ α : Scalar) : ℕ → Scalar
  | 0 => α
  | n+1 => α + Scalar.nat (n+1) * κ

def diff [HMul Scalar R R] (a : Jet R) (κ α ω : Scalar) (i : Fin 4) : Jet R :=
  ⟨match i.val with
    | 0 => fun n => a.terms (n+1)
    | 1 => fun n => times (some (rateAt κ α n)) (a.terms n)
    | 2 => fun n => (a.terms n).map derivZ
    | _ => fun n => times (some ω) (a.terms n)⟩

def normal : SJ := ⟨fun n => if n = 1 then some 1 else none⟩

def sum3 (f : Fin 3 → Jet R) := f 0 + (f 1 + f 2)
def sum4 (f : Fin 4 → Jet R) := f 0 + (f 1 + (f 2 + f 3))

end Jet

def Models {R : Type} [Values R] (e : Data) (a : Jet R) (p : ModeJet.Profile) : Prop :=
  ∀ (n : ℕ) (z : inside), ev z (get e (a.atOrder n)) = p n z

@[simp] lemma get_scalar (e : Data) (x : Scalar) : get e x = x.val e := rfl
@[simp] lemma get_linear (e : Data) (x : Linear) : get e x = x.val e := rfl

end TruthMines.SubextremalKerrHorizonGluing.Expansion
