module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpansionLinear
public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpansionInverse
public import TruthMines.Results.SubextremalKerrHorizonGluing.ModeJet

/-!
# Normal jets and their interpretation as fields
-/

@[expose] public section
noncomputable section

namespace TruthMines.SubextremalKerrHorizonGluing.Expansion

open Substitution Latitude

/-! ## Unnormalised normal jets over the scalar and linear coefficient types -/

section ExpansionJet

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

end ExpansionJet

/-! ## Evaluation commutes with the operations of the normal-jet calculus -/

open Values Finset Filter Set Topology
variable {R S U : Type} [Values R] [Values S] [Values U]

lemma eval_total (e : Data) (z : inside) (f : ℕ → R) (n : ℕ) :
    ev z (get e (total f n)) = ∑ i ∈ range n, ev z (get e (f i)) := by
  induction n with
  | zero => rw [total, zero_val, map_zero, sum_range_zero]
  | succ n ih => rw [total, add_val, map_add, ih, sum_range_succ]

lemma eval_scale [HMul Scalar R R] [Compatible Scalar R R] (e : Data) (z : inside)
    (n : ℕ) (x : R) : ev z (get e (Jet.timesNat n x)) = (n:ℂ)*ev z (get e x) := by
  unfold Jet.timesNat
  split
  · rename_i h
    simp [h]
  · rw [Compatible.product_val, get_scalar, Scalar.val_nat, map_mul, map_natCast]

namespace Models
variable {e : Data} {a b : Jet R} {p q : ModeJet.Profile}

lemma zero (e : Data) : Models e (0 : Jet R) 0 := by
  intro n z
  change ev z (get e (0:R)) = 0
  rw [zero_val, map_zero]

lemma cut {s : R} {f : ℝ → ℂ} (h : ∀ z : inside, ev z (get e s) = f z) :
    Models e (Jet.cut s) (ModeJet.base f) := by
  rintro (_ | n) z
  · exact h z
  · exact (zero e (R := R)) 0 z

lemma constant {s : Scalar} {c : ℂ} (h : s.val e = C c) :
    Models e (Jet.cut s) (ModeJet.base fun _ => c) :=
  cut fun z => by rw [get_scalar, h, ev_C]

lemma normal (e : Data) : Models e Jet.normal (fun n _ => if n = 1 then 1 else 0) := by
  intro n z
  by_cases h : n = 1 <;> simp [Jet.normal, Jet.atOrder, Jet.entry, h]

lemma project (ha : Models e a p) :
    Models e a.project (ModeJet.base (p 0)) := by
  rintro (_ | n) z
  · exact ha 0 z
  · exact (zero e (R := R)) 0 z

lemma add (ha : Models e a p) (hb : Models e b q) : Models e (a+b) (p+q) := by
  intro n z
  change ev z (get e (Jet.entry (Jet.plus (a.terms n) (b.terms n)))) = p n z + q n z
  rw [Jet.get_plus, map_add]
  exact congrArg₂ (· + ·) (ha n z) (hb n z)

lemma neg (ha : Models e a p) : Models e (-a) (-p) := by
  intro n z
  change ev z (get e (Jet.entry (Jet.negate (a.terms n)))) = -p n z
  rw [Jet.get_negate, map_neg]
  exact congrArg Neg.neg (ha n z)

lemma sub (ha : Models e a p) (hb : Models e b q) : Models e (a-b) (p-q) := by
  rw [sub_eq_add_neg p]
  exact ha.add hb.neg

lemma eval_product [HMul R S U] [Compatible R S U] {b : Jet S}
    (ha : Models e a p) (hb : Models e b q) (i j : ℕ) (z : inside) :
    ev z (get e (Jet.entry (Jet.times (a.terms i) (b.terms j)))) = p i z * q j z := by
  rw [Jet.get_times, map_mul]
  exact congrArg₂ (· * ·) (ha i z) (hb j z)

lemma eval_option_scale [HMul Scalar R R] [Compatible Scalar R R] (e : Data)
    (z : inside) (n : ℕ) (x : Option R) :
    ev z (get e (Jet.entry (x.map (Jet.timesNat n)))) = (n:ℂ) * ev z (get e (Jet.entry x)) := by
  cases x with
  | none => simp [Jet.entry, zero_val]
  | some x => exact eval_scale e z n x

lemma mul [HMul R S U] [Compatible R S U] [HMul Scalar U U] [Compatible Scalar U U]
    {b : Jet S} (ha : Models e a p) (hb : Models e b q) :
    Models e (a*b) (ModeJet.convolution p q) := by
  intro n z
  change ev z (get e (Jet.entry (Jet.convolution a b n))) = _
  rcases n with _|_|n
  · rw [Jet.convolution, eval_product ha hb]
    simp [ModeJet.convolution]
  · rw [Jet.convolution, Jet.get_plus, map_add, eval_product ha hb, eval_product ha hb]
    simp [ModeJet.convolution, sum_range_succ]
  · rw [Jet.convolution, Jet.get_accumulate, map_sum, ModeJet.convolution]
    refine sum_congr rfl fun j _ => ?_
    rw [eval_option_scale, eval_product ha hb, mul_assoc]

lemma sum3 {a : Fin 3 → Jet R} {p : Fin 3 → ModeJet.Profile}
    (h : ∀ i, Models e (a i) (p i)) :
    Models e (Jet.sum3 a) (fun n z => ∑ i, p i n z) := by
  intro n z
  simpa [Fin.sum_univ_succ] using! ((h 0).add ((h 1).add (h 2))) n z

lemma sum4 {a : Fin 4 → Jet R} {p : Fin 4 → ModeJet.Profile}
    (h : ∀ i, Models e (a i) (p i)) :
    Models e (Jet.sum4 a) (fun n z => ∑ i, p i n z) := by
  intro n z
  simpa [Fin.sum_univ_succ] using! ((h 0).add ((h 1).add ((h 2).add (h 3)))) n z

lemma diff [HMul Scalar R R] [Compatible Scalar R R] (ha : Models e a p)
    {κ α ω : Scalar} {k r : ℝ} {m : ℤ}
    (hk : κ.val e = C k) (hr : α.val e = C r) (hw : ω.val e = C (Complex.I*m))
    (i : Fin 4) : Models e (a.diff κ α ω i) (ModeJet.partialJet k r m p i) := by
  intro n z
  fin_cases i
  · exact ha (n+1) z
  · change ev z (get e (Jet.entry (Jet.times (some (Jet.rateAt κ α n)) (a.terms n)))) =
      ((r + n*k : ℝ) : ℂ) * p n z
    rw [Jet.get_times, map_mul]
    change ev z ((Jet.rateAt κ α n).val e) * ev z (get e (a.atOrder n)) = _
    rw [ha]
    cases n <;> simp [Jet.rateAt, hk, hr]
  · have hh : p n =ᶠ[𝓝 z.val] Latitude.extend (get e (a.atOrder n)) := by
      filter_upwards [isOpen_Ioo.mem_nhds z.property] with t ht
      rw [extend_eq ht]
      exact (ha n ⟨t,ht⟩).symm
    change ev z (get e (Jet.entry ((a.terms n).map derivZ))) = deriv (p n) z
    rw [Jet.get_derivZ]
    exact ((D_at (get e (a.atOrder n)) z).congr_of_eventuallyEq hh).deriv.symm
  · change ev z (get e (Jet.entry (Jet.times (some ω) (a.terms n)))) = Complex.I * (m:ℂ) * p n z
    rw [Jet.get_times, map_mul]
    change ev z (ω.val e) * ev z (get e (a.atOrder n)) = _
    rw [ha, hw, ev_C]

end Models

end TruthMines.SubextremalKerrHorizonGluing.Expansion
