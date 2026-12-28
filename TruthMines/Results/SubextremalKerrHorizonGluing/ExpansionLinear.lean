module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpansionScalar

/-!
# Exact arithmetic for linear differential expressions
-/

@[expose] public section
noncomputable section

namespace TruthMines.SubextremalKerrHorizonGluing.Expansion

open Substitution Latitude

/-! ## Pointwise linear differential forms on three input amplitudes -/

section ExpansionLinearForm

open Finset

abbrev Table := Fin 3 → ℕ → Code

/-- The only appearance of the unknown derivatives is through this pairing.
The truncation is a degree bound on the operator, never on the input functions. -/
def pair (e : Data) (n : ℕ) (p : Fin 3 → ℕ → A) : A :=
  ∑ i, ∑ j ∈ range (n+1), p i j * higher j (e.input i)

def Form (e : Data) (n : ℕ) (x : A) (t : Table) : Prop :=
  ∃ p, (∀ i j, j ≤ n → Code.represents e (p i j) (t i j)) ∧ pair e n p = x

namespace Form
variable {e : Data} {n : ℕ} {x y : A} {t u : Table}

lemma zero (e : Data) (n : ℕ) : Form e n 0 0 :=
  ⟨0, fun _ _ _ => Code.represents.zero e, by simp [pair]⟩

lemma input (e : Data) (i : Fin 3) (k : ℕ) (hk : k ≤ n) :
    Form e n (higher k (e.input i))
      (fun a b => if a = i ∧ b = k then 1 else 0) := by
  refine ⟨fun a b => if a = i ∧ b = k then 1 else 0, ?_, ?_⟩
  · intro a b _
    dsimp only
    split
    · exact Code.represents.one e
    · exact Code.represents.zero e
  · unfold pair
    rw [sum_eq_single i]
    · simp [mem_range.mpr (Nat.lt_succ_iff.mpr hk)]
    · intro a _ h
      simp [h]
    · simp

lemma add (hx : Form e n x t) (hy : Form e n y u) : Form e n (x+y) (t+u) := by
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨q,hq,rfl⟩ := hy
  refine ⟨p+q, fun i j h => (hp i j h).add (hq i j h), ?_⟩
  simp [pair, add_mul, sum_add_distrib]

lemma neg (hx : Form e n x t) : Form e n (-x) (-t) := by
  obtain ⟨p,hp,rfl⟩ := hx
  refine ⟨-p, fun i j h => (hp i j h).neg, ?_⟩
  simp [pair, ← sum_neg_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma scale {a : Code} (hx : Code.represents e x a) (hy : Form e n y t) :
    Form e n (x*y) (fun i j => a*t i j) := by
  obtain ⟨p,hp,rfl⟩ := hy
  refine ⟨fun i j => x*p i j, fun i j h => hx.mul (hp i j h), ?_⟩
  simp [pair, mul_sum, mul_assoc]

lemma sum (k : ℕ) {f : ℕ → A} {c : ℕ → Table}
    (hf : ∀ i < k, Form e n (f i) (c i)) :
    Form e n (∑ i ∈ range k, f i) (fun a b => total (fun i => c i a b) k) := by
  induction k with
  | zero => rw [sum_range_zero]; exact zero e n
  | succ k ih =>
    rw [sum_range_succ]
    exact (ih (fun i hi => hf i (by omega))).add (hf k (by omega))

lemma sound (hx : Form e n x t) (h : ∀ i j, j ≤ n → (t i j).check = true) :
    x = 0 := by
  obtain ⟨p,hp,rfl⟩ := hx
  exact sum_eq_zero fun i _ => sum_eq_zero fun j hj => by
    have hle : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [(hp i j hle).sound (h i j hle), zero_mul]

end Form

end ExpansionLinearForm

/-! ## An exact arithmetic interface for linear differential expressions -/

structure Linear where
  val : Data → A
  order : ℕ
  code : ℕ → Table
  valid : ∀ e n k, order + n ≤ k → Form e k (higher n (val e)) (code n)

namespace Linear

def input (i : Fin 3) : Linear where
  val e := e.input i
  order := 0
  code n a b := if a = i ∧ b = n then 1 else 0
  valid e n _ hk := Form.input e i n (by omega)

instance : Zero Linear := ⟨{
  val := fun _ => 0
  order := 0
  code := fun _ => 0
  valid := fun e n k _ => by simp only [higher_vanish]; exact Form.zero e k }⟩

instance : Add Linear := ⟨fun f g => {
  val := fun e => f.val e + g.val e
  order := max f.order g.order
  code := fun n => f.code n + g.code n
  valid := fun e n k h => by
    rw [higher_add]
    exact (f.valid e n k (by omega)).add (g.valid e n k (by omega)) }⟩

instance : Neg Linear := ⟨fun f => {
  val := fun e => -f.val e
  order := f.order
  code := fun n => -f.code n
  valid := fun e n k h => by rw [higher_neg]; exact (f.valid e n k h).neg }⟩

instance : Sub Linear := ⟨fun f g => f + -g⟩

instance : HMul Scalar Linear Linear := ⟨fun f g => {
  val := fun e => f.val e * g.val e
  order := g.order
  code := fun n a b => product f.code (fun j => g.code j a b) n
  valid := fun e n k h => by
    simp only [leibniz, product_eq]
    exact Form.sum (c := fun i a b => chooseScale n i (f.code i) * g.code (n-i) a b)
      _ (fun i _ => Form.scale (match_choose (f.valid e i) n i)
        (g.valid e (n-i) k (by omega))) }⟩

instance : HMul Linear Scalar Linear := ⟨fun f g => g*f⟩

def D₁ (f : Linear) : Linear where
  val e := D (f.val e)
  order := f.order + 1
  code n := f.code (n+1)
  valid e n k h := by rw [← higher_shift]; exact f.valid e (n+1) k (by omega)

@[simp] lemma val_zero (e : Data) : (0:Linear).val e = 0 := rfl
@[simp] lemma val_input (e : Data) (i : Fin 3) : (input i).val e = e.input i := rfl
@[simp] lemma val_left (e : Data) (f : Scalar) (g : Linear) :
    (f*g).val e = f.val e * g.val e := rfl
@[simp] lemma val_right (e : Data) (f : Linear) (g : Scalar) :
    (f*g).val e = f.val e * g.val e := mul_comm _ _
@[simp] lemma val_add (e : Data) (f g : Linear) : (f+g).val e = f.val e + g.val e := rfl
@[simp] lemma val_neg (e : Data) (f : Linear) : (-f).val e = -f.val e := rfl
@[simp] lemma val_sub (e : Data) (f g : Linear) : (f-g).val e = f.val e - g.val e :=
  (sub_eq_add_neg _ _).symm
@[simp] lemma val_D (e : Data) (f : Linear) : f.D₁.val e = D (f.val e) := rfl

def check (f : Linear) (i : Fin 3) (j : ℕ) : Bool := (f.code 0 i j).check

def checkUpTo (f : Linear) (i : Fin 3) : ℕ → Bool
  | 0 => f.check i 0
  | j+1 => f.checkUpTo i j && f.check i (j+1)

lemma check_of_checkUpTo {f : Linear} {i : Fin 3} {n : ℕ} (h : f.checkUpTo i n = true) :
    ∀ j ≤ n, f.check i j = true := by
  induction n with
  | zero => intro j hj; obtain rfl := Nat.eq_zero_of_le_zero hj; exact h
  | succ n ih =>
    rw [checkUpTo, Bool.and_eq_true] at h
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · exact h.2
    · exact ih h.1 _ (by omega)

theorem test (f : Linear) {n : ℕ} (h₀ : f.order ≤ n)
    (h : ∀ i, f.checkUpTo i n = true) (e : Data) : f.val e = 0 :=
  (f.valid e 0 n h₀).sound fun i => check_of_checkUpTo (h i)

end Linear

end TruthMines.SubextremalKerrHorizonGluing.Expansion
