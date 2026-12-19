module

public import TruthMines.CycleColoring.Statement
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.List.Rotate
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Module

/-!
# Real noncommutative series indexed by words

Multiplication sums over cuts in a word. We use only finite coefficient
calculations, with no bound on the number of letters in an input.
-/

@[expose] public noncomputable section

namespace TruthMines.CycleColoring

def Series (α : Type) := List α → ℝ

namespace Series

variable {α : Type}

instance : AddCommGroup (Series α) := inferInstanceAs (AddCommGroup (List α → ℝ))
instance : SMul ℝ (Series α) := inferInstanceAs (SMul ℝ (List α → ℝ))
instance : Module ℝ (Series α) := inferInstanceAs (Module ℝ (List α → ℝ))

def make (f : List α → ℝ) : Series α := f

def cf (f : Series α) : List α → ℝ := f

@[ext] theorem ext {f g : Series α} (h : ∀ w, cf f w = cf g w) : f = g := funext h

@[simp] theorem cf_make (f : List α → ℝ) (w) : cf (make f) w = f w := rfl
@[simp] theorem cf_zero (w : List α) : cf 0 w = 0 := rfl
@[simp] theorem cf_add (f g : Series α) (w) : cf (f + g) w = cf f w + cf g w := rfl
@[simp] theorem cf_sub (f g : Series α) (w) : cf (f - g) w = cf f w - cf g w := rfl
@[simp] theorem cf_neg (f : Series α) (w) : cf (-f) w = - cf f w := rfl
@[simp] theorem cf_smul (x : ℝ) (f : Series α) (w) : cf (x • f) w = x * cf f w := rfl

def coeff (w : List α) : Series α →ₗ[ℝ] ℝ where
  toFun f := cf f w
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem cf_sum {ι : Type} (s : Finset ι) (f : ι → Series α) (w) :
    cf (∑ i ∈ s, f i) w = ∑ i ∈ s, cf (f i) w := map_sum (coeff w) f s

instance : One (Series α) := ⟨make fun w => if w = [] then 1 else 0⟩

@[simp] theorem cf_one (w : List α) : cf 1 w = if w = [] then 1 else 0 := rfl

instance : Mul (Series α) := ⟨fun f g => make fun w =>
  ∑ i ∈ Finset.range (w.length + 1), cf f (w.take i) * cf g (w.drop i)⟩

theorem cf_mul (f g : Series α) (w) : cf (f * g) w =
    ∑ i ∈ Finset.range (w.length + 1), cf f (w.take i) * cf g (w.drop i) := rfl

@[simp] theorem cf_mul_nil (f g : Series α) : cf (f * g) [] = cf f [] * cf g [] := by
  simp [cf_mul]

def tail (i : α) (f : Series α) : Series α := make fun w => cf f (i :: w)

@[simp] theorem cf_tail (i : α) (f : Series α) (w) : cf (tail i f) w = cf f (i :: w) := rfl

theorem cf_mul_cons (f g : Series α) (i : α) (w) :
    cf (f * g) (i :: w) = cf f [] * cf g (i :: w) + cf (tail i f * g) w := by
  rw [cf_mul, Finset.sum_range_succ']
  simp [cf_mul, add_comm]

theorem tail_mul (i : α) (f g : Series α) :
    tail i (f * g) = cf f [] • tail i g + tail i f * g := by
  ext w
  exact cf_mul_cons f g i w

theorem left_scale (x : ℝ) (f g : Series α) :
    (x • f) * g = x • (f * g) := by
  ext w
  simp only [cf_mul, cf_smul, Finset.mul_sum, mul_assoc]

theorem left_dist (f g h : Series α) : (f + g) * h = f * h + g * h := by
  ext w
  simp only [cf_mul, cf_add, add_mul, Finset.sum_add_distrib]

theorem assoc (f g h : Series α) : (f * g) * h = f * (g * h) := by
  ext w
  induction w generalizing f g with
  | nil => simp only [cf_mul_nil, mul_assoc]
  | cons i w ih =>
    rw [cf_mul_cons, tail_mul, left_dist, left_scale, cf_mul_nil, cf_add, cf_smul,
      ih, cf_mul_cons f, cf_mul_cons g]
    ring

theorem z_mul (f : Series α) : (0 : Series α) * f = 0 := by
  ext w
  simp [cf_mul]

instance : Ring (Series α) where
  mul_assoc := assoc
  left_distrib f g h := by
    ext w
    simp only [cf_mul, cf_add, mul_add, Finset.sum_add_distrib]
  right_distrib := left_dist
  zero_mul := z_mul
  mul_zero f := by ext w; simp [cf_mul]
  one_mul f := by
    ext w
    cases w with
    | nil => simp
    | cons i w =>
      have h : tail i (1 : Series α) = 0 := by ext; simp
      simp [cf_mul_cons, h, z_mul]
  mul_one f := by
    ext w
    induction w generalizing f with
    | nil => simp
    | cons i w ih => simp only [cf_mul_cons, cf_one, List.cons_ne_nil, ↓reduceIte,
        mul_zero, zero_add, ih, cf_tail]
  npow := npowRec

instance : Algebra ℝ (Series α) := Algebra.ofModule left_scale (by
  intro x f g
  ext w
  simp only [cf_mul, cf_smul, Finset.mul_sum, mul_left_comm x])

end Series
end TruthMines.CycleColoring
