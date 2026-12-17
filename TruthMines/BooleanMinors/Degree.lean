module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Abel

@[expose] public noncomputable section

namespace TruthMines.BooleanMinors

abbrev Bit := ZMod 2
abbrev Op (I : Type) := (I → Bit) → Bit

@[simp] theorem cancelBit (x : Bit) : x + x = 0 := by revert x; decide
theorem bits (x : Bit) : x = 0 ∨ x = 1 := by revert x; decide
@[simp] theorem sameBit (x : Bit) : x * x = x := by revert x; decide
theorem xorFlip (a b : Bit) : a + (a + b) = b := by rw [← add_assoc, cancelBit, zero_add]
theorem xorSwitch (a b : Bit) : a + b + b = a := by rw [add_assoc, cancelBit, add_zero]

variable {V W : Type} [AddCommGroup V] [AddCommGroup W]

def diff (u : V) (f : V → Bit) : V → Bit := fun x => f (x + u) + f x

/-- Boolean algebraic degree strictly less than the index, by iterated differences. -/
def Low : ℕ → (V → Bit) → Prop
  | 0, f => ∀ x, f x = 0
  | n+1, f => ∀ u, Low n (diff u f)

variable {n m : ℕ} {f g : V → Bit}

theorem low_zero (n : ℕ) : Low n (fun _ : V => 0) := by
  induction n with
  | zero => intro x; rfl
  | succ n ih => intro u; unfold diff; simpa using ih

theorem Low.add (hf : Low n f) (hg : Low n g) : Low n fun x => f x + g x := by
  induction n generalizing f g with
  | zero => intro x; simp [hf x, hg x]
  | succ n ih =>
    intro u
    convert ih (hf u) (hg u) using 1
    ext x; simp only [diff]; abel

theorem Low.map (hf : Low n f) (p : W → V) (hp : ∀ x y, p (x+y) = p x + p y) :
    Low n (fun x => f (p x)) := by
  induction n generalizing f with
  | zero => exact fun x => hf (p x)
  | succ n ih =>
    intro u
    unfold diff
    simpa [diff, hp] using ih (hf (p u))

theorem Low.shift (hf : Low n f) (u : V) : Low n (fun x => f (x+u)) := by
  induction n generalizing f with
  | zero => exact fun x => hf _
  | succ n ih =>
    intro v
    unfold diff
    simpa [diff, add_right_comm _ v u] using ih (hf v)

theorem Low.weaken (hf : Low n f) : Low (n+1) f :=
  fun u => (hf.shift u).add hf

theorem Low.le (hf : Low n f) (h : n ≤ m) : Low m f := by
  induction h with
  | refl => exact hf
  | step _ ih => exact ih.weaken

theorem low_const (a : Bit) : Low 1 (fun _ : V => a) := fun _ _ => cancelBit _

theorem Low.mul (hf : Low n f) (hg : Low m g) : Low (n+m) fun x => f x * g x := by
  induction n generalizing f m g with
  | zero =>
    have : f = fun _ => 0 := funext hf
    simp [this, low_zero]
  | succ n ih =>
    induction m generalizing g with
    | zero =>
      have : g = fun _ => 0 := funext hg
      simp [this, low_zero]
    | succ m jh =>
      intro u
      have h := ih (hf u) (hg.shift u)
      rw [show n+(m+1) = n+1+m by omega] at h
      convert h.add (jh (hg u)) using 1
      ext x
      simp only [diff, add_mul, mul_add]
      rw [add_assoc, ← add_assoc (f x * _), cancelBit, zero_add]

end TruthMines.BooleanMinors
