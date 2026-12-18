module

public import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Group.Nat.Defs

/-!
# The bipartite hull of the cycle of length 2n

A vertex records its distances to the anchors 0,...,n. Consecutive
entries differ by one and the two end entries add to n. These conditions
leave exactly one bit per step. Bit i (least significant first) is one
if the distance decreases from anchor i to anchor i+1. Two profiles are
adjacent when the entries differ by one at every anchor.

We use the integer encoding to check finite dual certificates. In
particular, the admissibility test includes the extra edges of the hull,
not just the edges of the n-cube.
-/

@[expose] public section

namespace TruthMines.DiscreteCircle

/-- Two consecutive integers, in either order. -/
def UnitStep (a b : ℕ) : Prop := a + 1 = b ∨ b + 1 = a

theorem UnitStep.symm {a b : ℕ} (h : UnitStep a b) : UnitStep b a := Or.symm h

def ones : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => x % 2 + ones n (x / 2)

/-- Distance to anchor i. Each of the first i bits contributes its
complement, and each remaining bit contributes its value. -/
def height : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, x, 0 => ones (n+1) x
  | n+1, x, i+1 => 1 - x % 2 + height n (x / 2) i

def Adj (n x y : ℕ) : Prop :=
  x < 2^n ∧ y < 2^n ∧ ∀ i ≤ n, UnitStep (height n x i) (height n y i)

/-- The first half of the rim turns the bits on in order. -/
def rise (i : ℕ) := 2^i - 1

/-- The second half turns them off in the same order. -/
def fall (n i : ℕ) := 2^n - 2^i

variable {n x y i : ℕ}

theorem Adj.symm (h : Adj n x y) : Adj n y x :=
  ⟨h.2.1, h.1, fun i hi ↦ (h.2.2 i hi).symm⟩

@[simp] theorem height_zero (n x : ℕ) : height n x 0 = ones n x := by
  cases n <;> rfl

theorem ends (n x : ℕ) : height n x 0 + height n x n = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have h := ih (x / 2)
    simp only [height_zero, ones, height] at h ⊢
    omega

theorem consecutive (x : ℕ) (hi : i < n) :
    UnitStep (height n x i) (height n x (i+1)) := by
  induction n generalizing i x with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      simp only [UnitStep, height, ones, height_zero]
      omega
    | succ i =>
      have := ih (x / 2) (show i < n by omega)
      simp only [height, UnitStep] at this ⊢
      omega

@[simp] theorem even_zero (n x : ℕ) : height (n+1) (2*x) 0 = height n x 0 := by
  simp [ones]

@[simp] theorem odd_zero (n x : ℕ) : height (n+1) (2*x+1) 0 = 1 + height n x 0 := by
  simp only [height_zero, ones, show (2*x+1) % 2 = 1 by omega, show (2*x+1)/2 = x by omega]

@[simp] theorem even_succ (n x i : ℕ) : height (n+1) (2*x) (i+1) = 1 + height n x i := by
  simp [height]

@[simp] theorem odd_succ (n x i : ℕ) : height (n+1) (2*x+1) (i+1) = height n x i := by
  simp [height, show (2*x+1) % 2 = 1 by omega, show (2*x+1)/2 = x by omega]

theorem Adj.even (h : Adj n x y) : Adj (n+1) (2*x) (2*y) := by
  obtain ⟨hx, hy, h⟩ := h
  rw [Adj, pow_succ]
  refine ⟨by omega, by omega, ?_⟩
  rintro (_|i) hi
  · rw [even_zero, even_zero]
    exact h 0 (Nat.zero_le _)
  · rw [even_succ, even_succ]
    have := h i (by omega)
    unfold UnitStep at *
    omega

theorem Adj.odd (h : Adj n x y) : Adj (n+1) (2*x+1) (2*y+1) := by
  obtain ⟨hx, hy, h⟩ := h
  rw [Adj, pow_succ]
  refine ⟨by omega, by omega, ?_⟩
  rintro (_|i) hi
  · rw [odd_zero, odd_zero]
    have := h 0 (Nat.zero_le _)
    unfold UnitStep at *
    omega
  · rw [odd_succ, odd_succ]
    exact h i (by omega)

theorem cross (hx : x < 2^n) : Adj (n+1) (2*x) (2*x+1) := by
  rw [Adj, pow_succ]
  refine ⟨by omega, by omega, ?_⟩
  rintro (_|i) _
  · rw [even_zero, odd_zero]
    left
    omega
  · rw [even_succ, odd_succ]
    right
    omega

@[simp] theorem rise_zero : rise 0 = 0 := rfl
@[simp] theorem fall_zero (n : ℕ) : fall n 0 = rise n := rfl
@[simp] theorem fall_last (n : ℕ) : fall n n = 0 := Nat.sub_self _

theorem rise_succ (i : ℕ) : rise (i+1) = 2 * rise i + 1 := by
  have : 0 < 2^i := Nat.two_pow_pos _
  unfold rise
  rw [pow_succ]
  omega

theorem fall_succ (n i : ℕ) : fall (n+1) (i+1) = 2 * fall n i := by
  unfold fall
  rw [pow_succ, pow_succ]
  omega

theorem rise_adj (h : i < n) : Adj n (rise i) (rise (i+1)) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => exact cross (n := n) (x := 0) (Nat.two_pow_pos _)
    | succ i =>
      rw [rise_succ i, rise_succ (i+1)]
      exact (ih (i := i) (by omega)).odd

theorem fall_adj (h : i < n) : Adj n (fall n i) (fall n (i+1)) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [fall_zero, rise_succ, fall_succ, fall_zero]
      apply Adj.symm
      apply cross
      have := Nat.two_pow_pos n
      unfold rise
      omega
    | succ i =>
      rw [fall_succ, fall_succ]
      exact (ih (i := i) (by omega)).even

end TruthMines.DiscreteCircle
