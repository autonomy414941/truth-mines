module

public import TruthMines.Results.DiscreteCircle.Hull
import Mathlib.Algebra.Group.Nat.Defs

/-! # The finite encoding of profiles in the bipartite hull -/

@[expose] public section

namespace TruthMines.Results.DiscreteCircle

variable {n x i : ℕ}

/-- Read just the signs of successive differences. -/
def encode : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => 2 * encode n (fun i ↦ f (i+1)) + if f 1 < f 0 then 1 else 0

theorem encode_lt (n : ℕ) (f : ℕ → ℕ) : encode n f < 2^n := by
  induction n generalizing f with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have := ih (fun i ↦ f (i+1))
    rw [encode, pow_succ]
    split <;> omega

theorem encode_congr {f g : ℕ → ℕ} (h : ∀ i ≤ n, f i = g i) :
    encode n f = encode n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [encode, encode, h 0 (by omega), h 1 (by omega),
      ih (f := fun i ↦ f (i+1)) (g := fun i ↦ g (i+1)) (fun i hi ↦ h _ (by omega))]

theorem encode_height (hx : x < 2^n) : encode n (height n x) = x := by
  induction n generalizing x with
  | zero =>
    simp only [encode, pow_zero] at *
    omega
  | succ n ih =>
    rw [pow_succ] at hx
    rw [encode]
    have hc : ∀ f : ℕ → ℕ, encode n (fun i ↦ 1 + f i) = encode n f := by
      clear ih hx
      induction n with
      | zero => exact fun _ ↦ rfl
      | succ n ih =>
        intro f
        rw [encode, encode, ih (fun i ↦ f (i+1))]
        simp
    have := ih (x := x/2) (by omega)
    rcases show x = 2*(x/2) ∨ x = 2*(x/2)+1 by omega with he | he
    · generalize x/2 = y at he this
      rw [he, even_succ, even_zero]
      simp only [show ∀ i, height (n+1) (2*y) (i+1) = 1 + height n y i from
        fun i ↦ even_succ _ _ _, hc, this]
      split <;> omega
    · generalize x/2 = y at he this
      rw [he, odd_succ, odd_zero]
      simp only [odd_succ, this]
      split <;> omega

private theorem encode_diff (f : ℕ → ℕ) (hi : i < n) :
    (height n (encode n f) (i+1) < height n (encode n f) i ↔ f (i+1) < f i) := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    rw [encode]
    cases i with
    | zero =>
      split
      · simp only [odd_succ, odd_zero, Nat.zero_add]
        omega
      · simp only [Nat.add_zero, even_succ, even_zero, Nat.zero_add]
        omega
    | succ i =>
      specialize ih (fun i ↦ f (i+1)) (i := i) (by omega)
      split
      · rw [odd_succ, odd_succ]
        exact ih
      · simp only [Nat.add_zero, even_succ]
        omega

theorem recover {f : ℕ → ℕ} (hf : ∀ i, i < n → UnitStep (f i) (f (i+1)))
    (he : f 0 + f n = n) (hi : i ≤ n) : height n (encode n f) i = f i := by
  have hoff (j : ℕ) (hj : j ≤ n) :
      height n (encode n f) j + f 0 = height n (encode n f) 0 + f j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have h := encode_diff f hj
      have h₁ := hf j hj
      have h₂ := consecutive (encode n f) hj
      specialize ih (by omega)
      unfold UnitStep at *
      omega
  have := ends n (encode n f)
  have := hoff n le_rfl
  have := hoff i hi
  omega

end TruthMines.Results.DiscreteCircle
