module

public import TruthMines.Results.SquarefreeBoxes.Global
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Sampling several values of one fibre

At a prime dividing the common modulus we will measure differences
from a centre. Elsewhere we can test the polynomial independently
at any subset of the samples.
-/

@[expose] public section

open Polynomial TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.AdelicPlaceCharges
  TruthMines.Core.NumberTheory.Vojta.Geometry.ArithmeticJacobian
noncomputable section
namespace SquarefreeBoxes

variable {σ ι : Type}

def fibre (p : Poly σ) (t : σ → ℕ) : Polynomial ℤ := atBase p (fun i => (t i : ℤ))

def gap (x : σ ⊕ ι → ℕ) (c : σ) (j : ι) : ℤ := (x (.inr j) : ℤ) - x (.inl c)

def delta (c : σ) : Poly σ := X - C (MvPolynomial.X c)

def family (p : Poly σ) (c : σ) : Option (ι → Bool) → ι → Poly σ
  | none => fun _ => delta c
  | some s => fun j => if s j then p else X

lemma point_value (p : Poly σ) (x : σ ⊕ ι → ℕ) (j : ι) :
    value p (point x) j = ((fibre p (x ∘ Sum.inl)).eval (x (.inr j)) : ℤ) := by
  let z : σ ⊕ ι → ℤ := fun i => x i
  have he : point x = (Int.castRingHom ℚ) ∘ z := by ext; simp [point, z]
  rw [he, ← map_value]
  rfl

lemma point_deriv (p : Poly σ) (x : σ ⊕ ι → ℕ) (j : ι) :
    value (derivative p) (point x) j =
      ((derivative (fibre p (x ∘ Sum.inl))).eval (x (.inr j)) : ℤ) := by
  rw [point_value, fibre, atBase_derivative]
  rfl

lemma point_delta (c : σ) (x : σ ⊕ ι → ℕ) (j : ι) :
    value (delta c) (point x) j = (gap x c j : ℚ) := by
  simp [value, atBase, delta, gap, point]

lemma point_X (x : σ ⊕ ι → ℕ) (j : ι) :
    value X (point x) j = x (.inr j) := by
  simp [value, atBase, point]

lemma value_one (z : σ ⊕ ι → ℚ) (j : ι) : value 1 z j = 1 := by
  simp [value, atBase]

lemma derivative_delta (c : σ) : derivative (delta c) = 1 := by simp [delta]

/-- At the private divisor the value vanishes twice and the slope is a unit. -/
structure Hit (f : Polynomial ℤ) (b g n : ℕ) : Prop where
  large : 1 < g
  coprime : b.Coprime g
  ne : f.eval (n : ℤ) ≠ 0
  dvd : (g : ℤ) ^ 2 ∣ f.eval (n : ℤ)
  slope : IsCoprime (g : ℤ) ((derivative f).eval (n : ℤ))

lemma Hit.slope_ne {f : Polynomial ℤ} {b g n : ℕ} (h : Hit f b g n) :
    (derivative f).eval (n : ℤ) ≠ 0 := by
  intro he
  have hc := h.slope
  rw [he, Int.isCoprime_iff_gcd_eq_one, Int.gcd_zero_right, Int.natAbs_natCast] at hc
  exact h.large.ne hc.symm

/-- The value divided by the derivative supplies the requested valuation
and one additional step to cover truncation. The slope can be a nonunit. -/
structure Detection (f : Polynomial ℤ) (b g n : ℕ) : Prop where
  large : 1 < g
  coprime : b.Coprime g
  ne : f.eval (n : ℤ) ≠ 0
  slope_ne : (derivative f).eval (n : ℤ) ≠ 0
  excess : ∀ v : FinPlace ℚ, v.abv g ≠ 1 → ord v.place g + step v.place ≤
    ord v.place (f.eval (n : ℤ) : ℤ) - ord v.place ((derivative f).eval (n : ℤ) : ℤ)

lemma Hit.detect {f : Polynomial ℤ} {b g n : ℕ} (h : Hit f b g n) :
    Detection f b g n := by
  refine ⟨h.large,h.coprime,h.ne,h.slope_ne,fun v hv => ?_⟩
  have he : ord v.place ((derivative f).eval (n : ℤ) : ℤ) = 0 := by
    unfold ord
    rw [show v.place.abv = v.abv from rfl, unit_coprime v h.slope hv, Real.log_one, neg_zero]
  rw [he, sub_zero]
  exact (add_le_add le_rfl (step_le_ord v (Nat.zero_lt_of_lt h.large) hv)).trans
    (by rw [← two_mul]; exact ord_square v h.ne h.dvd)

structure Sample (p : Poly σ) (c : σ) (x : σ ⊕ ι → ℕ) (b : ℕ) (g : ι → ℕ) : Prop where
  pos : ∀ i, 0 < x i
  mod_pos : 0 < b
  distinct : ∀ j, gap x c j ≠ 0
  shared : ∀ j, (b : ℤ) ∣ gap x c j
  hit : ∀ j, Detection (fibre p (x ∘ Sum.inl)) b (g j) (x (.inr j))

variable {p : Poly σ} {c : σ} {x : σ ⊕ ι → ℕ} {b : ℕ} {g : ι → ℕ}

lemma Sample.smooth (h : Sample p c x b g) (a : Option (ι → Bool)) :
    Smooth (family p c a) (point x) := by
  refine ⟨fun i => Nat.cast_ne_zero.mpr (h.pos _).ne', ?_, ?_⟩
  · intro j
    cases a with
    | none =>
      rw [family, point_delta]
      exact Int.cast_ne_zero.mpr (h.distinct j)
    | some s =>
      simp only [family]
      split
      · rw [point_value]
        exact Int.cast_ne_zero.mpr (h.hit j).ne
      · rw [point_X]
        exact Nat.cast_ne_zero.mpr (h.pos _).ne'
  · intro j
    cases a with
    | none => rw [family, derivative_delta, value_one]; exact one_ne_zero
    | some s =>
      simp only [family]
      split
      · rw [point_deriv]
        exact Int.cast_ne_zero.mpr (h.hit j).slope_ne
      · rw [derivative_X, value_one]
        exact one_ne_zero

end SquarefreeBoxes
