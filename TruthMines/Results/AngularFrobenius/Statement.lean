module

public import TruthMines.Core.NumberTheory.Arith.Place.Padic
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Finite-precision interpolation for real quadratic Hecke angles

A positive generator with embeddings x and y has norm xy. Its logarithmic
phase at frequency τ is τ(log x - log y). In particular, taking D = 2 and
τ = jπ / log(1 + √2) gives the discriminant-eight family. The value tested
is the cosine of the phase, allowing a prescribed angular error.

Arbitrary-degree integral local polynomials interpolate the norm and a
list of algebraic integers simultaneously at one finite place. Each input
can use its own integer parameter. The archimedean test can be any moving
algebraic equation with fixed exponent lists. The equation must remain
nonzero as a polynomial in the tested value at the input in question.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AngularFrobenius

open NumberField Real
open scoped ComplexConjugate

def left (D : ℕ) (z : ℤ × ℤ) : ℝ := z.1 + √(D : ℝ) * z.2

def right (D : ℕ) (z : ℤ × ℤ) : ℝ := z.1 - √(D : ℝ) * z.2

def qnorm (D : ℕ) (z : ℤ × ℤ) : ℤ := z.1 ^ 2 - D * z.2 ^ 2

def phase (D : ℕ) (τ : ℝ) (z : ℤ × ℤ) : ℝ :=
  τ * (log (left D z) - log (right D z))

/-- Resolution R, in a square at scale R T. -/
def InBox (D : ℕ) (c : ℝ) (R T : ℕ) (z : ℤ × ℤ) : Prop :=
  left D z ∈ Set.Icc ((R : ℝ) * T) (c * (R * (T : ℝ))) ∧
  right D z ∈ Set.Icc ((R : ℝ) * T) (c * (R * (T : ℝ)))

/-- Exponents of one term in the archimedean equation. -/
structure Exponents (b : ℕ) where
  base : ℕ
  inputs : Fin b → ℕ
  target : ℕ

/-- The last variable is the recovered cosine. -/
def equation {b a : ℕ} (m : Fin a → Exponents b) (l : Fin a → ℂ)
    (n : ℂ) (y : Fin b → ℂ) : Polynomial ℂ :=
  ∑ j, Polynomial.C (l j * n ^ (m j).base *
    ∏ i, y i ^ (m j).inputs i) * Polynomial.X ^ (m j).target

def MeetsAngle (θ : ℝ) (R : ℕ) (Q : Polynomial ℂ) : Prop :=
  Q ≠ 0 ∧ ∃ t : ℝ, |t - θ| ≤ 1 / R ∧ Q.eval (Real.cos t : ℂ) = 0

def IntegralCoeffs {F : Type} [NormedField F] (f : Polynomial F) : Prop :=
  ∀ i, ‖f.coeff i‖ ≤ 1

def Fits {F : Type} [NormedField F] {b : ℕ}
    (f : Polynomial F) (g : Fin b → Polynomial F) (M s : ℕ) (x : F) (y : Fin b → F) : Prop :=
  ∃ n : ℤ, ‖x - f.eval (n : F)‖ ≤ (1 / (M : ℝ)) ^ s ∧
    ∀ i, ‖y i - (g i).eval (n : F)‖ ≤ (1 / (M : ℝ)) ^ s

/-- Column exponents of an interpolation determinant. -/
def Budget {d : ℕ} (w : Fin d → ℕ × ℕ) (e : ℕ) (X Y : ℝ) (M s : ℕ) : Prop :=
  ((d.factorial : ℝ) * ∏ i, (X ^ (w i).1 * Y ^ (w i).2)) ^ e <
    (M : ℝ) ^ (∑ i : Fin d, min i.val s)

/-- Uniform count, including all integral elements in the box, without
primality or any distribution assumption. The bound is independent of
the finite place, coefficient field, local polynomials and parameters. -/
def Claim.angular : Prop :=
  ∀ (D : ℕ), 0 < D → ∀ (c τ : ℝ), 1 ≤ c → τ ≠ 0 →
  ∀ (d : ℕ), 0 < d → ∀ (w : Fin d → ℕ × ℕ), Function.Injective w →
  ∀ (b a : ℕ) (m : Fin a → Exponents b),
  ∃ C : ℕ, ∀ (l : Fin a → ℂ), ∀ (R T : ℕ), 0 < R → 0 < T →
  ∀ (E : Type) [Field E] [NumberField E] (σ : Fin b → E →+* ℂ)
    (p : ℕ) [Fact p.Prime] (ι : E →+* PadicAlgCl p)
    (k s : ℕ) (Y : ℝ), 1 ≤ Y →
  Budget w (Module.finrank ℚ E) ((c * (R * (T : ℝ))) ^ 2) Y (p ^ k) s →
  ∀ (f : Polynomial (PadicAlgCl p)) (g : Fin b → Polynomial (PadicAlgCl p)),
  IntegralCoeffs f → (∀ i, IntegralCoeffs (g i)) →
  ∀ S : Finset (ℤ × ℤ), (∀ z ∈ S, InBox D c R T z ∧
    ∃ y : Fin b → 𝓞 E, (∀ i, house (y i : E) ≤ Y) ∧
      MeetsAngle (phase D τ z) R (equation m l (qnorm D z : ℂ) (fun i => σ i (y i))) ∧
      Fits f g (p ^ k) s (qnorm D z : PadicAlgCl p) (fun i => ι (y i))) →
    S.card ≤ C * p ^ k * R * T ^ 2

end TruthMines.Results.AngularFrobenius
