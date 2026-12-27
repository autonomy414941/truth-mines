module

public import TruthMines.Core.NumberTheory.Arith.Place.Padic
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Finite-precision interpolation for real quadratic Hecke angles

A positive generator with embeddings x and y has norm xy. Its logarithmic
phase at frequency τ is τ(log x - log y). In particular, taking D = 2 and
τ = jπ / log(1 + √2) gives the discriminant-eight family. We test even
phases modulo π, ignoring both the sign and size at the testing place.

The two local polynomials may have arbitrary degrees and the parameter
may be chosen separately at every input. They interpolate the norm and
the proposed algebraic lift simultaneously at a single finite place.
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

/-- The proposed value has argument within 1/R radians of the target modulo π. -/
def MeetsAngle (θ : ℝ) (R : ℕ) (y : ℂ) : Prop :=
  ∃ t : ℝ, |t - θ| ≤ 1 / R ∧ ∃ r : ℝ, r ≠ 0 ∧
    y = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)

def IntegralCoeffs {F : Type} [NormedField F] (f : Polynomial F) : Prop :=
  ∀ i, ‖f.coeff i‖ ≤ 1

def Fits {F : Type} [NormedField F] (f g : Polynomial F) (M s : ℕ)
    (x y : F) : Prop :=
  ∃ n : ℤ, ‖x - f.eval (n : F)‖ ≤ (1 / (M : ℝ)) ^ s ∧
    ‖y - g.eval (n : F)‖ ≤ (1 / (M : ℝ)) ^ s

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
  ∃ C : ℕ, ∀ (R T : ℕ), 0 < R → 0 < T →
  ∀ (E : Type) [Field E] [NumberField E] (σ : E →+* ℂ)
    (p : ℕ) [Fact p.Prime] (ι : E →+* PadicAlgCl p)
    (k s : ℕ) (Y : ℝ), 1 ≤ Y →
  Budget w (Module.finrank ℚ E) ((c * (R * (T : ℝ))) ^ 2) Y (p ^ k) s →
  ∀ (f g : Polynomial (PadicAlgCl p)), IntegralCoeffs f → IntegralCoeffs g →
  ∀ S : Finset (ℤ × ℤ), (∀ z ∈ S, InBox D c R T z ∧
    ∃ a : 𝓞 E, house (a : E) ≤ Y ∧ MeetsAngle (phase D τ z) R (σ a) ∧
      Fits f g (p ^ k) s (qnorm D z : PadicAlgCl p) (ι a)) →
    S.card ≤ C * p ^ k * R * T ^ 2

end TruthMines.Results.AngularFrobenius
