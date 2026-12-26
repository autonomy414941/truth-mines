module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A zero-free interval for fourfold products

Theorem 3 of the accompanying paper. Use the local variable
w = 200 (s - 1) after moving the height to the unitary twist. The
functions include the factors w^r that clear poles. The label type is
arbitrary. In the automorphic application it indexes all powers of
unramified prime ideals and the weights are the common positive factors
in their logarithmic derivatives. The four inputs are squared absolute
values of two-dimensional traces, z the real part of the tensor trace.

For comparison see Thorner, arXiv:2608.12257v1, (1.4)–(1.5), and
Thorner–Zhao, arXiv:2601.04189v1, Theorem 1.3.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.Fourfold

open Metric

variable {ι : Type}

/-- A holomorphic function with growth measured relative to its central
value. Nonvanishing is required only in the open Euler half-plane. -/
def Regular (L : ℝ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (closedBall 1 12) ∧
  (∀ w ∈ closedBall (1 : ℂ) 12, 0 < w.re → f w ≠ 0) ∧
  ∀ w ∈ closedBall (1 : ℂ) 12, ‖f w‖ ≤ Real.exp L * ‖f 1‖

/-- An absolutely convergent logarithmic derivative with common
nonnegative weights m and pole allowance r. -/
def Represents (L : ℝ) (m : ℝ → ι → ℝ) (Y : ι → ℝ) (r : ℝ)
    (f : ℂ → ℂ) : Prop :=
  Regular L f ∧ ∀ u : ℝ, 0 < u → u ≤ 1 →
    HasSum (fun j => m u j * Y j) (r / u - (deriv f (u : ℂ) / f u).re)

/-- Existence of a companion function for a specified trace. -/
def Companion (L : ℝ) (m : ℝ → ι → ℝ) (Y : ι → ℝ) (r : ℝ) : Prop :=
  ∃ f, Represents L m Y r f

/-- The normalized second symmetric power. -/
def adj (x : ι → ℝ) (j : ι) : ℝ := x j - 1

/-- The normalized fourth symmetric power. -/
def fourth (x : ι → ℝ) (j : ι) : ℝ := x j ^ 2 - 3 * x j + 1

/-- Replacing a two-dimensional local parameter by its square. -/
def doubled (x : ι → ℝ) (j : ι) : ℝ := (x j - 2) ^ 2

/-- The standard factors and Rankin products for separate fourth powers.
All products of traces are pointwise. -/
def Separate (L : ℝ) (m : ℝ → ι → ℝ) (x : Fin 4 → ι → ℝ) : Prop :=
  (∀ i, Companion L m (fourth (x i)) 0) ∧
  (∀ i k, Companion L m (adj (x i) * fourth (x k)) 0) ∧
  (∀ i k, i < k → Companion L m (fourth (x i) * fourth (x k)) 0) ∧
  ∀ i, Companion L m (fourth (x i) * fourth (x i)) 1

/-- A coincident pair, labeled 0 and 1. The last trace represents the
quotient of the adjoint times the fourth power by the fourth power. -/
def Coincident (L : ℝ) (m : ℝ → ι → ℝ) (x : Fin 4 → ι → ℝ) : Prop :=
  fourth (x 0) = fourth (x 1) ∧
  fourth (doubled (x 0)) = fourth (doubled (x 1)) ∧
  ∀ i : Fin 4, i ≤ 1 →
    Companion L m (fourth (x i) * fourth (x i)) 1 ∧
    Companion L m ((adj (x i) - 1) * fourth (x i)) 0

/-- The tensor trace may be complex before taking its real part.
Only the resulting pointwise inequality is used. -/
def System (L : ℝ) (m : ℝ → ι → ℝ) (x : Fin 4 → ι → ℝ)
    (z : ι → ℝ) (f : ℂ → ℂ) : Prop :=
  (∀ u : ℝ, 0 < u → u ≤ 1 → ∀ j, 0 ≤ m u j) ∧
  (∀ i j, 0 ≤ x i j) ∧
  (∀ j, z j ^ 2 ≤ x 0 j * x 1 j * x 2 j * x 3 j) ∧
  Represents L m z 0 f ∧
  Companion L m 1 1 ∧
  (∀ i, Companion L m (adj (x i)) 0) ∧
  (∀ i k, i < k → Companion L m (adj (x i) * adj (x k)) 0) ∧
  (Separate L m x ∨ Coincident L m x)

/-- An explicit interval without even one exceptional real zero. -/
def Claim.fourfold : Prop :=
  ∀ {ι : Type} {L : ℝ} {m : ℝ → ι → ℝ} {x : Fin 4 → ι → ℝ}
    {z : ι → ℝ} {f : ℂ → ℂ}, 1 ≤ L → System L m x z f →
    ∀ h : ℝ, 0 ≤ h → h ≤ 1 / (10^14 * L) → f (-(h : ℂ)) ≠ 0

end TruthMines.Results.Fourfold
