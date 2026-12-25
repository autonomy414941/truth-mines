module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Statements for Analytic Bounds in Robbins' Expected-Rank Problem

Declares the positive-part comparison inequalities, crossing-interval interpolation bound,
policy-drift comparison, quadrature chord bounds, and tail-estimate bounds used in
Robbins' expected-rank analysis.
-/

@[expose] public section

namespace TruthMines.Results.RobbinsRank

noncomputable section

open Finset MeasureTheory Real

/-- The expected improvement is bounded using positive parts of margins. -/
def hinge (x : ℝ) : ℝ := max x 0

def blend (t x y : ℝ) : ℝ := (1 - t) * x + t * y

def crosses (bit : Bool) : ℝ := if bit then 1 else 0

def sample {ι : Type} [Fintype ι] (q : ι → ℝ) : ℕ → ℝ → ℝ
  | 0, x => hinge x
  | n + 1, x => ∑ i, sample q n (x + q i)

/-- Advantage of the action at scaled score x over accepting below 2,
for continuation margin D and a time-dependent allowance C. -/
def gain (D : ℝ → ℝ) (accept : ℝ → Bool) (C x : ℝ) : ℝ :=
  if x ≤ 2 then (if accept x then 0 else C - D x)
  else (if accept x then D x - C else 0)

def residual (D φ : ℝ → ℝ) (C x : ℝ) : ℝ :=
  hinge ((if x ≤ 2 then C - D x else D x - C) - φ x)

def side (φ : ℝ → ℝ) (left : Bool) (x : ℝ) : ℝ :=
  if decide (x ≤ 2) = left then φ x else 0

/-- At fixed endpoints the deterministic contribution to the hinge is
a quadratic in v. Only C contributes to the chord error. -/
def quadratic (a b c v : ℝ) : ℝ := a * v ^ 2 + b * v + c

def meanJump (x θ : ℝ) : ℝ := 2 - x + θ ^ 2 / 6 - max (θ - x) 0

/-- The loss for any list of nonnegative downward shifts is bounded by the sum of
their separate losses. -/
def Claim.joint_loss : Prop :=
  ∀ (x : ℝ) (ws : List ℝ), (∀ w ∈ ws, 0 ≤ w) →
    hinge x - hinge (x - ws.sum) ≤ (ws.map fun w => hinge x - hinge (x - w)).sum

/-- Upper bound for omitting nonnegative mass from the positive summand. -/
def Claim.omitted : Prop :=
  ∀ {x y z : ℝ}, 0 ≤ x → 0 ≤ y → hinge (z + x - y) ≤ hinge z + x

/-- The expected margin at fraction t is below the chord with an error at most t(1−t)R
if a crossing is possible. -/
def Claim.inside_panel : Prop :=
  ∀ {ι : Type} [Fintype ι] {t x y R : ℝ}
    (q : ι → ℝ) (d : ι → Bool) (r : ℝ),
    0 ≤ t → t ≤ 1 →
    (∀ i, if d i then r ≤ q i else q i ≤ r) →
    (∑ _i : ι, t ≤ ∑ i, crosses (d i)) →
    ∀ (n : ℕ) {z : ℝ}, z ≤ blend t x y → 0 ≤ R → y - x ≤ R →
      sample (fun i => q i - crosses (d i)) n z ≤
        blend t (sample q n x) (sample q n (y - n)) +
          (Fintype.card ι : ℝ) ^ n * (t * (1 - t) * R)

/-- The nonzero gains all lie on the same side of the reference threshold, so either side
can spend the whole allowance. -/
def Claim.policy_comparison : Prop :=
  ∀ (μ : Measure ℝ) (D φ : ℝ → ℝ) (accept : ℝ → Bool) (C U : ℝ),
    Antitone D → (∀ x, 0 ≤ φ x) →
    Integrable (gain D accept C) μ → Integrable (residual D φ C) μ →
    (∀ i, Integrable (side φ i) μ) →
    (∀ i, (∫ x, side φ i x ∂μ) ≤ U) →
    (∫ x, gain D accept C x ∂μ) - U ≤ ∫ x, residual D φ C x ∂μ

/-- Chord error bound for the deterministic quadratic hinge contribution. -/
def Claim.time_chord : Prop :=
  ∀ (a b c l r t : ℝ), 0 ≤ t → t ≤ 1 →
    let f := quadratic a b c
    let error := |a| * (r - l) ^ 2 / 4
    hinge (f (blend t l r)) ≤ blend t (hinge (f l + error)) (hinge (f r + error))

/-- Integral mean of a product of two chords on an interval with decreasing positive weight. -/
def Claim.weighted_chord : Prop :=
  ∀ (w₀ w₁ f₀ f₁ : ℝ), w₁ ≤ w₀ → 0 ≤ f₁ →
    ((2 * w₀ + w₁) * f₀ + (w₀ + 2 * w₁) * f₁) / 6 ≤ ((2 * w₀ + w₁) / 3) * ((f₀ + f₁) / 2)

/-- The two costs used to override a rule at a cheap record or a cheap arrival with one
lower score. -/
def Claim.guard_constants : Prop :=
  max (1 + 3 / 2 - exp (-(3 / 2))) (2 + 1 - 2 * exp (-1)) < 57 / 25

/-- Bound on the log moment generating function on the left of the reference threshold
for v at least 256. -/
def Claim.late_left : Prop :=
  ∀ {ρ θ x : ℝ}, 255 ≤ ρ → θ ≤ 3 / 2 → 0 ≤ x → x ≤ 2 →
    2 / 5 * ((1 + ρ) / 40 + 1 / 3 - ρ * meanJump x θ - (1 + ρ) * max (11 / 50 - (2 - x)) 0) +
      3 / 5 * (2 / 5) ^ 2 * ρ * (28 / 27 - x + x ^ 2 / 3) ≤ -ρ / 25

/-- Bound on the log moment generating function on the right of the reference threshold. -/
def Claim.late_right : Prop :=
  ∀ {ρ θ d : ℝ}, 0 ≤ ρ → 0 ≤ θ → θ ≤ 3 / 2 →
    -ρ * θ + 2 / 5 * (ρ * (-d + θ ^ 2 / 6) - (1 + ρ) * (1 / 40 + max (11 / 50 - d) 0)) +
      3 / 5 * (2 / 5) ^ 2 * ρ * (10 / 27 + d) ≤ -ρ / 25

/-- Combined numerical tail bound outside the integration grid. -/
def Claim.combined_tails : Prop :=
  exp (-(27 / 2)) / 9 + (375 / 256) * exp (-(255 / 25)) < 1 / 10000

end

end TruthMines.Results.RobbinsRank
