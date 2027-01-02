module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # The area, angular momentum and charges of a stable axisymmetric sphere

Area coordinate s ∈ [-1,1] and azimuth φ of period 2π give the metric
a² ds²/X + X dφ², of area 4πa. The normal connection is P ds + X H dφ.
The electromagnetic potentials E, B have opposite endpoint values, with
normal field squares (E'² + B'²)/a². The convention for angular momentum
is that of Gabach Clément, Jaramillo and Reiris, arXiv:1207.6761 (15)–(20)
with s = -cos θ. All differential conditions below are in area coordinates.

The formal implication starts with a positive supersolution of the
axisymmetric marginally outer trapped surface (MOTS) stability operator
in this area gauge. It proves the bound for every real Λ. The passage
from spacetime geometry to these coefficients and the supersolution
is described in the README and is outside the formal statement.

Gabach Clément–Jaramillo–Reiris, arXiv:1207.6761, Theorem 1.1, prove the
Λ-independent bound for Λ ≥ 0. Bryden–Khuri, arXiv:1611.10287, Theorem 1.1,
retain the Λ terms for Λ > 0. For Λ < 0, Hennig, arXiv:1402.5198, proves
(24) for Kerr–Newman–AdS and the equality (29) for stationary axisymmetric
degenerate horizons with an electrovacuum neighborhood. He conjectures
a general inequality. Here the same bound follows for Λ < 0 directly
from MOTS stability in area coordinates, without stationarity or degeneracy.
The formal conclusion is the inequality alone.
-/

@[expose] public section
noncomputable section
open Set

namespace TruthMines.Geometry.AxisymmetricHorizonBound

/-- Regular area coordinates, including both smooth-axis conditions. -/
def Sphere (a : ℝ) (X : ℝ → ℝ) : Prop :=
  0 < a ∧ (∀ s ∈ Icc (-1 : ℝ) 1, ContDiffAt ℝ 2 X s) ∧
  (∀ s ∈ Ioo (-1 : ℝ) 1, 0 < X s) ∧
  X (-1) = 0 ∧ X 1 = 0 ∧ deriv X (-1) = 2 * a ∧ deriv X 1 = -2 * a

/-- The invariant MOTS stability operator times a². In this gauge the
Gauss curvature is -X''/(2a²). The remaining nonnegative focusing
terms may be discarded before taking a positive supersolution. -/
def jacobi (a Λ : ℝ) (X P H E B u : ℝ → ℝ) (s : ℝ) : ℝ :=
  -deriv (fun v => X v * deriv u v) s + 2 * X s * P s * deriv u s +
    (deriv (fun v => X v * P v) s - X s * P s ^ 2 - a ^ 2 * X s * H s ^ 2 -
     deriv (deriv X) s / 2 - Λ * a ^ 2 - deriv E s ^ 2 - deriv B s ^ 2) * u s

/-- Stability on the full meridian. The normal connection is not assumed
to be in a divergence-free gauge. -/
def Stable (a Λ : ℝ) (X P H E B : ℝ → ℝ) : Prop :=
  ∃ u : ℝ → ℝ, ∀ s ∈ Icc (-1 : ℝ) 1, ContDiffAt ℝ 2 u s ∧ 0 < u s ∧
    0 ≤ jacobi a Λ X P H E B u s

/-- Angular momentum including the electromagnetic contribution. -/
def momentum (a : ℝ) (X H E B : ℝ → ℝ) : ℝ :=
  (∫ s in (-1 : ℝ)..1,
    -a * X s * H s + E s * deriv B s - B s * deriv E s) / 4

/-- Hennig's area-angular momentum-charge inequality for stable
axisymmetric sphere data, allowing either sign of the cosmological constant.
Here a = A/(4π) and q is the sum of squares of the two charges. -/
def Claim.area_angular_momentum_charge : Prop :=
  ∀ (a Λ : ℝ) (X P H E B : ℝ → ℝ),
    Sphere a X →
    (∀ s ∈ Icc (-1 : ℝ) 1, ContDiffAt ℝ 1 P s ∧ ContDiffAt ℝ 1 H s ∧
      ContDiffAt ℝ 1 E s ∧ ContDiffAt ℝ 1 B s) →
    E (-1) = -E 1 → B (-1) = -B 1 →
    Stable a Λ X P H E B →
    let q := E 1 ^ 2 + B 1 ^ 2
    4 * momentum a X H E B ^ 2 + q ^ 2 ≤
      a ^ 2 * ((1 - Λ * a) * (1 - Λ * a / 3) - 2 * Λ * q / 3)

end TruthMines.Geometry.AxisymmetricHorizonBound
end
