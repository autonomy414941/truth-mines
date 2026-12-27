module

public import TruthMines.Core.Geometry.Lorentzian.EinsteinMatter.EinsteinTensor
public import TruthMines.Core.Geometry.Lorentzian.EinsteinMatter.ScalarCovariant
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Charging a stationary vacuum reduction at fixed orbit metric

The timelike reduction in Klemm, Nozawa and Rabbiosi, arXiv:1506.09017,
§2, has a three-dimensional Riemannian metric h. We use its Ricci and
log-norm equations. In their notation s = φ + log Λ, W = 2 exp(φ) ω
and A, B are 2 exp(φ/2) times the two Maxwell potential differentials.
These normalizations allow different positive cosmological constants
in the two reductions. Only the indicated equations are imposed.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Manifold ContDiff
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.StationaryOrbitCharging

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "T" => TangentSpace I₀

/-- Covariant square of a real one-form at a point. -/
def square {p : M} (a : T p →L[ℝ] ℝ) : T p →L[ℝ] T p →L[ℝ] ℝ :=
  a.smulRight a

/-- The trace-reversed orbit equation (2.10) and the scalar equation for
φ obtained from (2.11)–(2.12). The trace of the covariant Hessian uses
the same metric and connection as the Ricci tensor. -/
def Equations (g : PseudoRiemannianMetric I₀ M)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hd : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (hD : D.torsion = 0) (s : M → ℝ) (hs : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ s)
    (W A B : ∀ p : M, T p →L[ℝ] ℝ) : Prop :=
  (∀ p v w, 2 * CurvatureOperator.ricciTensor D hd hD p v w =
    4 * Real.exp (s p) * g.form p v w + mvfderiv I₀ s p v * mvfderiv I₀ s p w
      + W p v * W p w - A p v * A p w - B p v * B p w) ∧
  ∀ p, g.metricTrace p (covariantOneForm D
    (scalarZeroForm s hs).exteriorDerivative p) = 2 * Real.exp (s p)
      + g.metricTrace p (square (W p)) -
        (g.metricTrace p (square (A p)) + g.metricTrace p (square (B p))) / 2

/-- A positive gap at q forces quantitative independence of the seed twist
and both target Maxwell covectors in every open seed lapse superlevel
containing q. In the other case both Maxwell covectors vanish and
the twist is fixed up to sign.
There is no map between potentials in the hypotheses. -/
def Claim.charging : Prop :=
  ∀ {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    (g : PseudoRiemannianMetric 𝓘(ℝ,E) M)
    (D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type))
    (hd : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (hD : D.torsion = 0) (s t : M → ℝ)
    (hs : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ s) (ht : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ t)
    (W₀ W A B : ∀ p : M, TangentSpace 𝓘(ℝ,E) p →L[ℝ] ℝ),
    Module.finrank ℝ E = 3 → g.Compatible D →
    (∀ p v, v ≠ 0 → 0 < g.form p v v) →
    (∀ k, IsCompact {p | s p ≤ k}) →
    Equations g D hd hD s hs W₀ 0 0 → Equations g D hd hD t ht W A B →
    (∀ q, s q ≤ t q) ∧
      ((s = t ∧ A = 0 ∧ B = 0 ∧ ∀ p, square (W p) = square (W₀ p)) ∨
       (s ≠ t ∧ ∀ (q : M) (k c : ℝ), s q < k → 0 ≤ c → c < t q - s q →
         ∃ p, s p < k ∧ c < t p - s p ∧ ∀ v,
           4 * (Real.exp (t p) - Real.exp (s p)) * g.form p v v ≤
             (W₀ p v)^2 + (A p v)^2 + (B p v)^2))

end TruthMines.Results.StationaryOrbitCharging
