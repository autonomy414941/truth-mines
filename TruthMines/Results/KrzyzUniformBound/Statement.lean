module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Fin.VecNotation

/-!
# Statements for the Uniform All-n Krzyż Coefficient Bound

Declares the atomic Herglotz/singular-inner vocabulary (`AtomicConfig`, `atomicHerglotz`,
`atomicInner`, `atomicPhase`, `atomicSlope`), the explicit single-band and coupled multi-band
uniform upper-bound constants (`krzyzBoundExact`, `krzyzMultiBandExact`), and the six settled
coefficient-bound claims.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.KrzyzUniformBound

structure AtomicConfig where
  N : ℕ
  hN : 1 ≤ N
  mass : Fin N → ℝ
  hmass : ∀ j, 0 < mass j
  angle : Fin N → ℝ
  hangle_strict : StrictMono angle
  hangle_span : angle ⟨N - 1, by omega⟩ < angle ⟨0, by omega⟩ + 2 * Real.pi

/-- The smallest atom angle in `cfg`. -/
def AtomicConfig.firstAngle (cfg : AtomicConfig) : ℝ :=
  cfg.angle ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one cfg.hN⟩

/-- The Herglotz transform of an `N`-atomic positive measure on the unit circle. -/
noncomputable def atomicHerglotz (cfg : AtomicConfig) (z : ℂ) : ℂ :=
  ∑ j : Fin cfg.N,
    (cfg.mass j : ℂ) *
      ((Complex.exp (Complex.I * (cfg.angle j : ℂ)) + z) /
        (Complex.exp (Complex.I * (cfg.angle j : ℂ)) - z))

/-- The `N`-atomic singular inner function `f*(z) = exp(-atomicHerglotz cfg z)`. -/
noncomputable def atomicInner (cfg : AtomicConfig) (z : ℂ) : ℂ :=
  Complex.exp (-atomicHerglotz cfg z)

/-- The boundary phase `φ(θ) = -∑ m_j cot((θ - t_j)/2)` of `atomicInner cfg` on `∂𝔻`,
away from the atom angles (`θ` not congruent to `cfg.angle j` modulo `2π`). -/
noncomputable def atomicPhase (cfg : AtomicConfig) (θ : ℝ) : ℝ :=
  -∑ j : Fin cfg.N,
    cfg.mass j * (Real.cos ((θ - cfg.angle j) / 2) / Real.sin ((θ - cfg.angle j) / 2))

/-- The positive boundary phase derivative `φ'(θ) = ∑ m_j / (2 sin²((θ - t_j)/2))`,
away from the atom angles (`θ` not congruent to `cfg.angle j` modulo `2π`). -/
noncomputable def atomicSlope (cfg : AtomicConfig) (θ : ℝ) : ℝ :=
  ∑ j : Fin cfg.N, cfg.mass j / (2 * (Real.sin ((θ - cfg.angle j) / 2)) ^ 2)

/-- The exact closed-form uniform upper bound (`≈ 0.8658611630`) obtained at truncation
parameter `γ = 100/9`. -/
noncomputable def krzyzBoundExact : ℝ :=
  (10 / 13 : ℝ) * (1 - Real.arccos (10 / 13) / Real.pi) +
    Real.sqrt 69 / (13 * Real.pi) + 18 / (91 * Real.pi)

/-- Explicit rational upper bound (`86587 / 100000 = 0.86587`) exceeding `krzyzBoundExact`. -/
def krzyzBoundRat : ℚ := 86587 / 100000

/-- Dimensionless truncation weight `τ(s) = 1 / (s² - 1)` corresponding to slope ratio `γ = s²`. -/
noncomputable def coupledBandTau (s : ℝ) : ℝ :=
  1 / (s ^ 2 - 1)

/-- Normalized layer phase frequency `c(s_{k-1}, s_k) = (s_{k-1} - 1)(s_k - 1) / (s_{k-1} + s_k)`
along the extremal square-root cumulative slope ray `I(s²) = s x`. -/
noncomputable def coupledBandFreq (sPrev sCurr : ℝ) : ℝ :=
  (sPrev - 1) * (sCurr - 1) / (sPrev + sCurr)

/-- A strictly decreasing sequence of `K + 1` slope-ratio cutoffs `s₀ > s₁ > … > s_K > 1`
whose extremal layer frequencies lie in `(0, 1]` (so every layer phase `π c_k x` stays in `[0, π]`
for all `x ∈ [0, 1]`). -/
structure ValidBandSchedule (K : ℕ) where
  s : Fin (K + 1) → ℝ
  hanti : StrictAnti s
  hlast : 1 < s (Fin.last K)
  hfreq_le : ∀ k : Fin K, coupledBandFreq (s k.castSucc) (s k.succ) ≤ 1

/-- Explicit concave upper-bound profile `F_K(x)` produced by coupled inner-crossing cancellation
on band `0` together with `K` higher `oscH` Fubini bands. -/
noncomputable def coupledMultiBandProfile {K : ℕ} (s : Fin (K + 1) → ℝ) (x : ℝ) : ℝ :=
  let sLast := s (Fin.last K)
  let τ₀ := coupledBandTau (s 0)
  (sLast / (sLast + 1)) * x + τ₀ / Real.pi +
    ((1 + τ₀) / Real.pi) * Real.sin (Real.pi * x) +
    ∑ k : Fin K,
      (2 * (coupledBandTau (s k.succ) - coupledBandTau (s k.castSucc)) / Real.pi) *
        Real.sin ((coupledBandFreq (s k.castSucc) (s k.succ) / 2) * Real.pi * x)

/-- Formal `x`-derivative `F_K'(x)` of `coupledMultiBandProfile s`. -/
noncomputable def coupledMultiBandProfileDeriv {K : ℕ} (s : Fin (K + 1) → ℝ) (x : ℝ) : ℝ :=
  let sLast := s (Fin.last K)
  let τ₀ := coupledBandTau (s 0)
  (sLast / (sLast + 1)) + (1 + τ₀) * Real.cos (Real.pi * x) +
    ∑ k : Fin K,
      (coupledBandTau (s k.succ) - coupledBandTau (s k.castSucc)) *
        coupledBandFreq (s k.castSucc) (s k.succ) *
        Real.cos ((coupledBandFreq (s k.castSucc) (s k.succ) / 2) * Real.pi * x)

/-- Eleven-level rational slope-ratio cutoff schedule (`K = 10` higher Fubini slope bands above
the coupled inner-crossing base band). -/
noncomputable def krzyzMultiBandCutoffs : Fin 11 → ℝ :=
  ![7 / 2, 13 / 4, 3, 14 / 5, 13 / 5, 12 / 5, 11 / 5, 2, 9 / 5, 31 / 20, 27 / 20]

/-- Tangent basepoint `x₀ = 29753 / 40000 = 0.743825` near the maximum of
`coupledMultiBandProfile krzyzMultiBandCutoffs` on `[1 / 2, 1]`. -/
noncomputable def krzyzMultiBandBasepoint : ℝ := 29753 / 40000

/-- Exact closed-form uniform all-`n` Krzyż upper bound (`≈ 0.8508332193`) from the coupled
inner-crossing + 10-band slope-layer profile at `x₀ = 29753 / 40000`. -/
noncomputable def krzyzMultiBandExact : ℝ :=
  coupledMultiBandProfile krzyzMultiBandCutoffs krzyzMultiBandBasepoint +
    max (coupledMultiBandProfileDeriv krzyzMultiBandCutoffs krzyzMultiBandBasepoint *
          ((1 / 2 : ℝ) - krzyzMultiBandBasepoint))
        (coupledMultiBandProfileDeriv krzyzMultiBandCutoffs krzyzMultiBandBasepoint *
          (1 - krzyzMultiBandBasepoint))

/-- Explicit rational uniform all-`n` upper bound (`85084 / 100000 = 0.85084`) exceeding
`krzyzMultiBandExact`. -/
def krzyzMultiBandRat : ℚ := 85084 / 100000

/-- **Global Eighth-Coefficient Upper Bound for Krzyż's Conjecture (`n = 8`, `< 19 / 25 = 0.76`)**:
For every holomorphic `f : 𝔻 → ℂ` with `f z ≠ 0` and `‖f z‖ ≤ 1` on `Metric.ball 0 1`,
`‖iteratedDeriv 8 f 0 / 8!‖ < 19 / 25`. -/
def KrzyzEighthCoefficientSubSeventySix : Prop :=
  ∀ (f : ℂ → ℂ),
    DifferentiableOn ℂ f (Metric.ball 0 1) →
    (∀ z ∈ Metric.ball 0 1, f z ≠ 0) →
    (∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1) →
      ‖iteratedDeriv 8 f 0 / (Nat.factorial 8 : ℂ)‖ < (19 : ℝ) / 25

/-- Claim asserting `KrzyzEighthCoefficientSubSeventySix`. -/
def Claim.krzyzEighthCoefficientSubSeventySix_proved : Prop :=
  KrzyzEighthCoefficientSubSeventySix

/-- **Strict `< 2 / e` Eighth-Coefficient Bound Outside `(exp(-27 / 8), exp(-181 / 200))`**:
For every holomorphic `f : 𝔻 → ℂ` with `f z ≠ 0` and `‖f z‖ ≤ 1` on `Metric.ball 0 1`,
whenever `‖f 0‖ ≤ exp(-27 / 8)` or `exp(-181 / 200) ≤ ‖f 0‖`,
`‖iteratedDeriv 8 f 0 / 8!‖ < 2 / Real.exp 1`. -/
def KrzyzEighthCoefficientOutsideWindowTwoDivE : Prop :=
  ∀ (f : ℂ → ℂ),
    DifferentiableOn ℂ f (Metric.ball 0 1) →
    (∀ z ∈ Metric.ball 0 1, f z ≠ 0) →
    (∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1) →
    (‖f 0‖ ≤ Real.exp (-(27 / 8 : ℝ)) ∨ Real.exp (-(181 / 200 : ℝ)) ≤ ‖f 0‖) →
      ‖iteratedDeriv 8 f 0 / (Nat.factorial 8 : ℂ)‖ < 2 / Real.exp 1

/-- Claim asserting `KrzyzEighthCoefficientOutsideWindowTwoDivE`. -/
def Claim.krzyzEighthCoefficientOutsideWindowTwoDivE_proved : Prop :=
  KrzyzEighthCoefficientOutsideWindowTwoDivE

/-- **Coupled Multi-Band Closed-Form Uniform All-`n` Krzyż Bound**:
For every `n ≥ 1` and every holomorphic `f : 𝔻 → ℂ` with `f z ≠ 0` and `‖f z‖ ≤ 1` on
`Metric.ball 0 1`, `‖iteratedDeriv n f 0 / n!‖ ≤ krzyzMultiBandExact ≈ 0.8508332193`. -/
def KrzyzUniformBoundMultiBandExact : Prop :=
  ∀ (f : ℂ → ℂ),
    DifferentiableOn ℂ f (Metric.ball 0 1) →
    (∀ z ∈ Metric.ball 0 1, f z ≠ 0) →
    (∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1) →
    ∀ n : ℕ, 1 ≤ n →
      ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤ krzyzMultiBandExact

/-- Claim asserting `KrzyzUniformBoundMultiBandExact`. -/
def Claim.krzyzUniformBoundMultiBandExact_proved : Prop :=
  KrzyzUniformBoundMultiBandExact

/-- **Explicit Rational Coupled Multi-Band Uniform All-`n` Krzyż Bound (`< 85084 / 100000`)**:
For every `n ≥ 1` and every holomorphic `f : 𝔻 → ℂ` with `f z ≠ 0` and `‖f z‖ ≤ 1` on
`Metric.ball 0 1`, `‖iteratedDeriv n f 0 / n!‖ < 85084 / 100000`. -/
def KrzyzUniformBoundMultiBandRational : Prop :=
  ∀ (f : ℂ → ℂ),
    DifferentiableOn ℂ f (Metric.ball 0 1) →
    (∀ z ∈ Metric.ball 0 1, f z ≠ 0) →
    (∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1) →
    ∀ n : ℕ, 1 ≤ n →
      ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ < (85084 : ℝ) / 100000

/-- Claim asserting `KrzyzUniformBoundMultiBandRational`. -/
def Claim.krzyzUniformBoundMultiBandRational_proved : Prop :=
  KrzyzUniformBoundMultiBandRational

/-- **Closed-Form Single-Band Uniform All-`n` Krzyż Bound**:
For every `n ≥ 1` and every holomorphic `f : 𝔻 → ℂ` with `f z ≠ 0` and `‖f z‖ ≤ 1` on
`Metric.ball 0 1`, `‖iteratedDeriv n f 0 / n!‖ ≤ krzyzBoundExact ≈ 0.8658611630`. -/
def KrzyzUniformBoundExact : Prop :=
  ∀ (f : ℂ → ℂ),
    DifferentiableOn ℂ f (Metric.ball 0 1) →
    (∀ z ∈ Metric.ball 0 1, f z ≠ 0) →
    (∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1) →
    ∀ n : ℕ, 1 ≤ n →
      ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤ krzyzBoundExact

/-- Claim asserting `KrzyzUniformBoundExact`. -/
def Claim.krzyzUniformBoundExact_proved : Prop :=
  KrzyzUniformBoundExact

/-- **Explicit Rational Single-Band Uniform All-`n` Krzyż Bound (`< 86587 / 100000`)**:
For every `n ≥ 1` and every holomorphic `f : 𝔻 → ℂ` with `f z ≠ 0` and `‖f z‖ ≤ 1` on
`Metric.ball 0 1`, `‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ < 86587 / 100000`. -/
def KrzyzUniformBoundRational : Prop :=
  ∀ (f : ℂ → ℂ),
    DifferentiableOn ℂ f (Metric.ball 0 1) →
    (∀ z ∈ Metric.ball 0 1, f z ≠ 0) →
    (∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1) →
    ∀ n : ℕ, 1 ≤ n →
      ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ < (86587 : ℝ) / 100000

/-- Claim asserting `KrzyzUniformBoundRational`. -/
def Claim.krzyzUniformBoundRational_proved : Prop :=
  KrzyzUniformBoundRational

end TruthMines.Results.KrzyzUniformBound
