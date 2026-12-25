module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Statements for Transition Exponents of Repeated Orthonormal Bases

Defines unit configurations (`IsUnitConfig`), squared inner-product overlap (`sqOverlap`), the
finite `p`-frame potential (`framePotential`), balanced energy (`balancedEnergyNat`,
`balancedEnergy`), residue gap (`residueGap`), balanced repeated orthonormal bases
(`IsBalancedRepeatedBasis`), optimality sets (`balancedMinimizes`, `optimalitySet`), and the
transition exponent (`transitionExponent`), together with both the fixed-dimension bundled
statement and the uniform quotient-rate transition claims over any `[RCLike 𝕜]`.
-/

set_option autoImplicit false

@[expose] public section

open scoped BigOperators RealInnerProductSpace

namespace TruthMines.Results.RepeatedFrameMinimizers

/-- A configuration of `N` unit vectors in `𝔽^d = EuclideanSpace 𝕜 (Fin d)`. -/
def IsUnitConfig {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ}
    (X : Fin N → EuclideanSpace 𝕜 (Fin d)) : Prop :=
  ∀ i : Fin N, ‖X i‖ = 1

/-- Squared inner-product overlap `s(x, y) = ‖⟪x, y⟫‖²`. -/
noncomputable def sqOverlap {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (x y : EuclideanSpace 𝕜 (Fin d)) : ℝ :=
  ‖@inner 𝕜 _ _ x y‖ ^ (2 : ℕ)

/-- The finite `p`-frame potential `F_p(X) = ∑_{i,j} ‖⟪x_i, x_j⟫‖^p`. -/
noncomputable def framePotential {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ}
    (p : ℝ) (X : Fin N → EuclideanSpace 𝕜 (Fin d)) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, ‖@inner 𝕜 _ _ (X i) (X j)‖ ^ p

/-- Natural-number balanced repeated-basis energy `B = (d - r) k² + r (k + 1)²`
for `k = N / d` and `r = N % d`. -/
def balancedEnergyNat (d N : ℕ) : ℕ :=
  (d - N % d) * (N / d) ^ 2 + (N % d) * (N / d + 1) ^ 2

/-- Real-valued balanced repeated-basis energy `B(d, N)`. -/
noncomputable def balancedEnergy (d N : ℕ) : ℝ :=
  (balancedEnergyNat d N : ℝ)

/-- Residue gap `Δ(d, N) = r (d - r) / d` where `r = N % d`. -/
noncomputable def residueGap (d N : ℕ) : ℝ :=
  ((N % d * (d - N % d) : ℕ) : ℝ) / (d : ℝ)

/-- Intrinsic characterization of a balanced repeated orthonormal basis: all vectors lie on the lines
of a single orthonormal basis `e` of `𝔽^d`, with each axis repeated either `N / d` or `N / d + 1`
times. -/
def IsBalancedRepeatedBasis {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ}
    (X : Fin N → EuclideanSpace 𝕜 (Fin d)) : Prop :=
  ∃ (e : OrthonormalBasis (Fin d) 𝕜 (EuclideanSpace 𝕜 (Fin d)))
    (assign : Fin N → Fin d) (phase : Fin N → 𝕜),
    (∀ i : Fin N, ‖phase i‖ = 1) ∧
    (∀ i : Fin N, X i = phase i • e (assign i)) ∧
    (∀ j : Fin d,
      (Finset.univ.filter fun i : Fin N ↦ assign i = j).card = N / d ∨
      (Finset.univ.filter fun i : Fin N ↦ assign i = j).card = N / d + 1)

/-- A balanced repeated orthonormal basis minimizes `F_p` among all `N`-point unit configurations in
`𝔽^d`. -/
def balancedMinimizes (𝕜 : Type*) [RCLike 𝕜] (d N : ℕ) (p : ℝ) : Prop :=
  ∀ X : Fin N → EuclideanSpace 𝕜 (Fin d), IsUnitConfig X →
    balancedEnergy d N ≤ framePotential p X

/-- The optimality set of exponents `p ∈ (0, 2]` at which a balanced repeated orthonormal basis
minimizes `F_p` in `𝔽^d`. -/
def optimalitySet (𝕜 : Type*) [RCLike 𝕜] (d N : ℕ) : Set ℝ :=
  {p : ℝ | 0 < p ∧ p ≤ 2 ∧ balancedMinimizes 𝕜 d N p}

/-- The transition exponent `p_*^𝔽(d, N) = sup {p ∈ (0, 2] : balanced repeated bases minimize F_p}`. -/
noncomputable def transitionExponent (𝕜 : Type*) [RCLike 𝕜] (d N : ℕ) : ℝ :=
  sSup (optimalitySet 𝕜 d N)

/-- Near-two optimality statement over `[RCLike 𝕜]`. -/
def RepeatedBasisOptimalityNearTwoStatement (𝕜 : Type*) [RCLike 𝕜] : Prop :=
  ∀ {d N : ℕ}, 2 ≤ d → ∀ {p : ℝ}, 0 < p → p < 2 →
    (32768 : ℝ) * (d : ℝ) ^ 4 ≤ (2 - p) * (N : ℝ) →
    ∀ X : Fin N → EuclideanSpace 𝕜 (Fin d), IsUnitConfig X →
      balancedEnergy d N ≤ framePotential p X ∧
      (framePotential p X = balancedEnergy d N ↔ IsBalancedRepeatedBasis X)

/-- Simplex–basis tight-frame competitor (real form). -/
def SimplexTightFrameCompetitorStatement : Prop :=
  ∀ {d k r : ℕ}, 2 ≤ d → 0 < r → r < d → r ≤ k →
    ∀ {p : ℝ}, 0 < p → p < 2 →
      let N : ℕ := k * d + r
      (2 - p) * (N : ℝ) ≤ ((d - r : ℕ) : ℝ) / (4 * (d : ℝ) * ((d : ℝ) + 1)) →
      ∃ X : Fin N → EuclideanSpace ℝ (Fin d),
        IsUnitConfig X ∧ framePotential p X ≤ balancedEnergy d N - residueGap d N / 2

/-- Simplex–basis tight-frame competitor over any `[RCLike 𝕜]`. -/
def SimplexTightFrameCompetitorOverStatement (𝕜 : Type*) [RCLike 𝕜] : Prop :=
  ∀ {d k r : ℕ}, 2 ≤ d → 0 < r → r < d → r ≤ k →
    ∀ {p : ℝ}, 0 < p → p < 2 →
      let N : ℕ := k * d + r
      (2 - p) * (N : ℝ) ≤ ((d - r : ℕ) : ℝ) / (4 * (d : ℝ) * ((d : ℝ) + 1)) →
      ∃ X : Fin N → EuclideanSpace 𝕜 (Fin d),
        IsUnitConfig X ∧ framePotential p X ≤ balancedEnergy d N - residueGap d N / 2

/-- Divisible-cardinality optimality statement over `[RCLike 𝕜]`. -/
def DivisibleRepeatedBasisOptimalityStatement (𝕜 : Type*) [RCLike 𝕜] : Prop :=
  ∀ {d N : ℕ}, 2 ≤ d → d ≤ N → N % d = 0 →
    ∀ {p : ℝ}, 0 < p → p < 2 →
    ∀ X : Fin N → EuclideanSpace 𝕜 (Fin d), IsUnitConfig X →
      balancedEnergy d N ≤ framePotential p X ∧
      (framePotential p X = balancedEnergy d N ↔ IsBalancedRepeatedBasis X)

/-- Transition interval, strict uniqueness, and two-sided rate statement over `[RCLike 𝕜]`. -/
def TransitionExponentStatement (𝕜 : Type*) [RCLike 𝕜] : Prop :=
  ∀ {d N : ℕ}, 2 ≤ d → 16384 * d ^ 4 < N →
    0 < transitionExponent 𝕜 d N ∧
    transitionExponent 𝕜 d N ≤ 2 ∧
    optimalitySet 𝕜 d N = Set.Ioc 0 (transitionExponent 𝕜 d N) ∧
    (∀ {p : ℝ}, 0 < p → p < transitionExponent 𝕜 d N →
      ∀ X : Fin N → EuclideanSpace 𝕜 (Fin d), IsUnitConfig X →
        balancedEnergy d N ≤ framePotential p X ∧
        (framePotential p X = balancedEnergy d N ↔ IsBalancedRepeatedBasis X)) ∧
    (N % d = 0 → transitionExponent 𝕜 d N = 2) ∧
    (0 < N % d →
      (((d - N % d : ℕ) : ℝ) / (4 * (d : ℝ) * ((d : ℝ) + 1) * (N : ℝ))) <
        2 - transitionExponent 𝕜 d N ∧
      2 - transitionExponent 𝕜 d N ≤ (32768 : ℝ) * (d : ℝ) ^ 4 / (N : ℝ))

/-- Field comparison `p_*^ℂ(d, N) ≤ p_*^ℝ(d, N)`. -/
def ComplexLeRealTransitionStatement : Prop :=
  ∀ {d N : ℕ}, 2 ≤ d → 16384 * d ^ 4 < N →
    transitionExponent ℂ d N ≤ transitionExponent ℝ d N

/-- Complete bundled fixed-dimension statement over both `ℝ` and `ℂ`. -/
def RepeatedFrameMinimizersFullStatement : Prop :=
  RepeatedBasisOptimalityNearTwoStatement ℝ ∧
  RepeatedBasisOptimalityNearTwoStatement ℂ ∧
  SimplexTightFrameCompetitorStatement ∧
  SimplexTightFrameCompetitorOverStatement ℂ ∧
  DivisibleRepeatedBasisOptimalityStatement ℝ ∧
  DivisibleRepeatedBasisOptimalityStatement ℂ ∧
  TransitionExponentStatement ℝ ∧
  TransitionExponentStatement ℂ ∧
  ComplexLeRealTransitionStatement

/-- **Two-Sided Transition Rate and Strict Uniqueness for Repeated Orthonormal Bases in `ℝ^d` and
`ℂ^d`** (bundled fixed-dimension statement). -/
def Claim.repeatedFrameTransitionRateAndUniqueness : Prop :=
  RepeatedFrameMinimizersFullStatement

/-- The interval of optimality is closed at its upper endpoint for all `N ≥ d > 0`. -/
def Claim.optimalitySet_eq_interval.{u} : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜] {d N k : ℕ}, 0 < d → 0 < k →
    k * d ≤ N → N ≤ (k + 1) * d →
    optimalitySet 𝕜 d N = Set.Ioc 0 (transitionExponent 𝕜 d N)

/-- Strictly below the threshold every minimizer is a balanced repetition. -/
def Claim.unique_below_transition.{u} : Prop :=
  ∀ {𝕜 : Type u} [RCLike 𝕜] {d N k : ℕ}, 0 < d → 0 < k →
    k * d ≤ N → N ≤ (k + 1) * d → ∀ {p : ℝ}, 0 < p →
    p < transitionExponent 𝕜 d N →
    ∀ {X : Fin N → EuclideanSpace 𝕜 (Fin d)}, IsUnitConfig X →
    balancedEnergy d N ≤ framePotential p X ∧
      (framePotential p X = balancedEnergy d N ↔ IsBalancedRepeatedBasis X)

/-- At odd planar cardinalities the tilt family bounds the threshold strictly from above. -/
def Claim.transitionExponent_planar_lt.{u} : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜] {k : ℕ}, 0 < k →
    transitionExponent 𝕜 2 (2 * k + 1) < 2 - 1 / (3 * (k : ℝ))

/-- Uniform two-sided estimate over every dimension, nonzero remainder, and scalar field:
`1 / (3 k) < 2 - p_*(d, k d + r) ≤ 2 / (k + 1)`. -/
def Claim.uniform_transition_gap.{u} : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜] {d k r : ℕ}, 0 < k →
    0 < r → r < d →
    1 / (3 * (k : ℝ)) < 2 - transitionExponent 𝕜 d (k * d + r) ∧
    2 - transitionExponent 𝕜 d (k * d + r) ≤ 2 / ((k : ℝ) + 1)

/-- The quotient needed for a prescribed accuracy is independent of dimension, nonzero remainder,
and scalar field. -/
def Claim.uniform_transition_limit.{u} : Prop :=
  ∀ {ε : ℝ}, 0 < ε →
    ∃ K : ℕ, ∀ k ≥ K, ∀ d r : ℕ, 0 < r → r < d → ∀ (𝕜 : Type u) [RCLike 𝕜],
      |transitionExponent 𝕜 d (k * d + r) - 2| < ε

/-- Exact quotient invariance is equivalent to an asymptotic lower bound at the planar exponent
and the single ratio `k + 1/2`. -/
def Claim.quotient_invariance_iff_asymptotic_midpoints.{u} : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜] {k : ℕ}, 0 < k →
    ((∀ a b : ℕ, 0 < a → 0 < b →
      transitionExponent 𝕜 (a + b) (k * (a + b) + b) = transitionExponent 𝕜 2 (2 * k + 1)) ↔
    (∀ ε : ℝ, 0 < ε → ∀ n : ℕ, ∃ m : ℕ, n < m ∧
      ∀ X : Fin ((2 * k + 1) * m) → EuclideanSpace 𝕜 (Fin (2 * m)), IsUnitConfig X →
        balancedEnergy (2 * m) ((2 * k + 1) * m) ≤
          framePotential (transitionExponent 𝕜 2 (2 * k + 1)) X + ε * m))

/-- At every quotient `k ≥ 1`, balanced repetitions uniquely minimize throughout
`0 < p ≤ 2k/(k+1)`, uniformly in the dimension and remainder, including the endpoint. -/
def Claim.repeated_basis_optimality_of_quotient.{u} : Prop :=
  ∀ {𝕜 : Type u} [RCLike 𝕜] {d N k : ℕ}, 0 < d → 0 < k →
    k * d ≤ N → N ≤ (k + 1) * d → ∀ {p : ℝ},
    0 < p → p ≤ 2 * (k : ℝ) / (k + 1) →
    ∀ {X : Fin N → EuclideanSpace 𝕜 (Fin d)}, IsUnitConfig X →
    balancedEnergy d N ≤ framePotential p X ∧
      (framePotential p X = balancedEnergy d N ↔ IsBalancedRepeatedBasis X)

end TruthMines.Results.RepeatedFrameMinimizers
