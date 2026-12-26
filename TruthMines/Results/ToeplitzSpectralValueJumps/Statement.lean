module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TruthMines.Results.ToeplitzSpectralValueJumps.Statement.Defs

/-!
# Statement: Sharp Bandwidth Threshold and Hole Selection for Toeplitz Spectral Value Jumps

Public specification of the three main theorems:
1. `Claim.bgConjecture23CubicCounterexample`
2. `Claim.toeplitzBandSpan3Threshold`
3. `Claim.analyticToeplitzHoleSelectionCriterion`
-/

set_option autoImplicit false

@[expose] public section

open scoped InnerProductSpace

namespace TruthMines.Results.ToeplitzSpectralValueJumps

namespace Claim

/-- **Cubic Counterexample to Böttcher–Grudsky Conjecture 2.3**: for the cubic polynomial
`a(z) = (z + 11/10)^3 + (z + 11/10)/16` of Laurent band span `3`, the rank-one compact channels
`cubicB`, `cubicC` (and orthogonal projections `P_{e₀}`, `P_v` with `v ⊥ e₀`) produce a positive
locally constant transfer norm on the bounded resolvent component containing `0`, refuting
Conjecture 2.3 and causing an exact spectral value set jump from `K` to `K ∪ D_J` of Hausdorff
distance at least `1 / 1000`. -/
def bgConjecture23CubicCounterexample : Prop :=
  laurentBandBound (laurentOfPoly cubicPoly) 0 3 ∧
  IsCompactOperator cubicB ∧
  IsCompactOperator cubicC ∧
  (∀ lam ∈ cubicSpecᶜ,
    transferOp (toeplitzPolyOp cubicPoly) cubicB cubicC lam =
      Set.indicator loopInterior (fun _ => (1 : ℂ)) lam • projE0) ∧
  ¬ SatisfiesBGConjecture23 (toeplitzPolyOp cubicPoly) cubicB cubicC ∧
  ((∀ ε : ℝ, 0 < ε → ε < 1 →
    spectralValueSetOpen (toeplitzPolyOp cubicPoly) cubicB cubicC ε = cubicSpec ∧
    spectralValueSetClosed (toeplitzPolyOp cubicPoly) cubicB cubicC ε = cubicSpec) ∧
  (spectralValueSetOpen (toeplitzPolyOp cubicPoly) cubicB cubicC 1 = cubicSpec ∧
    spectralValueSetClosed (toeplitzPolyOp cubicPoly) cubicB cubicC 1 =
      cubicSpec ∪ loopInterior) ∧
  (∀ ε : ℝ, 1 < ε →
    spectralValueSetOpen (toeplitzPolyOp cubicPoly) cubicB cubicC ε =
      cubicSpec ∪ loopInterior ∧
    spectralValueSetClosed (toeplitzPolyOp cubicPoly) cubicB cubicC ε =
      cubicSpec ∪ loopInterior)) ∧
  (1 / 1000 : ℝ) ≤ Metric.hausdorffDist cubicSpec (cubicSpec ∪ loopInterior) ∧
  IsCompact cubicSpec ∧
  IsCompact (cubicSpec ∪ loopInterior) ∧
  (cubicRieszVec ≠ 0 ∧
    ⟪cubicRieszVec, e0⟫_ℂ = 0 ∧
    IsCompactOperator cubicCProj ∧
    cubicB = (Submodule.span ℂ ({e0} : Set Ell2Nat)).starProjection ∧
    cubicCProj = (Submodule.span ℂ ({cubicRieszVec} : Set Ell2Nat)).starProjection ∧
    ¬ SatisfiesBGConjecture23 (toeplitzPolyOp cubicPoly) cubicB cubicCProj ∧
    (∀ ε : ℝ, 0 < ε → ∀ lam : ℂ,
      lam ∈ spectralValueSetOpen (toeplitzPolyOp cubicPoly) cubicB cubicCProj ε ↔
        lam ∈ cubicSpec ∨ (lam ∈ loopInterior ∧ ‖cubicRieszVec‖ < ε)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ lam : ℂ,
      lam ∈ spectralValueSetClosed (toeplitzPolyOp cubicPoly) cubicB cubicCProj ε ↔
        lam ∈ cubicSpec ∨ (lam ∈ loopInterior ∧ ‖cubicRieszVec‖ ≤ ε)))

/-- **Sharp Laurent Band Span Threshold for Böttcher–Grudsky Conjecture 2.3**: every banded
half-line Toeplitz operator with Laurent band span `p + q ≤ 2` has connected resolvent set and
satisfies Conjecture 2.3 for all compact-channel pairs `(B, C)`, whereas band span `3` admits a
rank-one compact counterexample. -/
def toeplitzBandSpan3Threshold : Prop :=
  (∀ (a : ℤ →₀ ℂ) (p q : ℕ), laurentBandBound a p q → p + q ≤ 2 →
    IsConnected (spectrum ℂ (toeplitzOp a))ᶜ ∧
    ∀ (B C : Ell2Nat →L[ℂ] Ell2Nat),
      (IsCompactOperator B ∨ IsCompactOperator C) →
      SatisfiesBGConjecture23 (toeplitzOp a) B C) ∧
  (∃ (a : ℤ →₀ ℂ), laurentBandBound a 0 3 ∧
    ∃ (B C : Ell2Nat →L[ℂ] Ell2Nat),
      IsCompactOperator B ∧ IsCompactOperator C ∧
      ¬ SatisfiesBGConjecture23 (toeplitzOp a) B C)

/-- **Single-Hole Selection and Exact Criterion for Analytic Polynomial Toeplitz Operators**:
for every complex polynomial `a : Polynomial ℂ`, every bounded connected component `G` of
`(σ(a(S)))ᶜ` is selected individually by rank-one compact channels
(`C (a(S) - λI)⁻¹ B = 1_G(λ) • P_{e₀}`), and compact channels violating Böttcher–Grudsky
Conjecture 2.3 exist for `a(S)` if and only if `(σ(a(S)))ᶜ` is disconnected. -/
def analyticToeplitzHoleSelectionCriterion : Prop :=
  ∀ a : Polynomial ℂ,
    (∀ lam₀ ∈ (spectrum ℂ (toeplitzPolyOp a))ᶜ,
      Bornology.IsBounded (connectedComponentIn (spectrum ℂ (toeplitzPolyOp a))ᶜ lam₀) →
      ∃ L : Ell2Nat →L[ℂ] ℂ,
        let B : Ell2Nat →L[ℂ] Ell2Nat := projE0
        let C : Ell2Nat →L[ℂ] Ell2Nat := rankOneOp e0 L
        IsCompactOperator B ∧ IsCompactOperator C ∧
        ∀ lam ∈ (spectrum ℂ (toeplitzPolyOp a))ᶜ,
          transferOp (toeplitzPolyOp a) B C lam =
            (connectedComponentIn (spectrum ℂ (toeplitzPolyOp a))ᶜ lam₀).indicator
              (fun _ => (1 : ℂ)) lam • projE0) ∧
    ((∃ B C : Ell2Nat →L[ℂ] Ell2Nat,
        (IsCompactOperator B ∨ IsCompactOperator C) ∧
        ¬ SatisfiesBGConjecture23 (toeplitzPolyOp a) B C) ↔
      ¬ IsConnected (spectrum ℂ (toeplitzPolyOp a))ᶜ)

end Claim

end TruthMines.Results.ToeplitzSpectralValueJumps
