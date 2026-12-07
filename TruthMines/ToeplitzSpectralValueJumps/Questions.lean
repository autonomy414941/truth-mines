import TruthMines.Frontier
import TruthMines.ToeplitzSpectralValueJumps.Main

/-!
# Named Questions and Frontier for Toeplitz Spectral Value Jumps

This module registers for `#frontier` our Lean 4 formalization of the main theorems from
`experiments/toeplitz-spectral-value-jumps/README.md`:

* `BGConjecture23CubicCounterexample` (**proved**): for the cubic analytic Toeplitz operator
  `A = a(S)` with `a(z) = (z + 11/10)^3 + (z + 11/10)/16` (Laurent band span `3`), rank-one
  compact channels `cubicB`, `cubicC` satisfy `C (A - λI)⁻¹ B = 1_{D_J}(λ) • P_{e₀}` on `(σ(A))ᶜ`,
  disproving Böttcher–Grudsky Conjecture 2.3; the structured spectral value sets `U_<(ε)` and
  `U_≤(ε)` jump from `K` to `K ∪ D_J` at `ε = 1` with Hausdorff distance at least `1 / 1000`;
  and orthogonal projections `B = P_{e₀}`, `C = P_v` (`v ⊥ e₀`) realize the same jump at
  feedback radius `‖v‖`.
* `ToeplitzBandSpanThreeThreshold` (**proved**): every banded half-line Toeplitz operator `T(a)`
  with Laurent band span `p + q ≤ 2` has connected resolvent set and satisfies Böttcher–Grudsky
  Conjecture 2.3 for all compact-channel pairs `(B, C)`, while band span `3` admits a rank-one
  compact counterexample.
* `AnalyticToeplitzHoleSelectionCriterion` (**proved**): for every complex polynomial `a`, every
  bounded connected component `G` of `(σ(a(S)))ᶜ` can be selected individually by rank-one compact
  channels (`C (a(S) - λI)⁻¹ B = 1_G(λ) • P_{e₀}`), and compact channels violating Conjecture 2.3
  exist for `a(S)` if and only if `(σ(a(S)))ᶜ` is disconnected.
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace TruthMines.ToeplitzSpectralValueJumps

/-! ## Settled questions -/

/-- **Cubic Counterexample to Böttcher–Grudsky Conjecture 2.3**: for the cubic polynomial
`a(z) = (z + 11/10)^3 + (z + 11/10)/16` of Laurent band span `3`, the rank-one compact channels
`cubicB`, `cubicC` (and orthogonal projections `P_{e₀}`, `P_v` with `v ⊥ e₀`) produce a positive
locally constant transfer norm on the bounded resolvent component containing `0`, refuting
Conjecture 2.3 and causing an exact spectral value set jump from `K` to `K ∪ D_J` of Hausdorff
distance at least `1 / 1000`. -/
@[open_question, search_keys "Böttcher-Grudsky" "Conjecture 2.3" "Toeplitz operator" "spectral value set" "structured pseudospectrum" "compact channel" "Hausdorff jump"]
def BGConjecture23CubicCounterexample : Prop :=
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

/-- Proof of `BGConjecture23CubicCounterexample`. -/
theorem bgConjecture23CubicCounterexample_proved : BGConjecture23CubicCounterexample := by
  rcases cubic_bgConjecture23_counterexample with
    ⟨hband, hB, hC, htr, hnot, htab, hhaus, hK, hKD⟩
  rcases cubic_orthogonalProjection_counterexample with
    ⟨hvne, hvorth, _, hCproj, hBstar, hCstar, _, hnotp, hopen, hclosed⟩
  exact ⟨hband, hB, hC, htr, hnot, htab, hhaus, hK, hKD,
    ⟨hvne, hvorth, hCproj, hBstar, hCstar, hnotp, hopen, hclosed⟩⟩

/-- **Sharp Laurent Band Span Threshold for Böttcher–Grudsky Conjecture 2.3**: every banded
half-line Toeplitz operator with Laurent band span `p + q ≤ 2` has connected resolvent set and
satisfies Conjecture 2.3 for all compact-channel pairs `(B, C)`, whereas band span `3` admits a
rank-one compact counterexample. -/
@[open_question, search_keys "Böttcher-Grudsky" "banded Toeplitz" "Laurent band span" "connected resolvent" "tridiagonal Toeplitz" "Conjecture 2.3"]
def ToeplitzBandSpanThreeThreshold : Prop :=
  (∀ (a : ℤ →₀ ℂ) (p q : ℕ), laurentBandBound a p q → p + q ≤ 2 →
    IsConnected (spectrum ℂ (toeplitzOp a))ᶜ ∧
    ∀ (B C : Ell2Nat →L[ℂ] Ell2Nat),
      (IsCompactOperator B ∨ IsCompactOperator C) →
      SatisfiesBGConjecture23 (toeplitzOp a) B C) ∧
  (∃ (a : ℤ →₀ ℂ), laurentBandBound a 0 3 ∧
    ∃ (B C : Ell2Nat →L[ℂ] Ell2Nat),
      IsCompactOperator B ∧ IsCompactOperator C ∧
      ¬ SatisfiesBGConjecture23 (toeplitzOp a) B C)

/-- Proof of `ToeplitzBandSpanThreeThreshold`. -/
theorem toeplitzBandSpanThreeThreshold_proved : ToeplitzBandSpanThreeThreshold :=
  sharp_bandSpan_three_threshold

/-- **Single-Hole Selection and Exact Criterion for Analytic Polynomial Toeplitz Operators**:
for every complex polynomial `a : Polynomial ℂ`, every bounded connected component `G` of
`(σ(a(S)))ᶜ` is selected individually by rank-one compact channels
(`C (a(S) - λI)⁻¹ B = 1_G(λ) • P_{e₀}`), and compact channels violating Böttcher–Grudsky
Conjecture 2.3 exist for `a(S)` if and only if `(σ(a(S)))ᶜ` is disconnected. -/
@[open_question, search_keys "Böttcher-Grudsky" "analytic Toeplitz" "spectral hole" "rank-one perturbation" "Hardy space" "Conjecture 2.3"]
def AnalyticToeplitzHoleSelectionCriterion : Prop :=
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

/-- Proof of `AnalyticToeplitzHoleSelectionCriterion`. -/
theorem analyticToeplitzHoleSelectionCriterion_proved :
    AnalyticToeplitzHoleSelectionCriterion :=
  analytic_toeplitz_hole_selection_criterion

end TruthMines.ToeplitzSpectralValueJumps
