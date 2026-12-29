module

public import TruthMines.Results.SupersingularPadicLTranscendence.Statement.Defs
public import TruthMines.Results.SupersingularPadicLTranscendence.Statement.PollackHalfLogIndependence
public import TruthMines.Results.SupersingularPadicLTranscendence.Statement.SparseLineRigidity
public import TruthMines.Results.SupersingularPadicLTranscendence.Statement.MahlerPluckerAndDerivations
public import TruthMines.Results.SupersingularPadicLTranscendence.Statement.GeneralPrimeCentralInterpolation
public import TruthMines.Results.SupersingularPadicLTranscendence.Statement.EllipticClassicalIndependence

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Matrix PowerSeries BigOperators
open IntermediateField WeierstrassCurve TruthMines.SprungChromaticConjectures
open TruthMines.SupersingularPadicLTranscendence

namespace TruthMines.Results.SupersingularPadicLTranscendence.Claim

/-- **Headline Theorem: Functional Transcendence, Sparse Primitive-Line Rigidity, and Exact
Single-Curve, Two-Curve, and Universal Multi-Curve Transcendence Degrees (`5` at `p ∈ {2, 3}`,
`2` at `p ≥ 5`) of Classical Supersingular Elliptic `p`-Adic `L`-Functions over
`BoundedMeromorphicField ℂ_[p]`**. -/
def headline_supersingular_padic_l_transcendence : Prop :=
  -- (I) Unconditional functional transcendence of Pollack's half-logarithms `(s₁, s₂)` for all `p`
    (∀ (p : ℕ) [Fact p.Prime],
      let hp := (Fact.out : p.Prime)
      let hp_norm := padicComplex_norm_p p
      let B := BoundedMeromorphicField ℂ_[p]
      let Blog := B.adjoinSet {toMero (padicLogDisc ℂ_[p] hp hp_norm)}
      AlgebraicIndependent B
        ![toMero (pollackPlusHalfLog ℂ_[p] p hp hp_norm),
          toMero (pollackMinusHalfLog ℂ_[p] p hp hp_norm)] ∧
      B.relDegree (B.adjoinSet
        {toMero (pollackPlusHalfLog ℂ_[p] p hp hp_norm),
          toMero (pollackMinusHalfLog ℂ_[p] p hp hp_norm)}) = 2 ∧
      Blog.relDegree (Blog.adjoinSet
        {toMero (pollackPlusHalfLog ℂ_[p] p hp hp_norm),
          toMero (pollackMinusHalfLog ℂ_[p] p hp hp_norm)}) = 1) ∧
    -- (II) Unconditional sparse primitive-line rigidity across all finite extensions `L / ℚ_[p]`,
    --      all nonzero traces `a ∈ L` of slope `v_p(a) ≥ 1/2`, and all degrees `d ≥ 1`
    (∀ (p : ℕ) [Fact p.Prime]
        (L : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] L]
        (ι : ℂ →+* ℂ_[p]) {a : ℂ_[p]},
      a ∈ L → a ≠ 0 → ‖a‖ ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) →
      ∀ {d : ℕ}, 1 ≤ d →
        ∀ {P : MvPolynomial (Fin 2) (LBoundedPowerSeries p L)},
          P.IsHomogeneous d → P ≠ 0 →
          ¬ Set.Infinite { m : ℕ |
            ∃ (z : ℂ_[p]) (hz : z ∈ primRootSet p m ι) (w : Fin 2 → ℂ_[p]),
              w ≠ 0 ∧
              w ᵥ* (colHnGenDisc (K := ℂ_[p]) p a (m + 1)).map
                (SupersingularPadicLTranscendence.evalDiscHom (mem_primRootSet_norm_lt_one ι hz)) = 0 ∧
              evalBinFormLBounded (mem_primRootSet_norm_lt_one ι hz) P w = 0 }) ∧
    -- (III) Unconditional principal relation ideal `(det S_a - s₁ s₂)` and transcendence degree `5`
    --       of `(S_a, s₁, s₂)` over `ℬ_p` at `p ∈ {2, 3}`, `a ∈ {p, -p}`
    (∀ (p : ℕ) [Fact p.Prime], (p = 2 ∨ p = 3) →
      ∀ {a : ℤ}, (a = (p : ℤ) ∨ a = -(p : ℤ)) → ∀ (ha : (p : ℤ) ∣ a),
        (∀ P : MvPolynomial (Fin 6) (BoundedMeromorphicField ℂ_[p]),
          MvPolynomial.aeval (sixLogEntries p a ha) P = 0 ↔ detRelationPoly p ∣ P) ∧
        AlgebraicIndependent (BoundedMeromorphicField ℂ_[p]) (normLogEntries p a ha) ∧
        (BoundedMeromorphicField ℂ_[p]).relDegree
          ((BoundedMeromorphicField ℂ_[p]).adjoinSet (Set.range (sixLogEntries p a ha))) = 5) ∧
    -- (IV) Single-curve classical Amice–Vélu / Vishik existence, uniqueness, and algebraic
    --      independence over `ℬ_p` and `ℬ_p(log_p(1 + X))` for all primes `p`
    (∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℚ) [W.IsElliptic],
      HasGoodSupersingularReductionAt W p → HasModularFormAwayFrom W p →
      ((∃ α β : ℂ_[p],
          α + β = (apTrace W p : ℂ_[p]) ∧ α * β = (p : ℂ_[p]) ∧ α ≠ β) ∧
        ∀ (η : TameDelta p →* ℤ_[p]ˣ) (ι : ℂ →+* ℂ_[p]) {Ω : ℂ}, Ω ≠ 0 →
          ∀ {α β : ℂ_[p]},
            α + β = (apTrace W p : ℂ_[p]) → α * β = (p : ℂ_[p]) →
            ∃ L : SupersingularPadicLTranscendence.OpenUnitDiscSeries ℂ_[p] × SupersingularPadicLTranscendence.OpenUnitDiscSeries ℂ_[p],
              IsClassicalSupersingularLPair W p η ι Ω α β L ∧
              (∀ L', IsClassicalSupersingularLPair W p η ι Ω α β L' → L' = L) ∧
              AlgebraicIndependent (BoundedMeromorphicField ℂ_[p]) ![toMero L.1, toMero L.2] ∧
              (apTrace W p ≠ 0 →
                AlgebraicIndependent (BoundedMeromorphicField ℂ_[p])
                  ![toMero L.1, toMero L.2,
                    toMero (padicLogDisc ℂ_[p] (Fact.out : p.Prime) (padicComplex_norm_p p))]) ∧
              (apTrace W p = 0 →
                let Blog := (BoundedMeromorphicField ℂ_[p]).adjoinSet
                  {toMero (padicLogDisc ℂ_[p] (Fact.out : p.Prime) (padicComplex_norm_p p))}
                Blog.relDegree (Blog.adjoinSet {toMero L.1, toMero L.2}) = 1))) ∧
    -- (V) Multi-curve transcendence upper bounds (`≤ 5` at `p ∈ {2, 3}`, `≤ 2` at `p ≥ 5` under
    --     explicit modularity of good supersingular curves at `p`), explicit reduction &
    --     modular-symbol certificates, and exact two-curve & multi-curve realizations (`= 5` at
    --     `p = 2` via `11a1` + `27a1`, `= 5` at `p = 3` via `26b1` + `32a2`, and `= 2` at `p ≥ 5`)
    ((∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]),
        (∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
          HasGoodSupersingularReductionAt W p → HasModularFormAwayFrom W p) →
        ((p = 2 ∨ p = 3) →
          (BoundedMeromorphicField ℂ_[p]).relDegree (ClassicalSupersingularField p ι) ≤ 5) ∧
        (5 ≤ p →
          (BoundedMeromorphicField ℂ_[p]).relDegree (ClassicalSupersingularField p ι) ≤ 2)) ∧
      (letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
       HasGoodSupersingularReductionAt curve11a1 2 ∧
       apTrace curve11a1 2 = -2 ∧
       HasGoodSupersingularReductionAt curve27a1 2 ∧
       apTrace curve27a1 2 = 0 ∧
       (∀ (w : ℂ) (f : FrickeForms.S2 11),
         FrickeInterpolation.Sign w → FrickeForms.Fricke f w →
         (∀ j : ℕ, j ≠ 0 →
           PowerSeries.coeff j (UpperHalfPlane.qExpansion 1 f) = (curve11a1.LFunction j : ℂ)) →
         w = 1 ∧
         FrickeInterpolation.raw (FrickeForms.coeffs f) (FrickeForms.kappa 11) 1
           (FrickeInterpolation.fricke 11 1) (0 : ZMod 1) ≠ 0 ∧
         FrickeInterpolation.raw (FrickeForms.coeffs f) (FrickeForms.kappa 11) 1
           (FrickeInterpolation.fricke 11 4) (1 : ZMod 4) -
           FrickeInterpolation.raw (FrickeForms.coeffs f) (FrickeForms.kappa 11) 1
             (FrickeInterpolation.fricke 11 4) (-1 : ZMod 4) ≠ 0) ∧
       (∀ (ι : ℂ →+* ℂ_[2]),
         (∃ (w : ℂ) (f : FrickeForms.S2 11),
           FrickeInterpolation.Sign w ∧ FrickeForms.Fricke f w ∧
           ∀ j : ℕ, j ≠ 0 →
             PowerSeries.coeff j (UpperHalfPlane.qExpansion 1 f) = (curve11a1.LFunction j : ℂ)) →
         HasModularFormAwayFrom curve27a1 2 →
         (BoundedMeromorphicField ℂ_[2]).relDegree
           (TwoCurveSupersingularField curve11a1 curve27a1 2 ι) = 5 ∧
         ((∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
             HasGoodSupersingularReductionAt W 2 → HasModularFormAwayFrom W 2) →
           (BoundedMeromorphicField ℂ_[2]).relDegree (ClassicalSupersingularField 2 ι) = 5))) ∧
      (letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
       HasGoodSupersingularReductionAt curve26b1 3 ∧
       apTrace curve26b1 3 = -3 ∧
       HasGoodSupersingularReductionAt curve32a2 3 ∧
       apTrace curve32a2 3 = 0 ∧
       (∀ (w : ℂ) (f : FrickeForms.S2 26),
         FrickeInterpolation.Sign w → FrickeForms.Fricke f w →
         (∀ j : ℕ, j ≠ 0 →
           PowerSeries.coeff j (UpperHalfPlane.qExpansion 1 f) = (curve26b1.LFunction j : ℂ)) →
         w = 1 ∧
         FrickeInterpolation.raw (FrickeForms.coeffs f) (FrickeForms.kappa 26) 1
           (FrickeInterpolation.fricke 26 1) (0 : ZMod 1) ≠ 0 ∧
         FrickeInterpolation.raw (FrickeForms.coeffs f) (FrickeForms.kappa 26) 1
           (FrickeInterpolation.fricke 26 3) (1 : ZMod 3) -
           FrickeInterpolation.raw (FrickeForms.coeffs f) (FrickeForms.kappa 26) 1
             (FrickeInterpolation.fricke 26 3) (-1 : ZMod 3) ≠ 0) ∧
       (∀ (ι : ℂ →+* ℂ_[3]),
         (∃ (w : ℂ) (f : FrickeForms.S2 26),
           FrickeInterpolation.Sign w ∧ FrickeForms.Fricke f w ∧
           ∀ j : ℕ, j ≠ 0 →
             PowerSeries.coeff j (UpperHalfPlane.qExpansion 1 f) = (curve26b1.LFunction j : ℂ)) →
         HasModularFormAwayFrom curve32a2 3 →
         (BoundedMeromorphicField ℂ_[3]).relDegree
           (TwoCurveSupersingularField curve26b1 curve32a2 3 ι) = 5 ∧
         ((∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
             HasGoodSupersingularReductionAt W 3 → HasModularFormAwayFrom W 3) →
           (BoundedMeromorphicField ℂ_[3]).relDegree (ClassicalSupersingularField 3 ι) = 5))) ∧
      (∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (ι : ℂ →+* ℂ_[p]),
        (∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
          HasGoodSupersingularReductionAt W p → HasModularFormAwayFrom W p) →
        (∃ (W : WeierstrassCurve ℚ) (_ : W.IsElliptic),
          HasGoodSupersingularReductionAt W p) →
        (BoundedMeromorphicField ℂ_[p]).relDegree (ClassicalSupersingularField p ι) = 2))

end TruthMines.Results.SupersingularPadicLTranscendence.Claim
end
