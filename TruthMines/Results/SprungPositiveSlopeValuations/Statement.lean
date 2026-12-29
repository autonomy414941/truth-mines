module

public import TruthMines.Results.SprungPositiveSlopeValuations.Statement.RootValuesAndContinuants
public import TruthMines.Results.SprungPositiveSlopeValuations.Statement.UniformPositiveSlopeValuations
public import TruthMines.Results.SprungPositiveSlopeValuations.Statement.CriticalSlopeFiniteInvariant
public import TruthMines.Results.SprungPositiveSlopeValuations.Statement.AlgebraicEigenformSignedBridge

@[expose] public section

set_option autoImplicit false

noncomputable section

open PowerSeries Matrix Filter Topology
open scoped PowerSeries.WithPiTopology BigOperators
open TruthMines.SprungChromaticConjectures
open TruthMines.SprungChromaticConjectures.BoundedKernel
open TruthMines.SprungChromaticConjectures.PeriodLift
open TruthMines.SprungChromaticConjectures.CuspSigned
open CongruenceSubgroup UpperHalfPlane
open TruthMines.SprungPositiveSlopeValuations
open CompactAlgebraicIntegerLift StepMatrixToCuspSignedBridge
open ClosedFormAsymptoticValuation AlgebraicEigenformPositiveSlope

namespace TruthMines.Results.SprungPositiveSlopeValuations.Claim

/-- **Headline Theorem (Period-Free Signed `p`-Adic `L`-Pairs and Deterministic Closed-Form
Cyclotomic Valuations for All-Units Tame-Projected Positive-Slope Weight-Two Cusp Forms)**:
for every prime `p`, every level `N` (`[NeZero N]`, `¬ p ∣ N`), every Fricke sign `w ∈ {1, -1}`,
every normalized Fricke weight-2 cusp form `f : CuspForm (CongruenceSubgroup.Gamma0 N) 2`
(`f(-1 / (N z)) = -w N z^2 f(z)`, `coeff 1 (qExpansion 1 f) = 1`, polynomial Fourier growth
`‖coeff m (qExpansion 1 f)‖^8 ≤ C^8 m^5`, and good-prime `T_p` Fourier recurrence with
algebraic-integer eigenvalue `IsIntegral ℤ a_p`), every tame Dirichlet character
`η : (ZMod (p ^ canonicalC p))ˣ →* ℂˣ`, and every ring embedding `ι : ℂ →+* ℂ_[p]` at which `a_p`
has positive finite `p`-adic slope (`ι a_p ≠ 0` and `‖ι a_p‖ < 1`):
1. There exists a unique uniformly bounded signed power-series pair `V : ℂ_[p]⟦X⟧ × ℂ_[p]⟦X⟧`
   interpolating the tame-projected modular-symbol table `tameCuspTable p N f w η`, with all
   coefficients contained in a single compact period subset `Λ_per ⊆ ℂ_[p]`, and at every level
   `n + 1` and primitive wild frequency `u_idx : ZMod (p ^ (n + 1))` (`IsUnit u_idx`),
   `UniformValuation.P (ι a_p) 1 (ι (ZMod.stdAddChar u_idx)) n (coeff · (-V.1)) (coeff · (-V.2))`
   equals `ι (fullCharacterTwistSum p N f w η (n + 1) u_idx)` summed over **all** units of
   `ℤ / p^{c(p) + n + 1} ℤ`;
2. When `p = 2 ∨ p = 3`, there exists unconditionally a primitive twist `(m₀, u₀)` (`IsUnit u₀`)
   with `fullCharacterTwistSum p N f w η (m₀ + 1) u₀ ≠ 0`;
3. Whenever at least one primitive twist `fullCharacterTwistSum p N f w η (m₀ + 1) u₀` (`IsUnit u₀`)
   is nonzero, the unique critical slope threshold `k ≥ 1` (`IsCriticalThreshold p (v (ι a_p)) k`),
   the explicit tower-independent finite-loss invariant `ℓ = offset D k ≥ 0`, and the attained first
   norm-maximum indices `(i, j)` of `(V.1, V.2)` determine a single deterministic asymptotic valuation
   `v_p(ι (fullCharacterTwistSum p N f w η (n + 1) u_idx)) = closedFormPairVal p (ι a_p) k ℓ (coeff · V.1) (coeff · V.2) i j n`
   (together with nonvanishing) across all `(p - 1) p^n` primitive wild twists of level `p ^ (n + 1)`
   for all `n ≥ N₀`, covering arbitrary fractional positive slopes, Lemma 8.15's full critical-tie
   matrix locus, and its strict sub-regime in Definition 8.3's positive-slope sporadic exclusion. -/
def headline_sprung_positive_slope_valuations : Prop :=
  ∀ {p N : ℕ} [Fact p.Prime] [NeZero N] (_hN : ¬ p ∣ N)
    {w a_p : ℂ} (_hw : FrickeInterpolation.Sign w)
    {f : CuspForm (Gamma0 N) 2} (_hf_fricke : FrickeForms.Fricke f w)
    (_hf_norm : coeff 1 (qExpansion 1 f) = 1)
    {C : ℝ} (_hC_pos : 0 < C)
    (_hf_grow : ∀ m : ℕ, m ≠ 0 → ‖coeff m (qExpansion 1 f)‖ ^ 8 ≤ C ^ 8 * (m : ℝ) ^ 5)
    (_ha_int : IsIntegral ℤ a_p)
    (_hf_hecke : ∀ m : ℕ, m ≠ 0 →
      coeff (p * m) (qExpansion 1 f) =
        a_p * coeff m (qExpansion 1 f) -
          if p ∣ m then (p : ℂ) * coeff (m / p) (qExpansion 1 f) else 0)
    (η : (ZMod (p ^ canonicalC p))ˣ →* ℂˣ)
    (ι : ℂ →+* ℂ_[p]) (ha_nz : ι a_p ≠ 0) (ha_lt : ‖ι a_p‖ < 1),
    ∃ (V : SeriesPair p) (Λ_per : Set ℂ_[p]),
      IsCompact Λ_per ∧
      InterpolationPos (tameCuspTable p N f w η) ι (ι a_p) V ∧
      (∀ U, InterpolationPos (tameCuspTable p N f w η) ι (ι a_p) U → U = V) ∧
      (∀ m : ℕ, coeff m V.1 ∈ Λ_per ∧ coeff m V.2 ∈ Λ_per) ∧
      (∀ (n : ℕ) (u_idx : ZMod (p ^ (n + 1))), IsUnit u_idx →
        UniformValuation.P (ι a_p) 1 (ι (ZMod.stdAddChar u_idx)) n
          (fun m ↦ coeff m (-V.1)) (fun m ↦ coeff m (-V.2)) =
            ι (fullCharacterTwistSum p N f w η (n + 1) u_idx)) ∧
      ((p = 2 ∨ p = 3) →
        ∃ (m₀ : ℕ) (u₀ : ZMod (p ^ (m₀ + 1))), IsUnit u₀ ∧
          fullCharacterTwistSum p N f w η (m₀ + 1) u₀ ≠ 0) ∧
      ((∃ (m₀ : ℕ) (u₀ : ZMod (p ^ (m₀ + 1))), IsUnit u₀ ∧
          fullCharacterTwistSum p N f w η (m₀ + 1) u₀ ≠ 0) →
        ∃ (k i j N₀ : ℕ) (ℓ : ℝ),
          IsCriticalThreshold p (RootValues.v (ι a_p)) k ∧
          0 ≤ ℓ ∧
          (1 / (p : ℝ) ^ k < 2 * RootValues.v (ι a_p) →
            ℓ = 2 * RootValues.v (ι a_p) - 1 / (p : ℝ) ^ k +
              1 / (((p : ℝ) + 1) * (p : ℝ) ^ k)) ∧
          (∀ Z : SprungStepValuation.Tower p,
            let D := SprungStepValuation.factors Z ha_nz
              (positive_slope_of_norm_lt_one ha_nz ha_lt) (norm_one (α := ℂ_[p]))
            FiniteInvariant.First D k ∧
            FiniteInvariant.offset D k = ℓ ∧
            (ℓ = 0 ↔ ∀ m : ℕ, CriticalDichotomy.Tie D (k + 2 * m))) ∧
          ((fun m ↦ coeff m V.1) = 0 ∨ TailEstimate.Leading (fun m ↦ coeff m V.1) i) ∧
          ((fun m ↦ coeff m V.2) = 0 ∨ TailEstimate.Leading (fun m ↦ coeff m V.2) j) ∧
          ∀ n ≥ N₀, ∀ u_idx : ZMod (p ^ (n + 1)), IsUnit u_idx →
            fullCharacterTwistSum p N f w η (n + 1) u_idx ≠ 0 ∧
            RootValues.v (ι (fullCharacterTwistSum p N f w η (n + 1) u_idx)) =
              closedFormPairVal p (ι a_p) k ℓ
                (fun m ↦ coeff m V.1) (fun m ↦ coeff m V.2) i j n)

end TruthMines.Results.SprungPositiveSlopeValuations.Claim
end
