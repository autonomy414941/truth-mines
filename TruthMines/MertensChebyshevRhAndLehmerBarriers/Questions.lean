import TruthMines.Frontier
import TruthMines.MertensChebyshevRhAndLehmerBarriers.LehmerPairsAndBackwardHeatFlowBarrier

/-!
# Settled Reductions, Critical-Line Barriers, and Open Frontier Questions on Mertens Cancellation, Chebyshev Prime Error, and Lehmer Pairs

Kernel-checked main theorems and open frontier questions for
`TruthMines.MertensChebyshevRhAndLehmerBarriers`:

* `MertensAndChebyshevPowerSavingToDirichletGrh` (settled): unconditional parametric Bochner–Abel
  analytic continuation from power-saving Möbius and von Mangoldt sums directly to Mathlib's
  `@[wikidata Q205966] RiemannHypothesis` and `DirichletCharacter.LFunction` zero-free half-planes.
* `BoundedMertensRatioSimpleZeroAndClosePairBarriers` (settled): any square-root Mertens bound
  `|M(n)| ≤ A √n` (`n ≥ 1`) forces `1 ≤ A`, `RiemannHypothesis`, simplicity of every nontrivial
  zeta zero (`analyticOrderAt riemannZeta ρ = 1`), the sharp lower bound
  `1 / (‖ρ‖ * ‖deriv riemannZeta ρ‖) ≤ A`, unboundedness of `|M(n)| / √n` under any multiple zero
  or small-derivative `hardyZ` zero sequence, and inverse-gap blowup
  `2 / (√(1/4 + γ₁²) * M₂ * (γ₂ - γ₁)) ≤ A` across close `hardyZ` zero pairs.
* `LaguerreDeBruijnNewmanAndLehmerPairBreakdownBarriers` (settled): universal Laguerre concavity
  inequality and nonreal-root criterion on `Polynomial.Splits`, exact de Bruijn–Newman
  backward-heat PDE `d/dλ [(deBruijnNewmanPoly λ P)(t)] = -(deBruijnNewmanPoly λ P)''(t)`,
  fourth-derivative neighbor-zero stabilization at `λ = -Δ² / 2` (`8 Δ² ≤ R²`) vs. explicit
  breakdown at `λ = -Δ²` (`11 Δ² < R²`), arbitrary-degree Csordas–Smith–Varga Lehmer-pair
  breakdown for every background `Q` (`Q.eval t_mid ≠ 0`) and `κ > 1 / 2`, and `0 ≤ Λ` from
  negative breakdown parameters tending to `0`.
* `LittlewoodMertensPowerSavingConjecture` (open): Littlewood's 1912 Möbius square-root-plus-`ε`
  cancellation conjecture `|M(n)| = O_ε(n ^ (1 / 2 + ε))`.
* `UnboundedMertensSqrtRatioConjecture` (open): `limsup_{n → ∞} |M(n)| / √n = +∞` beyond
  Odlyzko–te Riele's 1985 disproof of `|M(n)| ≤ √n`.
* `InfinitelyManySmallHardyZDerivativeZerosConjecture` (open): existence of critical-line zeros
  `hardyZ γ = 0` at arbitrarily large heights `γ > T` with arbitrarily small normalized derivative
  `√(1 / 4 + γ²) * ‖ζ'(1 / 2 + i γ)‖ < ε`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.MertensChebyshevRhAndLehmerBarriers

open Complex Polynomial Filter
open scoped Topology

/-- **Theorem A (Unconditional Möbius–Mertens & Chebyshev–von Mangoldt Reductions to `RiemannHypothesis` and Dirichlet GRH)**:
Littlewood's Möbius cancellation `|M(n)| = O_ε(n ^ (1 / 2 + ε))` and Chebyshev's prime-error
bound `|ψ(n) - n| = O_ε(n ^ (1 / 2 + ε))` each unconditionally imply Mathlib's
`RiemannHypothesis`; character-twisted Möbius bounds `‖M(n, χ)‖ = O_ε(n ^ (1 / 2 + ε))` imply
`LFunction χ s ≠ 0` on `{1 / 2 < s.re}` for all `DirichletCharacter ℂ N`; and character-twisted
Chebyshev bounds `‖ψ(n, χ)‖ ≤ C * n ^ β` (`χ ≠ 1`, `0 ≤ β < 1`) imply `LFunction χ s ≠ 0` on
`{β < s.re}`. -/
@[open_question, search_keys "Littlewood Mertens equivalence" "RiemannHypothesis"
  "mertensSum" "chebyshevPsiNat" "DirichletCharacter.LFunction"]
def MertensAndChebyshevPowerSavingToDirichletGrh : Prop :=
  ((∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → |(mertensSum n : ℝ)| ≤ C * (n : ℝ) ^ (1 / 2 + ε)) →
    RiemannHypothesis) ∧
  ((∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
        |chebyshevPsiNat n - (n : ℝ)| ≤ C * (n : ℝ) ^ (1 / 2 + ε)) →
    RiemannHypothesis) ∧
  ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (ε : ℝ), 0 < ε →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
        ‖twistedMertensSum χ n‖ ≤ C * (n : ℝ) ^ (1 / 2 + ε)) →
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      (χ ≠ 1 ∨ s ≠ 1) → 1 / 2 < s.re → DirichletCharacter.LFunction χ s ≠ 0) ∧
    RiemannHypothesis) ∧
  (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
    ∀ (β C : ℝ), 0 ≤ β → β < 1 → 0 ≤ C →
      (∀ n : ℕ, 1 ≤ n → ‖twistedChebyshevPsi χ n‖ ≤ C * (n : ℝ) ^ β) →
      ∀ s : ℂ, β < s.re → DirichletCharacter.LFunction χ s ≠ 0)

theorem mertensAndChebyshevPowerSavingToDirichletGrh_proved :
    MertensAndChebyshevPowerSavingToDirichletGrh :=
  ⟨littlewood_mertens_implies_riemannHypothesis,
   chebyshev_psi_error_implies_riemannHypothesis,
   twisted_mertens_implies_dirichlet_grh,
   fun _ _ _ hχ _ _ hβ0 hβ1 hC hψ =>
    twisted_chebyshev_bound_implies_LFunction_zero_free hχ hβ0 hβ1 hC hψ⟩

/-- **Theorem B (Analytic Simple-Zero Forcing, Inverse-Derivative Lower Bound, and Close `hardyZ` Zero-Pair Blowup)**:
Any global square-root Mertens bound `|M(n)| ≤ A * √n` (`n ≥ 1`) forces `1 ≤ A`,
`RiemannHypothesis`, simplicity of every nontrivial zero `ρ` of `riemannZeta`
(`analyticOrderAt riemannZeta ρ = 1` and `1 / (‖ρ‖ * ‖deriv riemannZeta ρ‖) ≤ A`), and the close
`hardyZ` zero-pair lower bound `2 / (√(1 / 4 + γ₁ ^ 2) * M₂ * (γ₂ - γ₁)) ≤ A`; contrapositively,
any multiple nontrivial zeta zero forces `sup_{n ≥ 1} |M(n)| / √n = +∞`. -/
@[open_question, search_keys "Mertens conjecture" "Odlyzko te Riele"
  "simple zeros of riemannZeta" "hardyZ" "Lehmer pairs"]
def BoundedMertensRatioSimpleZeroAndClosePairBarriers : Prop :=
  (∀ (A : ℝ), (∀ n : ℕ, 1 ≤ n → |(mertensSum n : ℝ)| ≤ A * Real.sqrt (n : ℝ)) →
    1 ≤ A ∧ RiemannHypothesis ∧
    ∀ (ρ : ℂ), riemannZeta ρ = 0 → (¬∃ k : ℕ, ρ = -2 * ((k : ℂ) + 1)) → ρ ≠ 1 →
      ρ.re = 1 / 2 ∧ deriv riemannZeta ρ ≠ 0 ∧ analyticOrderAt riemannZeta ρ = 1 ∧
      1 / (‖ρ‖ * ‖deriv riemannZeta ρ‖) ≤ A) ∧
  (∀ (ρ : ℂ), riemannZeta ρ = 0 → (¬∃ k : ℕ, ρ = -2 * ((k : ℂ) + 1)) → ρ ≠ 1 →
    deriv riemannZeta ρ = 0 →
    ∀ A : ℝ, ∃ n : ℕ, 1 ≤ n ∧ A * Real.sqrt (n : ℝ) < |(mertensSum n : ℝ)|) ∧
  (∀ (A γ₁ γ₂ M₂ : ℝ),
    (∀ n : ℕ, 1 ≤ n → |(mertensSum n : ℝ)| ≤ A * Real.sqrt (n : ℝ)) →
    γ₁ < γ₂ → 0 < M₂ → hardyZ γ₁ = 0 → hardyZ γ₂ = 0 →
    (∀ t ∈ Set.Icc γ₁ γ₂,
      ‖deriv (deriv riemannZeta) ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M₂) →
    2 / (Real.sqrt (1 / 4 + γ₁ ^ 2) * M₂ * (γ₂ - γ₁)) ≤ A)

theorem boundedMertensRatioSimpleZeroAndClosePairBarriers_proved :
    BoundedMertensRatioSimpleZeroAndClosePairBarriers :=
  ⟨fun _ hM =>
    let ⟨hA1, hRH, _⟩ := mertens_sqrt_implies_rh_and_zeta_lower_bound hM
    ⟨hA1, hRH, fun _ hζ0 hnt hne1 =>
      let ⟨hre, hd, hord, _, hlb⟩ :=
        mertens_sqrt_forces_simple_zeros_and_deriv_bound hM hζ0 hnt hne1
      ⟨hre, hd, hord, hlb⟩⟩,
   fun _ hζ0 hnt hne1 hmult => unbounded_mertens_ratio_of_multiple_zero hζ0 hnt hne1 hmult,
   fun _ _ _ _ hM hlt hM₂ hZ₁ hZ₂ hbd =>
    hardyZ_close_zeros_mertens_constant_lower_bound hM hlt hM₂ hZ₁ hZ₂ hbd⟩

/-- **Theorem C (Laguerre Concavity Obstruction, de Bruijn–Newman Heat PDE, Neighbor Stabilization vs. Csordas–Smith–Varga Lehmer-Pair Breakdown)**:
Every real-split polynomial `P : Polynomial ℝ` obeys `0 ≤ (P'(t))² - P(t) P''(t)`;
`deBruijnNewmanPoly` obeys `d/dλ [(deBruijnNewmanPoly λ P)(t)] = -(deBruijnNewmanPoly λ P)''(t)`;
flanking a close pair by an outer symmetric pair `8 Δ² ≤ R²` stabilizes real splitting at the
isolated threshold `λ = -Δ² / 2`, whereas `11 Δ² < R²` forces nonreal complex roots at
`λ = -Δ² < 0`; any background polynomial `Q` with `Q.eval t_mid ≠ 0` breaks real splitting at
`λ = -κ Δ²` (`κ > 1 / 2`) for all `0 < Δ < Δ₀`; and negative breakdown sequences tending to `0`
force `0 ≤ Λ`. -/
@[open_question, search_keys "de Bruijn Newman constant" "Csordas Smith Varga"
  "Lehmer pairs" "Laguerre inequality" "backward heat equation"]
def LaguerreDeBruijnNewmanAndLehmerPairBreakdownBarriers : Prop :=
  (∀ (P : Polynomial ℝ), P.Splits → ∀ t : ℝ,
    0 ≤ (P.derivative.eval t) ^ 2 - P.eval t * P.derivative.derivative.eval t) ∧
  (∀ (P : Polynomial ℝ) (lam t : ℝ),
    HasDerivAt (fun s : ℝ => (deBruijnNewmanPoly s P).eval t)
      (-(deBruijnNewmanPoly lam P).derivative.derivative.eval t) lam) ∧
  (∀ (t_mid Δ R : ℝ), 0 < Δ → 8 * Δ ^ 2 ≤ R ^ 2 →
    (deBruijnNewmanPoly (-Δ ^ 2 / 2) (quarticLehmerPair t_mid Δ R)).Splits) ∧
  (∀ (t_mid Δ R : ℝ), 0 < Δ → 11 * Δ ^ 2 < R ^ 2 →
    ¬ (deBruijnNewmanPoly (-Δ ^ 2) (quarticLehmerPair t_mid Δ R)).Splits ∧
    ∃ z : ℂ,
      Polynomial.aeval z (deBruijnNewmanPoly (-Δ ^ 2) (quarticLehmerPair t_mid Δ R)) = 0 ∧
      z.im ≠ 0) ∧
  (∀ (Q : Polynomial ℝ) (t_mid : ℝ), Q.eval t_mid ≠ 0 →
    ∀ (κ : ℝ), 1 / 2 < κ →
      ∃ Δ₀ : ℝ, 0 < Δ₀ ∧ ∀ Δ : ℝ, 0 < Δ → Δ < Δ₀ →
        ¬ (deBruijnNewmanPoly (-κ * Δ ^ 2) (((X - C t_mid) ^ 2 - C (Δ ^ 2)) * Q)).Splits) ∧
  (∀ (AllRealZeros : ℝ → Prop) (Λ : ℝ),
    (∀ lam : ℝ, Λ < lam → AllRealZeros lam) →
    ∀ (lamSeq : ℕ → ℝ), (∀ k : ℕ, ¬ AllRealZeros (lamSeq k)) →
      Tendsto lamSeq atTop (𝓝 0) → 0 ≤ Λ)

theorem laguerreDeBruijnNewmanAndLehmerPairBreakdownBarriers_proved :
    LaguerreDeBruijnNewmanAndLehmerPairBreakdownBarriers :=
  ⟨fun _ hP t => laguerre_inequality_of_splits hP t,
   deBruijnNewmanPoly_hasDerivAt_lam,
   fun _ _ _ hΔ hsep => (quartic_lehmer_pair_stabilized_at_isolated_threshold hΔ hsep).1,
   fun _ _ _ hΔ hlehmer => quartic_lehmer_pair_breaks_at_neg_sq hΔ hlehmer,
   fun Q t_mid hQ _ hκ =>
    let ⟨Δ₀, hΔ₀, hspec⟩ := arbitrary_background_lehmer_pair_breaks_real_splitting Q t_mid hQ hκ
    ⟨Δ₀, hΔ₀, fun Δ h1 h2 => (hspec Δ h1 h2).1⟩,
   fun _ _ hthresh _ hfail htend =>
    lehmer_pair_thresholds_imply_deBruijnNewman_nonneg hthresh hfail htend⟩

/-! ### Open Frontier Questions -/

/-- **Open Frontier — Littlewood's Möbius Power-Saving Conjecture (Littlewood 1912)**:
For every `ε > 0`, `M(n) = ∑_{1 ≤ k ≤ n} μ(k) = O_ε(n ^ (1 / 2 + ε))`, which by
`littlewood_mertens_implies_riemannHypothesis` unconditionally implies `RiemannHypothesis`. -/
@[open_question, search_keys "Littlewood 1912" "Mertens function" "Riemann Hypothesis"
  "sum of Moebius function" "power saving"]
def LittlewoodMertensPowerSavingConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → |(mertensSum n : ℝ)| ≤ C * (n : ℝ) ^ (1 / 2 + ε)

/-- **Open Frontier — Unboundedness of the Square-Root Mertens Ratio (`limsup |M(n)| / √n = +∞`)**:
Beyond Odlyzko and te Riele's 1985 disproof of `|M(n)| ≤ √n`, `|M(n)| / √n` exceeds every finite
constant `A : ℝ` infinitely often (Ingham 1942; Montgomery 1977). -/
@[open_question, search_keys "unboundedness of M(x)/sqrt(x)" "Ingham 1942"
  "Odlyzko te Riele" "Mertens ratio unbounded" "summatory Moebius"]
def UnboundedMertensSqrtRatioConjecture : Prop :=
  ∀ A : ℝ, ∃ n : ℕ, 1 ≤ n ∧ A * Real.sqrt (n : ℝ) < |(mertensSum n : ℝ)|

/-- **Open Frontier — Arbitrarily Small Normalized Critical-Line Derivatives at High `hardyZ` Zeros**:
For every `ε > 0` and every height `T : ℝ`, there exists a critical-line zero `γ > T` of Mathlib's
`hardyZ` (`hardyZ γ = 0`) with `√(1 / 4 + γ ^ 2) * ‖deriv riemannZeta (1 / 2 + γ * I)‖ < ε`
(which by `unbounded_mertens_ratio_of_small_hardyZ_deriv` unconditionally implies
`UnboundedMertensSqrtRatioConjecture`, and occurs across infinite sequences of normalized
Csordas–Smith–Varga Lehmer pairs). -/
@[open_question, search_keys "Lehmer pairs" "hardyZ" "small values of zeta'(rho)"
  "Csordas Smith Varga" "Goneka Hejhal"]
def InfinitelyManySmallHardyZDerivativeZerosConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ T : ℝ,
    ∃ γ : ℝ, T < γ ∧ hardyZ γ = 0 ∧
      Real.sqrt (1 / 4 + γ ^ 2) *
        ‖deriv riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I)‖ < ε

end TruthMines.MertensChebyshevRhAndLehmerBarriers
