module

public import TruthMines.Results.VacuumShrinkingEndContinuation.Defs
public import TruthMines.Results.VacuumShrinkingEndContinuation.BianchiStress
public import TruthMines.Results.VacuumShrinkingEndContinuation.RankedBianchi
public import TruthMines.Results.VacuumShrinkingEndContinuation.RankedCurvCurrent
public import TruthMines.Results.VacuumShrinkingEndContinuation.ChartPullback
public import TruthMines.Results.VacuumShrinkingEndContinuation.CollarReduction
public import TruthMines.Results.VacuumShrinkingEndContinuation.CommutedEnergy
public import TruthMines.Results.VacuumShrinkingEndContinuation.LowOrderClosure
public import TruthMines.Results.VacuumShrinkingEndContinuation.SpikeSubdivision
public import TruthMines.Results.VacuumShrinkingEndContinuation.PointwiseBootstrap
public import TruthMines.Results.VacuumShrinkingEndContinuation.NormalFrameExtension
public import TruthMines.Results.VacuumShrinkingEndContinuation.NormalChartCoverage
public import TruthMines.Results.VacuumShrinkingEndContinuation.SeeleyExtension
public import TruthMines.Results.VacuumShrinkingEndContinuation.ReducedWaveExistence
public import TruthMines.Results.VacuumShrinkingEndContinuation.ThickenedSyncPatch
public import TruthMines.Results.VacuumShrinkingEndContinuation.MaximalityTransfer

/-!
# Scale-Invariant Continuation at a Shrinking Four-Dimensional Vacuum End

Main theorem establishing that in **any** smooth connected Hausdorff second-countable maximal
globally hyperbolic four-dimensional pure Einstein vacuum development `(M, g, Σ)`
(`Ric^{(4)}(g) = 0`, signature `(-, +, +, +)`), an admissible shrinking-cone window
`Φ : D(R) → M` (`D(R) = {-R ≤ t < 0, ‖x‖ ≤ -t}`) with uniform chart-geometry bound `Λ ≥ 2` and
sufficiently small scale-invariant logarithmic deformation average

`𝒜 = limsup_{r ↓ 0} (∫_r^R τ H(-τ)² dτ) / log(R / r) < ε_Λ²`

cannot terminate at a naked or boundary singularity: `Φ(t, x)` converges uniformly as `t ↑ 0` to
a single regular interior spacetime point `p ∈ M` of the **original** maximal development `M`.

Equivalently, every genuine terminal shrinking vacuum end at geometric control scale `Λ ≥ 2`
satisfies the universal positive logarithmic concentration lower bound `𝒜 ≥ ε_Λ²`, without
assuming symmetry, self-similarity, bounded `∫ H dt`, or surviving volume under the slice normal
flow.

## Four-Stage Proof Architecture

1. **Stage I — Scale-dependent vanishing collar, commuted Bianchi–Maxwell stress, and 4D vacuum
   `L⁴` closure (`CollarReduction.lean`, `BianchiStress.lean`, `RankedBianchi.lean`,
   `CommutedEnergy.lean`, `LowOrderClosure.lean`, `SpikeSubdivision.lean`)**:
   Open a possibly null lateral boundary inside `chart.target` via an arbitrarily thin
   scale-dependent exterior collar `0 < w(τ) < c_n` with `K_n w(τ) < w'(τ) ≤ 1/4` on each dyadic
   time interval `τ ∈ [R 2^{-(n+1)}, R 2^{-n}]` (for which slice-preserving rescaling
   `x_old = α(τ) x` with `α(τ) = 1 + w(τ)/τ ∈ (1, 5/4]` maintains uniform control scale `4 Λ`
   independently of how fast `c_n ↓ 0`, preserves `|∇T|_G` pointwise so `H_collar ≤ H + 1` leaves
   `HasSmallLogDeformationAvg4` valid at the exact same `ε > 0`, and yields pointwise strict
   outflow on every slice `-R ≤ t < 0` while transferring uniform convergence of the rescaled
   window back to the original window); commute the differential Bianchi system to arbitrary rank `F_j = ∇^j Rm` with
   spectator-contracted Maxwell stress on the last antisymmetric pair; reconstruct all of `F₀`
   algebraically from `S_{abc} = R_{abcd} T^d = ±(curl(∇T))_{abc}` via `|Rm|_{G_T}² = 4 |S|_{G_T}²`
   in 4D vacuum; close the moving-cone `L³`/`L⁴` trace-and-integration-by-parts estimates `(2)–(4)`;
   and transport low-order energy across arbitrarily high narrow deformation spikes (`τ H` unbounded)
   by adaptive dyadic slab subdivision `N_j = ⌈C_* (1 + M_j² / η²)⌉` (`∑_{j ≤ m} M_j² ≤ C₀ + C ε_Λ² m`)
   to obtain `w₀ ≲ τ^{-δ}` and `w₁ ≲ τ^{-1.01}`.
2. **Stage II — Dyadic time-averaged Sobolev + `T`-flow descent bootstrap and synchronous normal
   geodesic frame (`PointwiseBootstrap.lean`, `NormalFrameExtension.lean`)**:
   Prove the boundary-valid two-segment averaging inequality
   `u_i ≲ D_t^{3/2} w_i + D_t^{1/2} w_{i+1} + D_t^{-1/2} w_{i+2}` (`D_t = τ⁻¹ + H`), apply it on
   dyadic time averages `ū_i` (where the dyadic mean of `(1 + τ H)^{3/2}` is `O(d^{-δ})`) for high
   ranks `i ≥ k`, and integrate along the outgoing `T`-flow (`exp(C ∫ H) ≲ τ^{-δ}`) to descend to
   uniform pointwise bounds at lower ranks `0 ≤ i < k` across exceptional times where `τ H` may be
   unbounded; iterate in three passes (`b = 1.51 → 1.03 → 0.07`, `k = 1, 2, 4`) to obtain
   `u₀ + u₁ + u₂ ≲ τ^{-0.16}`; shoot future unit normal geodesics `U` from a late low-deformation
   slice `t = -a` to build a global injective synchronous chart `g = -ds² + h'(s, y)` on
   `0 < s < L(y)` converging to an interior tip `(s_*, y_*)`; and repeat the stress estimates with
   `G_U = g + 2 U^♭ ⊗ U^♭` (using the rank-independent causal flux sandwich `(2 b_U)⁻¹` to `2 b_U`)
   to obtain continuous limits of all metric and curvature jets up to `s = L(y)` including the tip.
3. **Stage III — Smooth jet extension, periodic finite-difference reduced Einstein wave existence,
   and Bianchi constraint propagation (`ReducedWaveExistence.lean`)**:
   Extend the synchronous metric smoothly across `s = L(y)` via implicitly regularized distance
   `s = (L * φ_d)(y) + (2K + 1)d` and infinite dyadic Lagrange moments `∑_{j ≥ 0} c_j f(s - b_j d, y)`,
   solve the gauge-damped reduced Einstein system `Ric(g)_{ab} - ∇_{(a} C_{b)} = 0` on a periodic
   spatial box with uniform lifespan as `s₀ ↑ 0` via symbolic mesh-`h` finite-difference ODE
   energies (`m = 8` base + `m > 8` linear Grönwall + diagonal compactness), identify with the
   original metric on `s < L(y)`, and propagate `C^λ ≡ 0` across an enlarged shifted graph
   `s - L(y) < α(s)` (`α' = -K₁ α`) around the tip via the contracted Bianchi wave equation.
4. **Stage IV — Thickened patch, parallel-triad Bianchi uniqueness, and two-chart Cauchy gluing
   into the original maximal development (`MaximalityTransfer.lean`)**:
   Thicken the subgraph across the tip to `P` (`s - L(y) < b e^{-K₂ s} χ(y)`), take the maximal
   open past-closed injective local isometry `ψ : U → M` extending the cone identification, rule
   out paired boundary limits `(p_n → p ∈ P \ U, ψ(p_n) → p' ∈ M)` by compact causal hulls,
   normal geodesic continuation, and parallel-triad Bianchi hyperbolic uniqueness, and on a
   shrunk precompact connected open subpatch `Q ⊆ P` around the tip `0` form the two-chart
   Hausdorff second-countable smooth Ricci-flat quotient `(M ⊔ Q) / ~` keeping `Σ` Cauchy if
   `0 ∉ U`, contradicting maximality to prove `0 ∈ U` and uniform convergence of `Φ(t, x)` to
   `ψ(0) ∈ M`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace TruthMines.VacuumShrinkingEndContinuation

/-- **Logarithmically Averaged Small Deformation Forces Continuation at a Shrinking 4D Vacuum End.**

For every uniform geometric control constant `Λ ≥ 2`, there exists `ε > 0` depending **only** on
`Λ` such that for **every** connected, Hausdorff, second-countable, smooth oriented time-oriented
maximal globally hyperbolic 4-dimensional Einstein vacuum development `(M, dev)`
(`Ric^{(4)}(g) = 0`), every cone height `R > 0`, and every admissible shrinking-cone window
`Φ : D(R) → M` (`ShrinkingVacuumEndWindow4 dev R Λ Φ`), if the scale-invariant logarithmic
deformation average satisfies `HasSmallLogDeformationAvg4 dev R Φ ε`
(`limsup_{r ↓ 0} (∫_r^R τ H(-τ)² dτ) / log(R / r) < ε²`), then there exists a point `p ∈ M` in the
**original** maximal development to which `Φ(t, x)` converges uniformly on `D(R)` as `t ↑ 0`:
every neighborhood `O ∈ 𝓝 p` contains `Φ(t, x)` for all `(t, x) ∈ D(R)` with `-a < t` for some
`a > 0`. -/
theorem shrinking_vacuum_end_continuation.{u} (Λ : ℝ) (hΛ : (2 : ℝ) ≤ Λ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
        [ConnectedSpace M]
        (dev : VacuumDevelopment4 M),
        IsMaximalVacuumDevelopment4 dev →
        ∀ (R : ℝ) (_hR : 0 < R) (Φ : SpacetimePt4 → M)
          (_W : ShrinkingVacuumEndWindow4 dev R Λ Φ),
          HasSmallLogDeformationAvg4 dev R Φ ε →
          ∃ p : M, ∀ O ∈ nhds p, ∃ a : ℝ, 0 < a ∧
            ∀ q ∈ shrinkingCone4 R, -a < q 0 → Φ q ∈ O := by
  apply shrinking_window_reduces_to_strictly_outflowing Λ hΛ
  exact strictly_outflowing_end_continuation (by linarith)

end TruthMines.VacuumShrinkingEndContinuation
end
