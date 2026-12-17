Status: open

# 4D Yang–Mills Existence and Mass Gap (Draft PR #504)

## Latest Milestone (Phase 22, commit ea0859d1c3)
- [Lean] Implemented and verified 6 new theorems in Section 6 of `TwoSliceAndReferenceScaleBridge.lean` (`0 sorry`, `0 warnings`, standard axioms `[propext, Classical.choice, Quot.sound]` only), re-exported via `Main.lean`:
  - `foldedTransfer_selfAdjoint_and_orthProj_past`: exact `L^2` self-adjoint orthogonal-projection structure of `foldedTransfer M m β` on `IsPastFoldedLink M m`.
  - `blockFoldedTransfer_rungFluct_inner_eq_cov_diff`: exact rung-`j` time-evolved inner-product identity `<(T_j h - T_{j+1} h) * (ψ - P_{k+j} ψ)>_β = Cov_β(h, ψ) - Cov_β(h, P_{k+j} ψ)` and Cauchy–Schwarz variance-loss lower bound for `1 <= j` (`k + j < M`).
  - `wilsonVariance_blockFoldedTransfer_ge_correlator_ratio`: sharp all-torus folded-symmetric time-evolved variance lower bound `2 * C_O(j)^2 <= (C_O(0) + C_O(2 * j)) * Var_β(blockFoldedTransfer M 0 β j O)` (`1 <= j < M`), certifying strict variance retention `0 < Var_β(blockFoldedTransfer M 0 β j (zeroSliceOctahedralScalarPlaquette x))` at every intermediate rung `1 <= j < M` across all `β > 0`.
  - `wilsonVariance_blockFoldedTransfer_quarterTorus_eq_correlator`: on `L 0 = 4 * j` (`M = 2 * j`, `j >= 2`), shifted Euclidean site reflection `Θ_j U = siteReflectConfig (timeShiftConfig (2 * j) U)` fixes every link of `IsFoldedBoundarySpatialLink (2 * j) j` pointwise and proves the exact non-perturbative identities `Var_β(blockFoldedTransfer (2 * j) 0 β j O) = C_O(2 * j)` and `∑_{r=0}^{j-1} <(T_r O - T_{r+1} O)^2>_β = C_O(0) - C_O(2 * j)`.
  - `quarterTorus_uvIr_rungLoss_balance`: exact UV-vs-IR rung-`j` Hankel-defect balance `C_O(2 * j) * δ_UV <= (2 * C_O(2 * j) * (C_O(0) + C_O(2 * j)) - 4 * C_O(j)^2) + 4 * C_O(j) * sqrt(Δ_j * δ_UV)`, reducing under `0 < C_O(2 * j)` to `δ_UV <= 2 * (C_O(0) - C_O(2 * j)) + 4 * sqrt(Δ_j * δ_UV)` and `δ_UV <= 4 * (∑_{r<j} Δ_r) + 16 * Δ_j`.
  - `positiveTime_sliceConnectedCorrelator_drop_ge_inv_beta_sq`: bridges unit-rung conditional-Gibbs fluctuations directly to positive-time two-point correlators via `(1 / 2) * <(O - foldedTransfer M 0 β O)^2>_β <= C_O(0) - C_O(1) <= C_O(0) - C_O(τ)` across all `1 <= τ <= 2 * M - 1` (`L 0 = 2 * M >= 2`), proving for all `N >= 2`, `β >= β_0(N)`:
    - Local `O_h`-clover `P_oct`: unconditional additive drop `(N^2 - 1) / (331776 * N^2 * β^2) <= C_{P_oct}(0) - C_{P_oct}(τ)` and unconditional multiplicative contraction `C_{P_oct}(τ) <= (1 - (N^2 - 1) / (331776 * N^2 * β^2)) * C_{P_oct}(0)`.
    - Extensive `(L_1 L_2 L_3)^{-1/2}`-normalized 3D zero-momentum `A_1^{++}` glueball slice sum `O_zm`: unconditional `1 / V_3`-free absolute positive-time drop `(N^2 - 1) / (2985984 * N^2 * β^2) <= C_{O_zm}(0) - C_{O_zm}(τ)`, plus `χ_max`-conditional multiplicative contraction `C_{O_zm}(τ) <= (1 - (N^2 - 1) / (2985984 * N^2 * χ_max * β^2)) * C_{O_zm}(0)` whenever `∑_y Cov_β(P_oct(0, 0), P_oct(0, y)) <= χ_max`.
- [argument] Automated Draft feedback runs once per PR under latest upstream governance, so development continues proactively while keeping PR `#504` in Draft until the weak-coupling continuum gap is resolved.

## Remaining Open Problems (Draft PR #504 stays Draft)
- [argument] Weak-coupling (`β -> ∞`) uniform `q_0 < 1` in `HasSpatialCollarConditionalVarianceFloor` at physical slab thickness `ℓ_k = ceil(d_blk / a(β_k))` across arbitrary continuous gauge-invariant boundary observables (in `quarterTorus_uvIr_rungLoss_balance`, multi-state Hankel log-convexity excess `2 * C_O(2j) * (C_O(0) - C_O(2j))` can absorb equal-time `δ_UV = Omega(beta^-2)` via the `r = 0` UV drop unless UV-to-IR spectral weight or multi-step IR dynamics are controlled).
- [argument] Volume-uniform zero-momentum `A_1^{++}` susceptibility upper bound `∑_y Cov_β(P_oct(0, 0), P_oct(0, y)) <= χ_max` at weak coupling, and positive-time single-step reference-time effective-mass ceiling `hsingle_step` (`exp(-K a(β_k)) C_k(m_k) <= C_k(m_k + 1)`).
- [argument] Full `R^4` Osterwalder–Schrader and `SO(4)` rotational reconstruction beyond finite channel families `OSQuotientSpace hΓ`.

## Next Concrete Steps
- [Lean] Investigate direct Dyson–Schwinger / integration-by-parts bounds on multi-plaquette spatial Wilson loops of arbitrary perimeter on `IsFoldedBoundarySpatialLink` and on 3D spatial covariance decay `Cov_β(P_oct(0, 0), P_oct(0, y))` toward bounding the zero-momentum susceptibility `χ_{A_1^{++}}`.
- [Lean] Explore spectral / Hankel-matrix multi-step bounds linking `quarterTorus_uvIr_rungLoss_balance` across dyadic time scales `j, 2j, 4j` on `L 0 = 2^m` tori.
