Status: open

# 4D Yang–Mills Existence and Mass Gap (Draft PR #504)

## Latest Milestone (Phase 21, commit f11d163964)
- [Lean] Implemented and verified 7 new theorems in Section 5 of `TwoSliceAndReferenceScaleBridge.lean` (`0 sorry`, `0 warnings`, standard axioms `[propext, Classical.choice, Quot.sound]` only), re-exported via `Main.lean`:
  - `wilsonExpectation_pow_four_firstVar_eq_three_mul`: exact non-perturbative 4th-moment Dyson–Schwinger identity `E[(actionFirstVar β e₀ B)^4] = 3 E[(actionFirstVar β e₀ B)^2 * actionSecondVar β e₀ B]` for traceless Hermitian `B`.
  - `abs_actionSecondVar_suGenerator_le`: sharp pointwise spectral-theorem bound `|actionSecondVar β e₀ (suGenerator N α) U| <= 6 β / N` (`1 <= N`, `0 <= β`).
  - `linkGibbsUpdate_fluct_indexedPlaquette_ge_inv_beta_sq` & `weakCoupling_inv_beta_sq_coercivity_singlePlaquette`: sharp, 4D-volume-uniform, `N`-uniform `Omega(beta^-2)` conditional-Gibbs and single-plaquette coercivity `(N^2 - 1) / (1152 N^2 β^2) <= <(P_{p_0} - linkGibbsUpdate e_0 β P_{p_0})^2>_β <= Var_β(P_{p_0})` (`∀ N >= 2`, `β >= β_0(N)`).
  - `wilsonVariance_sliceZeroMomentumOctahedralClover_eq_sum_spatialCov`: exact 3D spatial-translation identity `Var_β(sliceZeroMomentumOctahedralClover τ) = ∑_{y ∈ Λ_3} Cov_β(P_oct(τ, 0), P_oct(τ, y))`.
  - `weakCoupling_extensive_zeroMomentum_octahedralClover_inv_beta_sq`: sharp `Omega(beta^-2)`, `1/V_3`-free, `N`-uniform unconditional absolute bound `((N^2 - 1) c_zm^2) / (1492992 N^2 β^2) <= pastLinkGibbsFluctSum <= <(H - blockFoldedTransfer M k β ℓ H)^2>_β <= Var_β(H) = c_zm^2 ∑_y Cov_β(P_oct(0, 0), P_oct(0, y))`, plus `χ_max`-conditional variance-ratio contraction when `∑_y Cov_β(P_oct(0, 0), P_oct(0, y)) <= χ_max`.
  - `blockFoldedTransfer_iterated_rungLoss_product`: exact additive variance-drop telescoping `Var_β(T_ℓ h) + ∑_{j=0}^{ℓ-1} <(T_j h - T_{j+1} h)^2>_β = Var_β(h)`, per-rung `pastLinkGibbsFluctSum` lower bounds, and rung-dependent multiplicative contraction `Var_β(T_ℓ h) <= (∏_{j=0}^{ℓ-1} (1 - η j)) Var_β(h)`.
- [argument] Addressed all 4 risks and 4 suggestions from review comment `#issuecomment-7801265174`: distinguished unconditional absolute vs. `χ_max`-conditional variance-ratio bounds, clarified observable scope (equal-time linear/clover/zero-momentum channels vs. arbitrary continuous boundary observables and time-evolved IR states `T_j h`), added a side-by-side comparison table with Lee (`10.5281/zenodo.24150425`, metadata/abstract-only caveat), refreshed prior-art queries, and redacted the notification unsubscribe-auth URL from the PR body.

## Remaining Open Problems (Draft PR #504 stays Draft)
- [argument] Weak-coupling (`β -> ∞`) uniform `q_0 < 1` in `HasSpatialCollarConditionalVarianceFloor` at physical slab thickness `ℓ_k = ceil(d_blk / a(β_k))` across arbitrary continuous gauge-invariant boundary observables (or equivalently, non-trivial per-rung variance-loss rates `η j` on time-evolved IR states `T_j h` across `ℓ_k` rungs in `blockFoldedTransfer_iterated_rungLoss_product`).
- [argument] Volume-uniform zero-momentum `A_1^{++}` susceptibility upper bound `∑_y Cov_β(P_oct(0, 0), P_oct(0, y)) <= χ_max` at weak coupling, and positive-time single-step reference-time effective-mass ceiling `hsingle_step` (`exp(-K a(β_k)) C_k(m_k) <= C_k(m_k + 1)`).
- [argument] Full `R^4` Osterwalder–Schrader and `SO(4)` rotational reconstruction beyond finite channel families `OSQuotientSpace hΓ`.

## Next Concrete Steps
- [argument] Wait for the next automated review on commit `f11d163964` and address any new findings.
- [Lean] Investigate whether 4th-moment Dyson–Schwinger + `blockFoldedTransfer_iterated_rungLoss_product` can be extended to time-evolved observables `T_1 h` (one-step folded transfer of `P_oct` or `O_zm`) or to multi-plaquette / Wilson-loop channels on the folded boundary.
