# Weak Cosmic Censorship Conjecture (4D Vacuum, Shlapentokh-Rothman Question 1)

Status: open

## Target
Negative resolution of Question 1 in Yakov Shlapentokh-Rothman, *Twisted Self-Similarity and the Einstein Vacuum Equations*, Commun. Math. Phys. 401(2) (2023), 2269-2325 (arXiv:2205.11715v2, Section 1.3, pp. 9-10): prove in Lean 4 that for every `C_0 > 0`, there exists `eps_0 > 0` such that for every `0 < |eps| < eps_0`, no `C^7` `v`-shift self-similar double-null 4D Einstein vacuum metric `g` on the unit-slice double cone `W_1` with incoming Fefferman-Graham quadrupole seed data (Corollary 6.1 and Theorem A.1(3)) and `O(|eps|)` `C^7(W_1)` smallness (Theorem 6.3 and Theorem A.1(2)) can carry outgoing untwisted Fefferman-Graham geometry (`g(K, K)|_{t = +r} = 0`).

## Verified Milestones
- [Lean] Compiled and verified (`[propext, Classical.choice, Quot.sound]`, pushed on branch `fg-question1-disproof` at `80c8fd151a`):
  1. `AzimuthalPullback`: exact finite-`eps` azimuthal pullback geometry and zero-twist invariants.
  2. `VDNSeedModel`: explicit 4D Cartesian quadrupole linear wave (`fgVDNLinearWave`), bi-cone linear obstruction (`biConeVDNLinearFiniteEpsObstruction`), and `O(|eps|^{3/2})` `C^2(W_1)` contradiction threshold.
  3. `DoubleNullGaugeAndData`: finite-`eps` `v`-shift double-null vacuum metric predicate (`IsVShiftDoubleNullVacuumMetric`), incoming Fefferman-Graham quadrupole data on `IncomingNullCone` (`HasIncomingFGQuadrupoleData`), outgoing untwisted predicate on `OutgoingNullCone` (`HasOutgoingFGGeometry`), and explicit non-vacuity/non-triviality witnesses.
  4. `SphereSO3Calculus`: pole-free global `SO(3)` angular calculus on `S^2`, Spin-1 and Spin-2 Bochner inequalities (`sphereAvg_spin1_bochner_le`, `sphereAvg_spin2_bochner_le`), Poincare inequalities, and positive-damping wave energy estimate (`w1_damped_wave_energy`) on `W_1 = [-1, 1] x S^2`.
- [computation] Exact 3+1D (non-axisymmetric) SymPy polynomial certificates (`[0]*10` across all 5 double-null metric sectors `alpha`, `q_vv`, `trG`, `b_i`, `gamma_{ij}`) verifying the global Cartesian `SO(3)` linearized Ricci identities on `W_1`: null-null identities (`Id 1`, `Id 2`), null-angular identities (`Id 5`, `Id 5'`), cross-null and sphere-trace identities, decoupled shift identity `C_i`, Spin-2 divergence identity, factored axial curl damped wave (`Id 3` for `Psi_curl = (1 + s) Phat`), and polar divergence transport + damped wave (`Id 4` for `Q_pol`).
- [Lean] `LinearizedDoubleNullIdentities`: `sectorShift` and `sectorGamma` certificates compiled; scalar-sector heartbeat refactoring and final 8 tangential congruence/commutator proof adjustments queued for build verification.
- [argument] Non-perturbative incoming-cone vanishing (`R = 0` and `d_sigma R = 0` on `s = -1` for `R = g - (eta + eps * fgVDNLinearWave)`), outgoing shift boundary vanishing (`b_R(+-1) = 0`), incoming Hardy division by `1 + s` + Spin-2 Bochner + outgoing-free weighted Poincare (`int_{-1}^1 f^2 ds <= 4 int_{-1}^1 ((1 - s) f')^2 ds` for `f(-1) = 0`) closing `||R||_{L^2(W_1)} <= C (C_0 |eps|)^2`, and 3D orthonormal Monge-patch `L^2(W_1)`-`C^7(W_1)` interpolation (`|eps|^{27/17} << |eps|^{3/2}`).

## Concrete Next Steps
1. Finish compiling and verifying `LinearizedDoubleNullIdentities` with zero warnings.
2. Formalize `IncomingConeVanishing` (non-perturbative `R(-1) = 0`, `d R(-1) = 0`, `b_R(+1) = 0`, and `BoundedCkWithinOnUnitSlice` quadratic remainder bounds on `q_vv` and `DRic(R)`).
3. Formalize `DoubleNullPersistence` (`w1_hardy_incoming`, `w1_weighted_poincare_outgoing`, full 3+1D `L^2(W_1)` persistence cascade, 3D Monge-patch `C^2` interpolation, and main theorem `shlapentokhRothman_question1_negative`).
4. Remove unused legacy 1D declarations, align documentation, pass all verification gates, and submit Ready PR.
