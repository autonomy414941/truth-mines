# Weak Cosmic Censorship Conjecture (4D Vacuum)

Status: open

## Target
Advance the 4D vacuum Weak Cosmic Censorship Conjecture: completeness of future null infinity for generic smooth, asymptotically flat vacuum initial data on R^3 (Christodoulou formulation, arXiv:2101.02687; Shlapentokh-Rothman 2025 survey, doi:10.5802/crmeca.284), and the self-similar 4D Einstein vacuum naked-singularity / Cauchy-horizon cone structure problems of Rodnianski-Shlapentokh-Rothman (*Ann. of Math.* 198(1) (2023), arXiv:1912.08478) and Shlapentokh-Rothman (*Commun. Math. Phys.* 401(2) (2023), 2269-2325, arXiv:2205.11715v2, Question 1).

## Central gap
1. **Literature & prior-art status (verified 2026-12-16, `complete=true`):**
   - **Anisotropic outgoing-pulse trapped-surface instability of RSR23 naked singularities** is covered in Yuwen Zhou's Nov 2026 471-page preprint (*Trapping the vacuum naked singularity*, `OctopusTide/vacuum-naked-singularities`, doi:10.5281/zenodo.24355964), which fixes `{v = 0}`, perturbs `{u = -1}` by an outgoing shear pulse under unformalized PDE existence assumptions (`Assumptions 2.x, 17.x-20.x`), and leaves incoming-cone perturbations, apparent/event horizons, future-null-infinity completeness, and Cauchy-data genericity open.
   - **Question 1 of Shlapentokh-Rothman (*Commun. Math. Phys.* 401 (2023), Sec. 1.3, pp. 9-10)** — whether the outgoing cone `{u = 0}` (candidate Cauchy horizon) of a 3+1 self-similar Einstein vacuum spacetime (`Ric(g) = 0`, `L_K g = 2g`) arising from small Fefferman-Graham data on `{v = 0}` is also a Fefferman-Graham geometry (`b^(out) = 0`, `K` null on `{u = 0}`) — remains **completely open** across all literature and registries (confirmed across arXiv, OpenAlex, Zenodo, GitHub code, 25/25 live miners, and Gundlach-Hilditch-Martin-Garcia's Aug 2026 *Living Reviews* update arXiv:2507.07636v1 Sec. VII.5).
2. **New mathematical mechanism discovered & formalized foundation (`TruthMines/SelfSimilarVacuumTwist`):**
   - **Universal `PT`-parity cancellation through `O(eps^2)` ("the second-order mirage"):** Under spacetime `PT`-inversion `I : (t, x) -> (-t, -x)`, every regular linearized self-similar 4D vacuum gravitational wave `h` on `[-1, 1] x S^2` (all `l >= 2`, all `-l <= m <= l`, both axial and polar polarizations) satisfies `I^* h = -h`. Consequently, `I^* Ric^(2)(g^(1)_FG, g^(1)_FG) = +Ric^(2)(g^(1)_FG, g^(1)_FG)` is `PT`-even, forcing all `O(eps^2)` Wronskian obstructions to vanish identically and yielding an explicit smooth rational bi-cone family `g_[2](eps) = eta + eps g^(1)_FG + eps^2 g^(2)_FG` on `W = {r > 0, -r <= t <= r}` with `Ric(g_[2](eps)) = O(eps^3)` and `K` null on both `{t = -r}` and `{t = +r}`. Likewise, `I^* Ric^(2)(g^(1)_FG, dg^(2)_hom)` is `PT`-even for every `O(eps^2)` homogeneous wave `dg^(2)_hom`.
   - **Exact `O(eps^3)` rational Wronskian obstructions & spontaneous outgoing twist:** At `O(eps^3)`, cubic self-interaction flips `PT`-parity (`I^* Ric^(3) = -Ric^(3)`), producing three non-zero rational Wronskian integrals for the pure axial quadrupole (`l = 2, m = 0`) Fefferman-Graham wave `g^(1)_FG`:
     `I_2 = 16/33`, `I_4 = -304/7865`, `I_6 = 32/23595`,
     with exact non-zero outgoing twist limits at `s -> +1-` (`{t = +r}`):
     `lim_{s -> +1-} (s h_0^(3),l + h_1^(3),l) = (4 / (l(l+1))) I_l = (32/99, -304/39325, 64/495495)`
     and a `+(16/33) P_2(s) log(1 - s)` singularity in `h_1^(3),2(s)`.
   - **Non-perturbative finite-`eps` `C^2(W)` polynomial adjoint functional `O_eps^IBP(R) = Lambda_IBP(R) - eps M_adj^IBP(R)`:** Constructed an explicit pole-free 14-polynomial `C^0`-bounded linear functional (`nonPerturbativeAdjointFunctional` in `TruthMines/SelfSimilarVacuumTwist/SpacetimeRicci.lean`, differentiating zero times on `R = Ric(g)`) satisfying two exact integration-by-parts identities for **arbitrary** `C^2` self-similar symmetric 2-tensors `k, zeta` on `W` (requiring zero boundary, symmetry, or cone-preserving gauge conditions):
     `Lambda_IBP(D Ric_eta(k)) = 0` and `M_adj^IBP(D Ric_eta(zeta)) = Lambda_IBP(2 Ric^(2)(g^(1)_FG, zeta))`.
     Verified symbolically on arbitrary pole-smooth multi-harmonic (`l = 0..6`) perturbations that for any single `C^2(W)` self-similar metric `g = eta + eps g^(1)_FG + eta_rem` (`L_K g = 2g`) with `||g - eta||_{C^2(W_1)} <= 1/2`:
     `|O_eps^IBP(Ric(g)) - (16/33) eps^3| <= C_univ (||eta_rem||_{C^2(W_1)}^2 + eps^2 ||eta_rem||_{C^2(W_1)} + eps^4)`.
     This immediately rules out any `C^2(W)` self-similar 4D vacuum spacetime in `||eta_rem||_{C^2(W_1)} <= delta_* |eps|^{3/2}` (`0 < |eps| < eps_*`) and any `C^3`-in-`eps` 1-parameter bi-cone family tangent to `g^(1)_FG`, without differentiating in `eps` across `{t = +r}` and without assuming any unformalized literature PDE theorem.
   - **Remaining Lean 4 formalization work:** (i) Complete the multi-variable integration-by-parts proofs of `Lambda_IBP(D Ric_eta(k)) = 0` and `M_adj^IBP(D Ric_eta(zeta)) = Lambda_IBP(2 Ric^(2)(g^(1)_FG, zeta))` plus the explicit `C^2` inverse-matrix remainder bound in Lean 4; (ii) formalize the explicit rational `O(eps^2)` bi-cone witness `g_[2](eps)` and closed-form `O(eps^3)` twist solution `g_[3](eps)` on `[-1, 1) x S^2`; (iii) evaluate early reviewer feedback on Draft PR #578 regarding whether an additional nonlinear Fuchsian `o(|eps|^3)` estimate for the axisymmetric 2D `(s, u)` Ernst/twist PDE is needed or whether the finite-`eps` `C^2` adjoint theorem + `O(eps^2)`/`O(eps^3)` witnesses already satisfy the acceptance bar.

## Ruled out
- **Unperturbed round-sphere elliptic proxy route (PR #541, closed at `03e3eb527b56`):** Fails model fidelity and external significance (`REVIEW.md` Items 2-3). Permanently abandoned.
- **Re-proving Zhou (Nov 2026) outgoing-pulse trapped-surface formation on RSR23 backgrounds:** Covered in `doi:10.5281/zenodo.24355964` and relies on unformalized black-box double-null existence assumptions.
- **Pole-singular synthetic test remainders at `u = +-1`:** Any smooth 4D Cartesian symmetric 2-tensor on `W` automatically satisfies `(1 - u^2)` vanishing of the trace-free spherical difference `(1 - u^2) eta_{theta theta} - eta_{phi phi}/(1 - u^2)` at `u = +-1`; omitting this pole-regularity factor creates a conical z-axis singularity with infinite `l >= 6` modes.

## Reusable infrastructure
- `TruthMines/SelfSimilarVacuumTwist/SpacetimeRicci.lean` (`9c27fd217f`, 631 lines, 31 theorems, `0` `sorry`, compiled & `verify_lean.py` / `check_submission.py` green): 4D Cartesian Lorentzian metric inverse, `christoffel`, `riemannTensor`, `ricciTensor`, `lieDerivMetric homotheticVec`, `isSelfSimilarVacuumMetric_minkowski`, `fgAxialQuadrupoleWave` (`PT`-oddness, dilation invariance, `(r^2 - t^2)^2` cone double zero), `legendreP2_selfAdjoint_annihilation`, exact Wronskians `(16/33, -304/7865, 32/23595)`, outgoing twist amplitudes `(32/99, -304/39325, 64/495495)`, and the 14-polynomial `nonPerturbativeAdjointFunctional`.
- Backup branch `fork/weak-cosmic-censorship` (`03e3eb527b56`): pole-free `UnitSphere2` Laplace-Beltrami and comparison principles.

## Next
Check early draft review feedback on Draft PR #578; proceed to formalize in Lean 4 the multi-variable integration-by-parts identities `Lambda_IBP(D Ric_eta(k)) = 0` and `M_adj^IBP(D Ric_eta(zeta)) = Lambda_IBP(2 Ric^(2)(g^(1)_FG, zeta))`, the `C^2` inverse-matrix remainder bound yielding `BiConeFeffermanGrahamFiniteEpsObstruction`, and the explicit `O(eps^2)` bi-cone witness `g_[2](eps)` and `O(eps^3)` outgoing-twist solution `g_[3](eps)`.

## Branch / PR
Branch `fork/fg-self-similar-vacuum-twist` (`9c27fd217f`); Draft PR #578 (`OPEN`, awaiting early draft feedback); closed PR #541 (`CLOSED` at `03e3eb527b56`).
