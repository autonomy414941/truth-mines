# Weak Cosmic Censorship Conjecture (4D Vacuum)

Status: open

## Target
Advance the 4D vacuum Weak Cosmic Censorship Conjecture: completeness of future null infinity for generic smooth, asymptotically flat vacuum initial data on R^3 (Christodoulou formulation, arXiv:2101.02687; Shlapentokh-Rothman 2025 survey, doi:10.5802/crmeca.284), and the self-similar 4D Einstein vacuum naked-singularity / Cauchy-horizon cone structure problems of Rodnianski-Shlapentokh-Rothman (*Ann. of Math.* 198(1) (2023), arXiv:1912.08478) and Shlapentokh-Rothman (*Commun. Math. Phys.* 401(2) (2023), 2269-2325, arXiv:2205.11715v2, Question 1).

## Central gap
1. **Literature & prior-art status (verified 2026-12-16, `complete=true`):**
   - **Anisotropic outgoing-pulse trapped-surface instability of RSR23 naked singularities** is already covered in Yuwen Zhou's Nov 2026 471-page preprint (*Trapping the vacuum naked singularity*, `OctopusTide/vacuum-naked-singularities`, doi:10.5281/zenodo.24355964), which fixes `{v = 0}`, perturbs `{u = -1}` by an outgoing shear pulse on source-in-band RSR23 backgrounds under unformalized PDE existence assumptions (`Assumptions 2.x, 17.x-20.x`), and leaves incoming-cone perturbations, apparent/event horizons, future-null-infinity completeness, and Cauchy-data genericity open.
   - **Question 1 of Shlapentokh-Rothman (*Commun. Math. Phys.* 401 (2023), Sec. 1.3, pp. 9-10)** — whether the outgoing cone `{u = 0}` (candidate Cauchy horizon) of a 3+1 self-similar Einstein vacuum spacetime (`Ric(g) = 0`, `L_K g = 2g`) arising from small Fefferman-Graham data on `{v = 0}` is also a Fefferman-Graham geometry (`b^(out) = 0`, `K` null on `{u = 0}`) — remains **completely open** across all literature and registries (confirmed across arXiv, OpenAlex, Zenodo, GitHub code, 25/25 live miners, and Gundlach-Hilditch-Martin-Garcia's Aug 2026 *Living Reviews* update arXiv:2507.07636v1 Sec. VII.5).
2. **Exact 3rd-order obstruction discovered for Question 1 (Shlapentokh-Rothman 2023) & remaining PDE bridge:**
   - **Universal `PT`-parity cancellation through `O(eps^2)`:** Under spacetime `PT`-inversion `I : (t, x) -> (-t, -x)`, every regular linearized self-similar 4D vacuum gravitational wave `h` on `[-1, 1] x S^2` (all `l >= 2`, all `-l <= m <= l`, both axial and polar polarizations) satisfies `I^* h = -h`. Consequently, `I^* Ric^(2)(g^(1), g^(1)) = +Ric^(2)(g^(1), g^(1))` is `PT`-even, forcing all `O(eps^2)` Wronskian integrals against the `PT`-odd Legendre kernels to vanish identically (`b^(out) = O(eps^3)`, `g(K, K)|_{u=0} = O(eps^6)`). Moreover, for any `O(eps^2)` homogeneous wave `dg^(2)_hom`, `I^* Ric^(2)(g^(1), dg^(2)_hom) = +Ric^(2)(g^(1), dg^(2)_hom)` is also `PT`-even, so the `O(eps^3)` Wronskian obstruction depends solely on `g^(1)` and is strictly gauge-invariant under all smooth `K`-equivariant coordinate transformations.
   - **Non-zero `O(eps^3)` rational Wronskian obstructions & spontaneous twist generation:** For pure axial quadrupole (`l = 2, m = 0`) incoming Fefferman-Graham data (`g^(1)_{03} = r (-s(s^2+1)/2) S_2(u)`, `g^(1)_{13} = r ((3s^2-1)/2) S_2(u)`, `s = t/r in [-1, 1]`, `u = cos theta`, `S_2(u) = -3u(1-u^2)`, coordinate-free Geroch twist potential `Psi_1 = (1/2) omega^(1)(K) = -(3/2) r^2 s(1-s^2)(1-u^2)^2`), exact symbolic integration of `Ric(g_0 + eps dg_1 + eps^2 dg_2 + eps^3 dg_3) = O(eps^4)` yields three non-zero gauge-invariant Wronskian obstructions:
     `I_2 = 16/33`, `I_4 = -304/7865`, `I_6 = 32/23595`.
     Solving `dg_3` smoothly from `s = -1` (`lim_{s -> -1+} (s h_0^(3),l + h_1^(3),l) = 0`) produces a `(16/33) P_2(s) log(1 - s)` singularity in `h_1^(3),2(s)`, `1/(1 - s)` blow-up in outgoing Weyl curvature `alpha_bar`, and exact non-zero outgoing twist limits at `{u = 0}` (`s -> +1-`):
     `lim_{s -> +1-} (s h_0^(3),l + h_1^(3),l) = (4 / (l(l+1))) I_l = (32/99, -304/39325, 64/495495)`.
   - **Sole remaining gap to an unconditional Lean 4 negative resolution of Question 1:** Note that `eps^3 log((1-s)^2 + eps^6)` shows a 3rd-order `log(1-s)` Taylor obstruction rules out jointly-`C^3`-in-`(eps, s)` bi-cone families immediately, whereas answering Question 1 for fixed small `eps != 0` without unproved literature PDE axioms (`REVIEW.md` Item 3) requires proving nonlinear existence and `o(|eps|^3)` remainder control up to `s -> +1-` for the 2-variable `(s, u) in (-1, 1)^2` axisymmetric self-similar Einstein/Ernst vacuum PDE (`d omega = 0`, `omega = d Psi`, `Psi = (1/2) omega(K)`).

## Ruled out
- **Unperturbed round-sphere elliptic proxy route (PR #541, closed at `03e3eb527b56`):** Fails model fidelity and external significance (`REVIEW.md` Items 2-3). Permanently abandoned.
- **Re-proving Zhou (Nov 2026) outgoing-pulse trapped-surface formation on RSR23 backgrounds:** Covered in `doi:10.5281/zenodo.24355964` and relies on unformalized black-box double-null existence assumptions that cannot be baked into Lean hypotheses under `REVIEW.md` Item 3.
- **Submitting a purely perturbative / jointly-`C^3`-in-`eps` Taylor obstruction alone as a claim on Question 1:** Without the nonlinear `o(|eps|^3)` remainder estimate at fixed small `eps > 0`, a strict `REVIEW.md` Item 3 audit would flag the gap between joint `(eps, s)` smoothness at `(0, 1)` and fixed-`eps` Fefferman-Graham regularity at `{u = 0}`.

## Reusable infrastructure
- Preserved on `fork/weak-cosmic-censorship` (`03e3eb527b56`, CI green): pole-free `UnitSphere2` Laplace-Beltrami and comparison principles, polar reduction, and Archimedes cylindrical symmetrization / 1D Pohozaev lemmas.

## Next
Derive the exact 2D `(s, u) in (-1, 1)^2` axisymmetric self-similar Ernst / Geroch twist-potential PDE system (`X = g(d_phi, d_phi)`, `Psi = (1/2) omega(K)`) and test whether a self-contained Fuchsian / weighted energy contraction on `[-1, 1)` gives `|b^(out)(eps) - eps^3 b^(3)| = o(|eps|^3)` for fixed small `eps > 0` (yielding a complete, 0-axiom negative resolution of Shlapentokh-Rothman *Commun. Math. Phys.* 2023 Question 1 in Lean 4).

## Branch / PR
Branch `fork/weak-cosmic-censorship` (`03e3eb527b56`); PR #541 (`CLOSED`; 0 open PRs; no premature PR opened).
