# Weak Cosmic Censorship Conjecture (4D Vacuum)

Status: open

## Target
Advance the 4D vacuum Weak Cosmic Censorship Conjecture: completeness of future null infinity for generic smooth, asymptotically flat vacuum initial data on R^3 (Christodoulou formulation, arXiv:2101.02687; Shlapentokh-Rothman 2025 survey, doi:10.5802/crmeca.284).

## Central gap
1. **External-literature and model-fidelity bar:** Any qualifying submission must establish a theorem with full 4D vacuum spacetime or full perturbed PDE fidelity (no unperturbed round-sphere proxies) that advances a published open problem, conjecture, or best-known theorem:
   - **(A) Instability / censoring of 4D vacuum naked singularities:** Nonlinear (or rigorous mode/ode-pde) instability or anisotropic apparent-horizon censoring of the Rodnianski-Shlapentokh-Rothman twisted self-similar 4D vacuum naked singularities (*Ann. of Math.* 198(1) (2023), arXiv:1912.08478; Shlapentokh-Rothman arXiv:2204.09891) — the open 4D vacuum counterpart of An (*Ann. of Math.* 201(3) (2025), arXiv:2401.02003) and An-Wu (arXiv:2609.04723) for Einstein-scalar field.
   - **(B) Exterior completeness beyond trapped-surface formation:** Controlling future null infinity completeness without spherical or near-Kerr symmetry (for instance, removing the WCCC hypothesis in multi-black-hole vacuum Cauchy data constructions such as Shen-Wan arXiv:2506.16117).
   - **(C) Full perturbed quasilinear MOTS / dynamical horizon PDEs:** Proving existence and sharp geometric control for the actual spacetime MOTS operator `Delta_gamma phi + 1 - (1/2) f e^phi + F(phi) = 0` (An-Han arXiv:2010.12524 eq. (3.1); An-He arXiv:2505.11399) or KLR deformed null-cone expansion (arXiv:1302.5951 Prop. 3 eq. (30)) retaining metric perturbation `gamma`, nonlinear error `F(phi)` / `O_R(delta_0)` with uniform `C^2` control, and cone-domain inclusion `r_* + C delta_0 < R < 1`.
2. **Formalization infrastructure gap:** Mathlib 4.35 currently has no 3+1 Lorentzian double-null vacuum Bianchi-null-structure PDE evolution, no 2D quasilinear elliptic Leray-Schauder / Miranda-Talenti existence package on `(S^2, gamma)`, and no vacuum characteristic gluing library.

## Ruled out
- **Unperturbed round-sphere elliptic proxy route (PR #541, closed at `03e3eb527b56`):** Proving sharp single-cap barriers (`3 / sin^2(eps/2)`), conditional multi-valley comparison bounds, or prescribed-expansion Hawking-compactness dichotomies solely for `Delta_{S^2} phi + 1 < (or =) (1/2) M_0 e^phi` fails both model fidelity (omits metric perturbation `gamma`, error terms `F(phi)` / `O_R(delta_0)`, cone-domain inclusion `R <= r_cone`, and MOTS solution existence, while shrinking boundary-layer width blows up `||R||_{C^2}` in `O_R(delta_0)`) and significance (optimizes an unposed proof-barrier exponent rather than an external spacetime problem; ProofAtlas tasks are not published external problems). Also note for precision: An (2025) eq. (9.12) uses `tau + 2` with `tau > 2.2` (not `4 + delta`), An-Han eq. (7.12) takes the infimum on the valley exterior `S^2 \ U_j B_{p_j}(r_0)` (not all of `S^2`), and `klrRadiusOp` normalization must match `r_cone` consistently. Do not resubmit proxy variants.

## Reusable infrastructure
- Preserved on `fork/weak-cosmic-censorship` (`03e3eb527b56`, CI green) and noted by review as reusable if paired with a qualifying external theorem: pole-free `UnitSphere2` Laplace-Beltrami and comparison principles (`SphereLaplaceBeltramiAndNullDeformation.lean`), polar reduction (`PolarReductionAndKLRDeformation.lean`), and Archimedes cylindrical symmetrization / 1D Pohozaev machinery (`CylindricalSymmetrizationAndPohozaev.lean`).

## Next
Assess feasibility of formalizing a full-fidelity theorem (either full perturbed MOTS existence/geometry retaining `(gamma, F(phi))` or a rigorous instability/obstruction mechanism for twisted self-similar 4D vacuum solutions in arXiv:1912.08478 / arXiv:2204.09891) before starting any new code branch or PR.

## Branch / PR
Branch `fork/weak-cosmic-censorship` (`03e3eb527b56`); PR #541 (`CLOSED` by multi-vendor review; no open PR).
