# Chern's Second Gap Conjecture: Harmonic Fourth-Order Projection & 4D Cayley–Hamilton Pinching Records $S > \frac{18}{11}n$ ($S > \frac{200}{27}$ at $n = 4$)

`TruthMines.Results.ChernMinimalHypersurfaceSecondGap` is a pure-kernel Lean 4 formalization establishing new second pinching bounds across every dimension $n \ge 4$:

- **$n = 4$**: $S > \frac{50}{27} n = \frac{200}{27} \approx 7.40741$ ($1.85185\dots\,n$, closing $>85.18\%$ of the second-gap interval length $2n - n = 4$ on $[4, 8]$),
- **$4 \le n \le 5$**: $S > \frac{25}{14} n \approx 1.78571\,n$ ($S > \frac{125}{14} \approx 8.92857$ at $n = 5$),
- **$4 \le n \le 6$**: $S > \frac{7}{4} n = 1.75000\,n$ (extending $\frac{7}{4}$ from $n = 4$ up to $n \le 6$),
- **$4 \le n \le 7$**: $S > \frac{40}{23} n \approx 1.73913\,n$,
- **$4 \le n \le 8$**: $S > \frac{12}{7} n \approx 1.71429\,n$ (extending $\frac{12}{7}$ from $n \le 5$ up to $n \le 8$),
- **$4 \le n \le 10$**: $S > \frac{17}{10} n = 1.70000\,n$ (extending $\frac{17}{10}$ from $n \le 7$ up to $n \le 10$),
- **$4 \le n \le 20$**: $S > \frac{5}{3} n \approx 1.66667\,n$ (extending $\frac{5}{3}$ from $n \le 14$ up to $n \le 20$),
- **All $n \ge 4$ uniformly**: $S > \frac{18}{11} n \approx 1.63636\,n$,

proved over both the weakened principal-frame 4-jet models (`CompleteCSCMinimalHypersurfaceModel`, `CompactCSCMinimalHypersurfaceModel`, with `simons_laplacian` derived as a theorem) and the **general-orthonormal-frame 5-jet models** (`GaussCodazziCompleteModel`, `GaussCodazziCompactModel`, assuming **no** principal-frame diagonalization and **no** pre-packaged Simons or Peng–Terng identities). Because Mathlib (`v4.35.0`) does not yet formalize Riemannian isometric immersions into spheres or the PDE Omori–Yau maximum principle on complete Riemannian manifolds, the differential-geometric input is encoded explicitly at these 4-jet and 5-jet layers, verified non-vacuous at $S = 0$, $S = n$ (including an explicitly non-diagonal $(3/5, 4/5)$-rotated 4D Clifford frame with $h_{01} = 24 / 25 \ne 0$), and $S = 2n$ ($n = 3$, exact 60-arm Cartan 5-jet), and checked entirely in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard axioms only).

## Problem Context and Prior Literature

For a closed or complete minimal hypersurface $M^n \to \mathbb{S}^{n+1}(1)$ with constant squared norm $S = |h|^2$ of the second fundamental form:

- **First gap (Simons 1968; Chern–do Carmo–Kobayashi 1970)**: $0 \le S \le n \implies S \in \{0, n\}$ (realized by totally geodesic equators $\mathbb{S}^n(1)$ at $S = 0$ and Clifford minimal tori at $S = n$).
- **Chern's Second Gap Conjecture (Chern 1968; Peng–Terng 1983)**: if $S = \text{const}$ and $S > n$, then $S \ge 2n$ (attained at $S = 2n$ by Cartan's isoparametric hypersurface in $\mathbb{S}^4(1)$ for $n = 3$ and generalized isoparametric families with $g = 3$ distinct principal curvatures). Peng and Terng (*Ann. of Math. Stud.* **103**, 1983, 177–198; *Math. Ann.* **266**, 1983, 105–113) proved $S \ge 2n$ for $n = 3$; every dimension $n \ge 4$ remains open.

| Reference | Scope ($S = \text{const}, S > n$) | Second Pinching Lower Bound | Pinching Ratio $S / n$ |
| --- | --- | --- | --- |
| Simons (1968), Chern–do Carmo–Kobayashi (1970) | Closed, $n \ge 2$ | $S \ge n$ (first gap) | $1.00000$ |
| Yang–Cheng (*Math. Z.* **227**, 1998) | Closed, $n \ge 4$ | $S > \frac{4}{3} n$ | $1.33333\dots$ |
| Suh–Yang (*Commun. Contemp. Math.* **9**, 2007) | Closed, $n \ge 4$ | $S > \frac{10}{7} n$ | $1.42857\dots$ |
| Chen (`arXiv:2609.17586v1`, Sep 10, 2026) | Closed, $n \ge 4$ | $S > \frac{85}{59} n$ | $1.44067\dots$ |
| Cheng–Li–Wei (`arXiv:2610.05276v1`, Oct 4, 2026, Thm. 1.2) | Complete, $n = 4$ | $S > \frac{50000}{29609} n$ ($n = 4$) | $1.68867\dots$ |
| Cheng–Li–Wei–Yin (`arXiv:2610.05276v2`, Oct 18, 2026) | Complete, $n \ge 4$ | $S > \frac{3}{2} n$ | $1.50000$ |
| Li–Xu–Xu–Zhao (`arXiv:2611.40480v1`, Nov 30, 2026) | Complete, $n \ge 4$ | $S > \frac{8}{5} n$ | $1.60000$ |
| Truth Mines earlier milestone | General-frame 5-jet & 4-jet models, all $n \ge 4$ ($n = 4$: $\frac{7}{4} n$) | $S > \frac{13}{8} n$ | $1.62500$ |
| **This package (`second_gap_gt_18_div_11`, `gauss_codazzi_second_gap_gt_18_div_11`)** | **General-frame 5-jet & 4-jet Omori–Yau models, all $n \ge 4$** | **$S > \frac{18}{11} n$** | **$1.63636\dots$** |
| **This package (`second_gap_gt_5_div_3_of_le_20`, `gauss_codazzi_second_gap_gt_5_div_3_of_le_20`)** | **General-frame 5-jet & 4-jet Omori–Yau models, $4 \le n \le 20$** | **$S > \frac{5}{3} n$** | **$1.66666\dots$** |
| **This package (`second_gap_gt_17_div_10_of_le_10`, `gauss_codazzi_second_gap_gt_17_div_10_of_le_10`)** | **General-frame 5-jet & 4-jet Omori–Yau models, $4 \le n \le 10$** | **$S > \frac{17}{10} n$** | **$1.70000$** |
| **This package (`second_gap_gt_12_div_7_of_le_8`, `gauss_codazzi_second_gap_gt_12_div_7_of_le_8`)** | **General-frame 5-jet & 4-jet Omori–Yau models, $4 \le n \le 8$** | **$S > \frac{12}{7} n$** | **$1.71428\dots$** |
| **This package (`second_gap_gt_40_div_23_of_le_7`, `gauss_codazzi_second_gap_gt_40_div_23_of_le_7`)** | **General-frame 5-jet & 4-jet Omori–Yau models, $4 \le n \le 7$** | **$S > \frac{40}{23} n$** | **$1.73913\dots$** |
| **This package (`second_gap_gt_7_div_4_of_le_6`, `gauss_codazzi_second_gap_gt_7_div_4_of_le_6`)** | **General-frame 5-jet & 4-jet Omori–Yau models, $4 \le n \le 6$** | **$S > \frac{7}{4} n$** | **$1.75000$** |
| **This package (`second_gap_gt_25_div_14_of_le_5`, `gauss_codazzi_second_gap_gt_25_div_14_of_le_5`)** | **General-frame 5-jet & 4-jet Omori–Yau models, $4 \le n \le 5$** | **$S > \frac{25}{14} n$** | **$1.78571\dots$** |
| **This package (`second_gap_gt_50_div_27_dim_4`, `gauss_codazzi_second_gap_gt_50_div_27_dim_4`)** | **General-frame 5-jet & 4-jet Omori–Yau models, $n = 4$** | **$S > \frac{50}{27} n = \frac{200}{27}$** | **$1.85185\dots$** |

## Modeling Layer and Exact Claim-to-Lean Parity

1. **General-Orthonormal-Frame 5-Jet Geometrization (`GaussCodazziCSCMinimalJet n S`, `GaussCodazziCompactModel n S`, `GaussCodazziCompleteModel n S`)**:
   - Encodes the second fundamental form and its covariant derivatives $(h_2, h_3, h_4, h_5)$ in an **arbitrary** parallel-at-$p$ orthonormal frame—assuming **no** principal-curvature diagonalization of $h_2$ and **no** pre-packaged Simons or Peng–Terng formulas, only symmetry/Codazzi symmetry, Gauss–Ricci commutation (`ricci_comm_2`, `ricci_comm_2_deriv`, `ricci_comm_3` with `gaussCurvR h2`), vanishing trace (`minimal_trace`, `minimal_covariant_1/2/3`), and constant norm (`norm_sq`, `const_norm_1/2/3`, `const_grad_laplacian`).
   - Derives in arbitrary orthonormal frames: `simons_laplacian` ($\sum_l h_{ijll} = (n - S) h_{ij}$), `norm_h3_sq` ($|\nabla h|^2 = S(S - n)$), `simons_laplacian_deriv` ($\sum_l h_{ijllm} = (n - S) h_{ijm}$), `peng_terng_grad_orth` ($\sum_{i,j,k} h_{ijk} h_{ijkm} = 0$), and `peng_terng_fourth_norm` ($|\nabla^2 h|^2 = (S - 2n - 3)(S - n)S + 3(A - 2B)$).
   - Diagonalizes $h_2$ via `Matrix.IsHermitian.eigenvectorUnitary` (`toPrincipalJet : CSCMinimalHypersurfaceJet n S`), proves $O(n)$-invariance of $f_3, f_4$, $F_{\mu_0,\mu_1}$, $|\nabla F_{\mu_0,\mu_1}|$, and $\Delta F_{\mu_0,\mu_1}$, and reduces `GaussCodazziCompleteModel` and `GaussCodazziCompactModel` to `CompleteCSCMinimalHypersurfaceModel` and `CompactCSCMinimalHypersurfaceModel`.
   - Verified non-vacuous on `equator5Jet n` ($S = 0$), the genuinely non-diagonal $(3/5, 4/5)$-rotated 4D Clifford witness `rotatedClifford4d5Jet` (`rotatedClifford4d5Jet_not_diagonal`: $h_{01} = 24 / 25 \ne 0$, $n = 4, S = 4$), and Cartan's 3D isoparametric witness `cartan3d5Jet` ($n = 3, S = 6$, exact 60-nonzero-arm fifth-order tensor `cartanH5Int`).
2. **Weakened Principal-Frame 4-Jet Layer (`CSCMinimalHypersurfaceJet n S`)**:
   Removes `simons_laplacian` from the structure fields of `CSCMinimalHypersurfaceJet` and proves `CSCMinimalHypersurfaceJet.simons_laplacian` directly from `ricci_comm`, Codazzi symmetry, `minimal_covariant_second`, `minimal_trace`, and `norm_sq`.

## Main Mathematical Innovations

1. **Harmonic Trace-Free Symmetric Fourth-Order Projection (`tensorYVec`, `tensorYPsi`, `thetaPsi_spec`, `fourth_order_contractions_YPsi`, `harmonic_fourth_order_cauchy_schwarz`)**:
   Projects the totally symmetrized covariant Hessian $u_{4,ijkl} = \frac{1}{4}(h_{ijkl} + h_{ijlk} + h_{iklj} + h_{jkli})$ and the symmetrized algebraic model tensors $\mathrm{Sym}(X)$ and $\mathrm{Sym}(Z)_0$ orthogonally onto the harmonic complement of the three pairwise orthogonal semi-trivial 4-tensors $\{I_4, Y(\lambda), Y(\psi_\mu)\}$, where $Y(v)_{ijkl} = \frac{S}{3}(v_i \delta_{ij}\delta_{kl} + \delta_{ij} v_k \delta_{kl} + v_i \delta_{ik}\delta_{jl} + \delta_{ik} v_j \delta_{jl} + v_i \delta_{il}\delta_{kj} + \delta_{il} v_k \delta_{kj})$ satisfies $\|Y(v)\|^2 = \frac{2(n + 4)}{3} S^2 |v|^2$ for every trace-free vector $v$. Because Simons' identity and minimal trace-freeness give the partial trace $\sum_{k=1}^n (u_4)_{iikk} = \frac{n - S}{2}\lambda_i$ (equivalently $\mathrm{tr}_{34}(u_4)_{ij} = \frac{n - S}{2} h_{ij}$, `sum_u4_diag`), we have $\langle u_4, Y(\lambda)\rangle = -(S - n) S^2 = -t S^3$ (`fourth_order_contractions_XZY`) and $\langle u_4, Y(\psi_\mu)\rangle = 0$ at critical points (`fourth_order_contractions_YPsi`), yielding closed $O(1/(n+4))$ harmonic improvements across every fourth-order contraction:
   - subtracting the exact $Y(\lambda)$-projection energy $\frac{\langle u_4, Y(\lambda)\rangle^2}{\|Y(\lambda)\|^2} = \frac{3}{2(n + 4)}(S - n)^2 S = \frac{3}{2(n + 4)} t^2 S^3$ from $\|u_4\|^2$ (`sum_u4_sq_eq`), reducing the constant Bochner slope from $2 + \frac{3}{2n}$ (and the previous suboptimal weight's $2 + \frac{3}{8n} + \frac{3}{2n^2}$) to the exact harmonic value $2 + \frac{3}{2n} - \frac{3}{2(n+4)} = 2 + \frac{6}{n(n+4)}$ (`c0Q_harm_monotone_in_t`),
   - sharpening $\|\mathrm{Sym}(X)_{\mathrm{harm}}\|^2$ by the factor $\tau_n = \frac{n}{n + 4}$ (up to the explicit $Y(\psi_\mu)$ term), reducing $s_x$ from $\frac{2}{3} + \frac{8}{3}(x + \frac{a_{\mathrm{eff}}^2 + w_{\mathrm{jac}}}{S^3})$ to $\frac{2}{3} + \frac{8}{3}\tau_n(x + \frac{a_{\mathrm{eff}}^2 + w_{\mathrm{jac}}}{S^3}) + \frac{8}{3}(1 - \tau_n)(\mu - 1)^2 s \theta$ and unlocking larger $u > 0$ multipliers in low and medium dimensions,
   - tightening $d_{z,\mathrm{harm}}$ from $\frac{2 - n/(n+2) + 2(x + s)}{3}$ to $\frac{2 - n/(n+2) + 2\tau_n(x + s) + 2(1 - \tau_n)x\theta}{3}$.
2. **Closed 4D Cayley–Hamilton Identities and Hankel Moment Discriminant (`sum_lam_pow_five_dim4`, `sum_lam_pow_six_dim4`, `x_mul_uTilde_eq_dim4`, `hankel_discriminant_dim4`)**:
   For $n = 4$ with $\sum_{i=1}^4 \lambda_i = 0$ and $\sum_{i=1}^4 \lambda_i^2 = S$, the characteristic polynomial $P(\lambda) = \lambda^4 - \frac{S}{2}\lambda^2 - \frac{f_3}{3}\lambda + e_4$ expresses $e_4 = \frac{S^2 - 2 f_4}{8}$, $f_5 = \frac{5}{6} S f_3$, and $f_6 = \frac{3}{4} S f_4 - \frac{1}{8} S^3 + \frac{1}{3} f_3^2$ purely in terms of $(S, f_3, f_4)$. Consequently:
   - the normally free degree-5 moment $\tilde{u}$ is **algebraically pinned** to $(s, x)$ whenever $x > 0$ via $x \tilde{u} = \sqrt{s}\left(\frac{1}{3} - s - \frac{3}{2} x\right)$ (`x_mul_uTilde_eq_dim4`), collapsing the 3D $(s, x, \tilde{u})$ search space to a 2D surface in $(s, x)$, and
   - positive-semidefiniteness of the $3 \times 3$ Hankel moment matrix forces the sharp 4D discriminant envelope $s\left(\frac{1}{3} - s - \frac{3}{2}x\right)^2 \le x^2\left(\frac{1}{4} - x - \frac{3}{4}s\right)$ (`hankel_discriminant_dim4`), pruning infeasible $(s, x)$ strips and pushing the 4D second pinching threshold to $t_* = \frac{23}{50}$ ($S > \frac{50}{27} n = \frac{200}{27} \approx 7.40741$).
3. **Trace-Free Fourth-Order Identity Tensor & Zero-Sum Cubic-Deviation Skewness (`symTensorZ0`, `sq_sum_cube_le_of_sum_zero`, `wJac_div_cube_cubic_bound`)**:
   Combines orthogonal removal of $(I_4)_{ijkl} = \frac{1}{3}(\delta_{ij}\delta_{kl} + \delta_{ik}\delta_{jl} + \delta_{il}\delta_{jk})$ with the sharp rank-$(n-2)$ projector skewness bound $(\sum_i a_i^3)^2 \le \frac{(n-2)^2}{n(n-1)}(\sum_i a_i^2)^3$ to enclose $w_{\mathrm{jac}} / S^3$ at $O(x + x^{3/2})$ near $x \to 0^+$, reaching $t_* = \frac{7}{18}$ ($S > \frac{18}{11} n$) uniformly across all $n \ge 4$.

## Module Guide and Key Declarations

| File | Key Declarations | Role |
| --- | --- | --- |
| `PrincipalFrameAlgebraAndQuarticProjection.lean` | `sq_sum_cube_le_of_sum_zero`, `CSCMinimalHypersurfaceJet`, `CSCMinimalHypersurfaceJet.simons_laplacian`, `cubic_deviation_master_bound`, `sx_cubic_deviation_bound`, `wJac_div_cube_cubic_bound`, `coupled_phiStarMuSq_bound` | Derived Simons identity, sharp zero-sum cubic skewness inequality, cubic-deviation bounds on `wJac` and `sx`, and coupled Jacobi–projection algebra |
| `CovariantDerivativeAndSymmetrizedHessianBounds.lean` | `tensorI4`, `symTensorZ0`, `fourth_order_contractions_tensorI4`, `symmetrized_fourth_order_cauchy_schwarz`, `c0Q_sym_monotone_in_t`, `master_symmetrized_quartic_bochner_simons_bound` | Trace-free fourth-order symmetric tensor `symTensorZ0`, tightened `dz` Cauchy–Schwarz projection, and baseline symmetrized Bochner–Simons inequality |
| `QuarticOmoriYauCascadeEngine.lean` | `CompactCSCMinimalHypersurfaceModel`, `CompleteCSCMinimalHypersurfaceModel`, `BandSpec`, `Frac`, `StepCert`, `checkCascade_sound` | Complete/compact Omori–Yau models, exact rational interval arithmetic primitives (`Frac`, `BandSpec`, `StepCert`), and baseline cascade infrastructure |
| `HarmonicFourthOrderAndCayleyHamilton.lean` | `sum_lam_pow_five_dim4`, `sum_lam_pow_six_dim4`, `x_mul_uTilde_eq_dim4`, `hankel_discriminant_dim4`, `tensorYPsi`, `fourth_order_contractions_YPsi`, `harmonic_fourth_order_cauchy_schwarz`, `master_harmonic_quartic_bochner_simons_bound`, `checkHarmonicCascade`, `checkHarmonicCascade_sound` | 4D Cayley–Hamilton & Hankel discriminant identities, harmonic fourth-order projection `tensorYPsi`, `t`-monotone harmonic Bochner–Simons master bound, and pure-kernel harmonic rational cascade verifier |
| `FastHarmonicPinchingChecker.lean` | `evalF`, `fastCheckHarmonicSStripSegment`, `fastCheckHarmonicSStripSegment_eq`, `fastCheckHarmonicSStripSegment_to_chain` | Observationally identical call-by-value strip-segment evaluator eliminating kernel zeta-expansion duplication during `decide` |
| `GaussCodazziGeneralFrame5Jet.lean` | `GaussCodazziCSCMinimalJet`, `simons_laplacian`, `norm_h3_sq`, `simons_laplacian_deriv`, `peng_terng_grad_orth`, `peng_terng_fourth_norm`, `toPrincipalJet`, `GaussCodazziCompactModel`, `GaussCodazziCompleteModel`, `rotatedClifford4d5Jet_not_diagonal`, `cartan3d5Jet` | General-orthonormal-frame 5-jet geometrization, pure-kernel derivation of Simons and Peng–Terng formulas, spectral frame diagonalization, and non-diagonal/Cartan 5-jet witnesses |
| `LowDimensionPinchingCertificates.lean` | `steps2350N4`, `steps1125N5`, `steps37HarmN6`, `steps1740N7` (and `*_valid`) | Pure-kernel `decide` harmonic certificates for `n = 4` (`t_* = 23 / 50`), `n = 5` (`11 / 25`), `n = 6` (`3 / 7`), and `n = 7` (`17 / 40`) |
| `MediumDimensionPinchingCertificates*.lean` (`8To13`, `14To18`, `19To20`, `19To28`, `29To50`) | `steps512N8`, `steps717N9`, `steps717N10`, `steps25HarmN11To13`, `steps25HarmN14To16`, `steps25HarmN17To18`, `steps25HarmN19To20`, `steps718N21To28`, `steps718N29To50` (and `*_valid`) | Partitioned pure-kernel `decide` harmonic certificates for `8 ≤ n ≤ 50` (`t_* ∈ {5/12, 7/17, 2/5, 7/18}`) |
| `LowAndMediumDimensionPinchingCertificates.lean` | `steps718N51To80`, `steps718N51To80_valid` | Re-exports `4 ≤ n ≤ 50` certificates and certifies `51 ≤ n ≤ 80` (`t_* = 7 / 18`) |
| `HighDimensionPinchingCertificates*.lean` (`81To140A`, `81To140`, `141To300A`–`C`, `141To300`) & `AsymptoticPinchingCertificates301Inf*.lean` (`A`–`F`) | `steps718N81To140`, `steps718N141To300` (and `*_valid`), asymptotic ray step segments | Partitioned pure-kernel `decide` harmonic certificates at `t_* = 7 / 18` for `81 ≤ n ≤ 300` and `n ≥ 301` |
| `HighAndAsymptoticDimensionPinchingCertificates.lean` | `steps718N301Inf`, `steps718N301Inf_valid` | Re-exports `81 ≤ n ≤ 300` certificates and completes the infinite asymptotic ray `n ≥ 301` (`t_* = 7 / 18`) |
| `QuarticOmoriYauCascadeAndSecondGap.lean` | `second_gap_gt_50_div_27_dim_4`, `second_gap_gt_25_div_14_of_le_5`, `second_gap_gt_7_div_4_of_le_6`, `second_gap_gt_40_div_23_of_le_7`, `second_gap_gt_12_div_7_of_le_8`, `second_gap_gt_17_div_10_of_le_10`, `second_gap_gt_5_div_3_of_le_20`, `second_gap_gt_18_div_11`, `gauss_codazzi_second_gap_gt_18_div_11`, `gauss_codazzi_second_gap_gt_50_div_27_dim_4` | Headline second pinching and dichotomy theorems across both principal-frame 4-jet and general-orthonormal-frame 5-jet models, plus backward-compatible corollaries |
| `Statement/Models.lean` | `CSCMinimalHypersurfaceJet`, `GaussCodazziCSCMinimalJet`, `CompleteCSCMinimalHypersurfaceModel`, `CompactCSCMinimalHypersurfaceModel`, `GaussCodazziCompleteModel`, `GaussCodazziCompactModel` | Pure-definition 4-jet and 5-jet model vocabulary imported by `Statement.lean` |
| `Statement.lean` | `Claim.chernSecondGapGt18Div11AllDim_proved`, ..., `Claim.chernCompactSecondGapGt5Div3LowDim_proved` (28 claims) | Canonical `TruthMines/Results/` specification of all 28 settled pinching bounds |
| `Solution.lean` | `chernSecondGapGt18Div11AllDim_proved`, ..., `chernCompactSecondGapGt5Div3LowDim_proved` (28 theorems) | Exact 1-to-1 proofs of every `Claim.*` declaration from `QuarticOmoriYauCascadeAndSecondGap` |
| `Questions.lean` | `ChernFullSecondGapConjecture`, `ChernCompactFullSecondGapConjecture`, `ChernGaussCodazziFullSecondGapConjecture` | Open full Chern second gap conjectures (`S > n ⟹ 2 n ≤ S` for `n ≥ 4`) |

## Pure-Kernel Certificate Format and Verification

Each `*PinchingCertificates*.lean` module encodes an explicit `List StepCert` sublevel cascade for its dimension band (`makeHarmonicIntervalBand nLo nHi rhoLb isDim4Exact` or `makeHarmonicRayBand 301`): every `StepCert` specifies rational potential weights `(μ₀, μ₁)` and a contiguous partition of `s ∈ [0, 1]` into `SStripCert` intervals `[sa, sb]`, each further partitioned into contiguous `x`-boxes carrying bounded-denominator rational Cauchy–Schwarz and tangent multipliers `(μ, ν, u, v̂, k̂, z₀, w_D, R_{\mathrm{ub}})`. Lean's kernel checks every strip segment directly via `by decide` on `fastCheckHarmonicSStripSegment` (proved observationally identical to `checkHarmonicSStripSegment` in `FastHarmonicPinchingChecker.lean`), and `checkHarmonicCascade_sound` converts boolean acceptance into the real analytic pinching inequality with zero external solvers or `native_decide`.

From the repository root:

```bash
lake build TruthMines.Results.ChernMinimalHypersurfaceSecondGap.Solution TruthMines.Results.ChernMinimalHypersurfaceSecondGap.Questions
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/ChernMinimalHypersurfaceSecondGap/*.lean TruthMines/Results/ChernMinimalHypersurfaceSecondGap/Statement/*.lean
python3 -E -B -O tools/check_submission.py --diff upstream/main --run-verifiers --verifier-timeout 60
```
