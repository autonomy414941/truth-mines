# Chern's Second Gap Conjecture: Cubic-Deviation Trace-Free Quartic Pinching $S > \frac{13}{8}n$ ($S > 7$ at $n = 4$) and General-Frame 5-Jet Geometrization

`TruthMines.ChernMinimalHypersurfaceSecondGap` is a pure-kernel Lean 4 formalization establishing new second pinching bounds—$S > \frac{13}{8} n = 1.62500\,n$ across **all dimensions $n \ge 4$**, $S > \frac{5}{3} n \approx 1.66667\,n$ for **$4 \le n \le 14$**, $S > \frac{17}{10} n = 1.70000\,n$ for **$4 \le n \le 7$**, $S > \frac{12}{7} n \approx 1.71429\,n$ for **$4 \le n \le 5$**, and $S > \frac{7}{4} n = 7$ ($1.75000\,n$) for **$n = 4$**—together with a **general-orthonormal-frame 5-jet geometrization** (`GaussCodazziCSCMinimalJet`, `GaussCodazziCompactModel`, `GaussCodazziCompleteModel`) that eliminates both the principal-frame assumption and all pre-packaged Simons and Peng–Terng identities. Because Mathlib (`v4.35.0`) does not yet formalize Riemannian isometric immersions into spheres or the PDE Omori–Yau maximum principle on complete Riemannian manifolds, the differential-geometric input is encoded explicitly at both the weakened principal-frame 4-jet layer (`CSCMinimalHypersurfaceJet`, with `simons_laplacian` removed as a structure field and derived as a theorem) and the arbitrary-orthonormal-frame Gauss–Codazzi–Ricci 5-jet layer (`GaussCodazziCSCMinimalJet`), verified non-vacuous at $S = 0$, $S = n$ (including an explicitly non-diagonal $(3/5, 4/5)$-rotated 4D Clifford frame with $h_{01} = 24 / 25 \ne 0$), and $S = 2n$ ($n = 3$, exact 60-arm Cartan 5-jet), and checked entirely in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard axioms only).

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
| Truth Mines PR #274 (baseline) | 4-jet + Omori–Yau model, all $n \ge 4$ ($4 \le n \le 8$: $\frac{5}{3}n$) | $S > \frac{21}{13} n$ | $1.61538\dots$ |
| **This package (`second_gap_gt_13_div_8`, `gauss_codazzi_second_gap_gt_13_div_8`)** | **General-frame 5-jet & 4-jet Omori–Yau models, all $n \ge 4$** | **$S > \frac{13}{8} n$** | **$1.62500$** |
| **This package (`second_gap_gt_5_div_3_of_le_14`, `gauss_codazzi_second_gap_gt_5_div_3_of_le_14`)** | **General-frame 5-jet & 4-jet Omori–Yau models, $4 \le n \le 14$** | **$S > \frac{5}{3} n$** | **$1.66666\dots$** |
| **This package (`second_gap_gt_17_div_10_of_le_7`, `gauss_codazzi_second_gap_gt_17_div_10_of_le_7`)** | **General-frame 5-jet & 4-jet Omori–Yau models, $4 \le n \le 7$** | **$S > \frac{17}{10} n$** | **$1.70000$** |
| **This package (`second_gap_gt_12_div_7_of_le_5`, `gauss_codazzi_second_gap_gt_12_div_7_of_le_5`)** | **General-frame 5-jet & 4-jet Omori–Yau models, $4 \le n \le 5$** | **$S > \frac{12}{7} n$** | **$1.71428\dots$** |
| **This package (`second_gap_gt_7_div_4_dim_4`, `gauss_codazzi_second_gap_gt_7_div_4_dim_4`)** | **General-frame 5-jet & 4-jet Omori–Yau models, $n = 4$** | **$S > \frac{7}{4} n = 7$** | **$1.75000$** |

## Modeling Layer and Exact Claim-to-Lean Parity

1. **General-Orthonormal-Frame 5-Jet Geometrization (`GaussCodazziCSCMinimalJet n S`, `GaussCodazziCompactModel n S`, `GaussCodazziCompleteModel n S`)**:
   - Encodes the second fundamental form and its covariant derivatives $(h_2, h_3, h_4, h_5)$ in an **arbitrary** parallel-at-$p$ orthonormal frame—assuming **no** principal-curvature diagonalization of $h_2$ and **no** pre-packaged Simons or Peng–Terng formulas, only symmetry/Codazzi symmetry, Gauss–Ricci commutation (`ricci_comm_2`, `ricci_comm_2_deriv`, `ricci_comm_3` with `gaussCurvR h2`), vanishing trace (`minimal_trace`, `minimal_covariant_1/2/3`), and constant norm (`norm_sq`, `const_norm_1/2/3`, `const_grad_laplacian`).
   - Derives in arbitrary orthonormal frames: `simons_laplacian` ($\sum_l h_{ijll} = (n - S) h_{ij}$), `norm_h3_sq` ($|\nabla h|^2 = S(S - n)$), `simons_laplacian_deriv` ($\sum_l h_{ijllm} = (n - S) h_{ijm}$), `peng_terng_grad_orth` ($\sum_{i,j,k} h_{ijk} h_{ijkm} = 0$), and `peng_terng_fourth_norm` ($|\nabla^2 h|^2 = (S - 2n - 3)(S - n)S + 3(A - 2B)$).
   - Diagonalizes $h_2$ via `Matrix.IsHermitian.eigenvectorUnitary` (`toPrincipalJet : CSCMinimalHypersurfaceJet n S`), proves $O(n)$-invariance of $f_3, f_4$, $F_{\mu_0,\mu_1}$, $|\nabla F_{\mu_0,\mu_1}|$, and $\Delta F_{\mu_0,\mu_1}$, and reduces `GaussCodazziCompleteModel` and `GaussCodazziCompactModel` to `CompleteCSCMinimalHypersurfaceModel` and `CompactCSCMinimalHypersurfaceModel`.
   - Verified non-vacuous on `equator5Jet n` ($S = 0$), the genuinely non-diagonal $(3/5, 4/5)$-rotated 4D Clifford witness `rotatedClifford4d5Jet` (`rotatedClifford4d5Jet_not_diagonal`: $h_{01} = 24 / 25 \ne 0$, $n = 4, S = 4$), and Cartan's 3D isoparametric witness `cartan3d5Jet` ($n = 3, S = 6$, exact 60-nonzero-arm fifth-order tensor `cartanH5Int`).
2. **Weakened Principal-Frame 4-Jet Layer (`CSCMinimalHypersurfaceJet n S`)**:
   Removes `simons_laplacian` from the structure fields of `CSCMinimalHypersurfaceJet` and proves `CSCMinimalHypersurfaceJet.simons_laplacian` directly from `ricci_comm`, Codazzi symmetry, `minimal_covariant_second`, `minimal_trace`, and `norm_sq`.

## Main Mathematical Innovations

1. **Trace-Free Totally Symmetric Fourth-Order Projection (`tensorI4`, `symTensorZ0`, `fourth_order_contractions_tensorI4`)**:
   Replaces $\mathrm{Sym}(Z)_{ijkl}$ in the totally symmetrized fourth-order Cauchy–Schwarz projection by its trace-free projection $\mathrm{Sym}(Z)_0 = \mathrm{Sym}(Z) - \frac{2 S}{n(n+2)} I_4$, where $(I_4)_{ijkl} = \frac{1}{3}(\delta_{ij}\delta_{kl} + \delta_{ik}\delta_{jl} + \delta_{il}\delta_{jk})$ has $\|I_4\|^2 = \frac{n(n+2)}{3}$ and is proved strictly orthogonal to $u_4$, $\mathrm{Sym}(X)$, $Y$, and $V(b)$ (`fourth_order_contractions_tensorI4`). This preserves every pairing while sharpening $d_z$ from $\frac{1 + 2(1/n + x + s)}{3}$ to $\frac{2 - n/(n+2) + 2(x + s)}{3}$—yielding a large positive gain in low dimensions (for $n = 4$, $2 - \frac{4}{6} = \frac{4}{3}$ vs. $1 + \frac{2}{4} = \frac{3}{2}$) and preserving $t$-monotonicity (`c0Q_sym_monotone_in_t`).
2. **Zero-Sum Cubic-Deviation Skewness Envelope (`sq_sum_cube_le_of_sum_zero`, `cubic_deviation_master_bound`, `sx_cubic_deviation_bound`, `wJac_div_cube_cubic_bound`)**:
   Proves the sharp zero-sum cubic skewness inequality $(\sum_{i=1}^n a_i^3)^2 \le \frac{(n-2)^2}{n(n-1)} (\sum_{i=1}^n a_i^2)^3$ for $\sum_i a_i = 0$ via rank-$(n-2)$ projector-trace Cauchy–Schwarz on $a_i = \lambda_i^2 - \frac{S}{n} - \frac{f_3}{S}\lambda_i$, together with the exact identity $\sum_i \lambda_i^2 a_i^2 = \sum_i a_i^3 + \frac{S}{n} f_{\mathrm{Dev}} + \frac{f_3}{S} a_{\mathrm{eff}}$. This yields a dimension-adaptive upper envelope $w_{\mathrm{jac}} / S^3 \le (\frac{1}{n} - x) + \frac{s}{4} + \frac{n-2}{\sqrt{n(n-1)}} x^{3/2} - (\tilde{u} - (\frac{1}{2} + \frac{1}{n-2})\sqrt{s})^2$ that scales as $O(x + x^{3/2})$ near $x \to 0^+$ (versus the $O(1)$ Jacobi ceiling $\frac{1}{2}(1 - \frac{2}{n})$), simultaneously tightening $|\varphi_{*,\mu}|^2$ and $\|\mathrm{Sym}(X)\|^2$ to reach $t_* = \frac{5}{13}$ ($S > \frac{13}{8}n$) across all $n \ge 4$ and $t_* = \frac{3}{7}$ ($S > 7$) at $n = 4$.

## Module Guide and Key Declarations

| File | Key Declarations | Role |
| --- | --- | --- |
| `PrincipalFrameAlgebraAndQuarticProjection.lean` | `sq_sum_cube_le_of_sum_zero`, `CSCMinimalHypersurfaceJet`, `CSCMinimalHypersurfaceJet.simons_laplacian`, `cubic_deviation_master_bound`, `sx_cubic_deviation_bound`, `wJac_div_cube_cubic_bound`, `coupled_phiStarMuSq_bound` | Derived Simons identity, sharp zero-sum cubic skewness inequality, cubic-deviation bounds on `wJac` and `sx`, and coupled Jacobi–projection algebra |
| `CovariantDerivativeAndSymmetrizedHessianBounds.lean` | `tensorI4`, `symTensorZ0`, `fourth_order_contractions_tensorI4`, `symmetrized_fourth_order_cauchy_schwarz`, `c0Q_sym_monotone_in_t`, `master_symmetrized_quartic_bochner_simons_bound` | Trace-free fourth-order symmetric tensor `symTensorZ0`, tightened `dz` Cauchy–Schwarz projection, and `t`-monotone master quartic Bochner–Simons inequality |
| `QuarticOmoriYauCascadeEngine.lean` | `CompactCSCMinimalHypersurfaceModel`, `CompleteCSCMinimalHypersurfaceModel`, `wCubHiFrac_sound`, `sxCubHiFrac_sound`, `makeIntervalBand`, `checkCascade`, `checkCascade_sound` | Complete/compact Omori–Yau models, pure-`ℤ` rational `(s, x, ũ)` cascade checker with cubic-deviation and trace-free `dz` enclosures, and real-analytic soundness |
| `GaussCodazziGeneralFrame5Jet.lean` | `GaussCodazziCSCMinimalJet`, `simons_laplacian`, `norm_h3_sq`, `simons_laplacian_deriv`, `peng_terng_grad_orth`, `peng_terng_fourth_norm`, `toPrincipalJet`, `GaussCodazziCompactModel`, `GaussCodazziCompleteModel`, `rotatedClifford4d5Jet_not_diagonal`, `cartan3d5Jet` | General-orthonormal-frame 5-jet geometrization, pure-kernel derivation of Simons and Peng–Terng formulas, spectral frame diagonalization, and non-diagonal/Cartan 5-jet witnesses |
| `LowDimensionPinchingCertificates.lean` | `steps37N4`, `steps512N5`, `steps717N6`, `steps717N7` (and `*_valid`) | Pure-kernel `decide` certificates for `n = 4` (`t_* = 3 / 7`), `n = 5` (`5 / 12`), and `n ∈ {6, 7}` (`7 / 17`) |
| `MediumDimensionPinchingCertificates8To13.lean` | `steps25N8To9`, `steps25N10To11`, `steps25N12To13` (and `*_valid`) | Pure-kernel `decide` certificates at `t_* = 2 / 5` (`S > (5 / 3) n`) for `8 ≤ n ≤ 13` |
| `LowAndMediumDimensionPinchingCertificates.lean` | `steps25N14`, `steps513N15To22`, `steps513N23To36`, `steps513N37To65`, `steps513N66To130` (and `*_valid`) | Re-exports `4 ≤ n ≤ 13` certificates and certifies `n = 14` (`t_* = 2 / 5`) and `15 ≤ n ≤ 130` (`t_* = 5 / 13`) |
| `HighAndAsymptoticDimensionPinchingCertificates.lean` | `steps513N131To300`, `steps513N301Inf` (and `*_valid`) | Pure-kernel `decide` certificates at `t_* = 5 / 13` covering `131 ≤ n ≤ 300` and the infinite ray `n ≥ 301` |
| `QuarticOmoriYauCascadeAndSecondGap.lean` | `second_gap_gt_7_div_4_dim_4`, `second_gap_gt_12_div_7_of_le_5`, `second_gap_gt_17_div_10_of_le_7`, `second_gap_gt_5_div_3_of_le_14`, `second_gap_gt_13_div_8`, `gauss_codazzi_second_gap_gt_13_div_8`, `gauss_codazzi_second_gap_gt_7_div_4_dim_4`, `gauss_codazzi_pinching_dichotomy` | Headline second pinching and dichotomy theorems across both principal-frame 4-jet and general-orthonormal-frame 5-jet models |
| `Questions.lean` | `ChernSecondGapGt13Div8AllDim`, `ChernGaussCodazziSecondGapGt13Div8AllDim`, `ChernSecondGapGt5Div3Le14`, `ChernSecondGapGt17Div10Le7`, `ChernSecondGapGt7Div4Dim4`, `ChernGaussCodazziFullSecondGapConjecture` | `#frontier` / `#frontier_json` registration of all settled pinching bounds and the open full Chern second gap conjecture |

## Verification

From the repository root:

```bash
LEAN_NUM_THREADS=2 lake build TruthMines.ChernMinimalHypersurfaceSecondGap.Questions
python3 -E -B tools/verify_lean.py --compiled TruthMines/ChernMinimalHypersurfaceSecondGap/*.lean
python3 -E -B tools/check_records.py
python3 -E -B -O tools/check_submission.py TruthMines/ChernMinimalHypersurfaceSecondGap
```
