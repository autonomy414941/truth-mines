# Chern's Second Gap Conjecture: Quartic Omori–Yau Cascades, All-Dimensions Pinching $S > \frac{25}{16}n$, and the Level-Curve Conservation Obstruction

`TruthMines.ChernMinimalHypersurfaceSecondGap` is a pure-kernel Lean 4 formalization establishing improved second pinching bounds for complete (and closed) minimal hypersurfaces $X : M^n \to \mathbb{S}^{n+1}(1)$ with constant scalar curvature ($R = n(n-1) - S$, $S = |h|^2 = \text{const}$), together with an exact level-curve conservation obstruction explaining why no single smooth bivariate auxiliary potential $\Phi(f_4, f_3)$ can eliminate the covariant gradient-norm penalty $|D|^2$ globally while preserving positive cubic gradient weight.

## Problem Context and Prior Literature

For a closed or complete minimal hypersurface $M^n \to \mathbb{S}^{n+1}(1)$ with constant squared norm $S = |h|^2$ of the second fundamental form:

- **First gap (Simons 1968; Chern–do Carmo–Kobayashi 1970)**: $0 \le S \le n \implies S \in \{0, n\}$ (realized by totally geodesic equators $\mathbb{S}^n(1)$ at $S = 0$ and Clifford minimal tori at $S = n$).
- **Chern's Second Gap Conjecture (Chern 1968; Peng–Terng 1983)**: if $S = \text{const}$ and $S > n$, then $S \ge 2n$ (attained at $S = 2n$ by Cartan's isoparametric hypersurface in $\mathbb{S}^4(1)$ for $n = 3$ and generalized Clifford-type isoparametric families with $g = 3$). Peng and Terng (*Ann. of Math. Stud.* **103**, 1983, 177–198; *Math. Ann.* **266**, 1983, 105–113) proved $S \ge 2n$ for $n = 3$; every dimension $n \ge 4$ remains open.

| Reference | Scope ($S = \text{const}, S > n$) | Second Pinching Lower Bound ($n \ge 4$) | Pinching Ratio $S / n$ |
| --- | --- | --- | --- |
| Simons (1968), Chern–do Carmo–Kobayashi (1970) | Closed, $n \ge 2$ | $S \ge n$ (first gap) | $1.0000$ |
| Peng–Terng (1983) | Closed, $n \ge 4$ ($n = 3$: $S \ge 2n$) | $S > n + c(n)$ ($c(n) \to 0$) | $1 + o(1)$ |
| Yang–Cheng (*Math. Z.* **227**, 1998) | Closed, $n \ge 4$ | $S > \frac{4}{3} n$ | $1.3333\dots$ |
| Suh–Yang (*Commun. Contemp. Math.* **9**, 2007) | Closed, $n \ge 4$ | $S > \frac{10}{7} n$ | $1.4285\dots$ |
| Chen (`arXiv:2609.17586v1`, Sep 10, 2026) | Closed, $n \ge 4$ | $S > \frac{85}{59} n$ | $1.4406\dots$ |
| Cheng–Li–Wei–Yin (`arXiv:2610.05276v2`, Oct 18, 2026) | Complete, $n \ge 4$ | $S > \frac{3}{2} n$ | $1.5000$ |
| **This package (`second_gap_gt_25_div_16`)** | **Complete & closed, all $n \ge 4$** | **$S > \frac{25}{16} n$** | **$1.5625$** |
| **This package (`second_gap_gt_8_div_5_of_le_8`)** | **Complete & closed, $4 \le n \le 8$** | **$S > \frac{8}{5} n$** | **$1.6000$** |

## Modeling Layer and Exact Claim-to-Lean Parity

Because Mathlib (`v4.35.0`) does not yet formalize Riemannian isometric immersions $M^n \to \mathbb{S}^{n+1}(1)$ or the global Omori–Yau PDE maximum principle on complete Riemannian manifolds, this package isolates the standard differential-geometric principal-frame 4-jet equations and maximum-principle interface cleanly and explicitly in data-carrying structures, verifies their non-vacuity on concrete isoparametric models at $S = 0$, $S = n$, and $S = 2n$, and proves the entire algebraic-analytic pinching deduction and conservation obstruction in pure-kernel Lean 4 with zero `sorry`, zero `native_decide`, and zero non-standard axioms:

1. **Principal-Frame 4-Jet Structure (`CSCMinimalHypersurfaceJet n S`)**:
   Encodes at a point $p \in M^n$ in an orthonormal principal frame $\{e_1, \dots, e_n\}$ the principal curvatures `lam : Fin n → ℝ`, third-order fully symmetric Codazzi tensor `h3 : Fin n → Fin n → Fin n → ℝ` ($h_{ijk}$), and fourth-order covariant derivatives `h4 : Fin n → Fin n → Fin n → Fin n → ℝ` ($h_{ijkl}$), subject to the exact Gauss–Codazzi–Ricci–Simons–Peng–Terng identities:
   - Minimal trace $\sum_i \lambda_i = 0$ (`minimal_trace`), constant norm $\sum_i \lambda_i^2 = S$ (`norm_sq`), and trace-free first/second covariant contractions $\sum_i h_{iik} = 0$ (`minimal_covariant_first`) and $\sum_i h_{iikl} = 0$ (`minimal_covariant_second`);
   - Full Codazzi symmetry of $h_{ijk}$ (`codazzi_symm_left`, `codazzi_symm_right`), fourth-order Codazzi/base symmetries (`h4_symm_base`, `h4_symm_codazzi`), and Ricci commutation $h_{ijkl} - h_{ijlk} = (\lambda_i - \lambda_j)(\delta_{ik}\delta_{jl} - \delta_{il}\delta_{jk})(1 + \lambda_i \lambda_j)$ (`ricci_comm`);
   - Constant-$S$ first and second covariant derivative identities $\sum_i \lambda_i h_{iik} = 0$ (`const_scalar_first`) and $\sum_i \lambda_i h_{iikl} = -\sum_{i,j} h_{ijk} h_{ijl}$ (`const_scalar_second`), the Simons diagonal Laplacian identity $\sum_k h_{ijkk} = (n - S)\lambda_i \delta_{ij}$ (`simons_laplacian`), and the Peng–Terng fourth-order identities $\sum_{i,j,k} h_{ijk} h_{ijkl} = 0$ (`peng_terng_grad_orth`) and $n |\nabla^2 h|^2 = \bigl((2n+3)(S-n) - (n+3)S\bigr)(S-n)S + 3n\bigl(\sum_{i,j,k} \lambda_i^2 h_{ijk}^2 - 2\sum_{i,j,k} \lambda_i \lambda_j h_{ijk}^2\bigr)$ (`peng_terng_fourth_norm`).
2. **Global Hypersurface Models (`CompactCSCMinimalHypersurfaceModel n S`, `CompleteCSCMinimalHypersurfaceModel n S`)**:
   - `CompactCSCMinimalHypersurfaceModel n S` equips a nonempty point type `Point : Type` and `jet : Point → CSCMinimalHypersurfaceJet n S` with the classical maximum principle `attains_quartic_max` for each quartic auxiliary potential $F_{\mu_0,\mu_1} = \frac{S}{4} f_4 - \frac{\mu_0}{6} f_3^2 - \frac{\mu_1}{12 S^3} f_3^4$ (yielding an actual point $p_{\max}$ with global maximum, vanishing gradient `quarticGrad = 0`, and non-positive Laplacian `quarticLaplacian ≤ 0`), and embeds canonically into `CompleteCSCMinimalHypersurfaceModel n S` via `CompactCSCMinimalHypersurfaceModel.toCompleteModel` using the constant sequence `fun _ => pMax`.
   - `CompleteCSCMinimalHypersurfaceModel n S` encodes the Omori–Yau generalized maximum-principle sequence (`omori_yau_quartic_limit`): for each $(\mu_0, \mu_1) \in \mathbb{R}^2$, an asymptotic limit jet `JLim : CSCMinimalHypersurfaceJet n S` and an explicit sequence `seq : ℕ → Point` along which $(f_3(\text{seq}_m), f_4(\text{seq}_m)) \to (f_3(J_{\text{lim}}), f_4(J_{\text{lim}}))` (`Filter.Tendsto`), realizing $\sup_M F_{\mu_0,\mu_1}$ with vanishing asymptotic gradient and non-positive asymptotic Laplacian. Sublevel bounds propagate across cascade stages by closedness of sublevel sets along `seq` (`gVal_le_of_seq_tendsto`), rather than assuming cross-function limit-jet realization.
3. **Non-Vacuity Witnesses (Three Distinct Critical Pinching Thresholds)**:
   - `equatorJet n` / `equatorCompactModel n` ($S = 0$, totally geodesic $\mathbb{S}^n(1) \subset \mathbb{S}^{n+1}(1)$ for all $n \ge 1$);
   - `cliffordSymmetricJet m` / `cliffordSymmetricCompactModel m` ($n = 2m$, $S = n$, balanced Clifford minimal hypersurface $\mathbb{S}^m(\frac{1}{\sqrt{2}}) \times \mathbb{S}^m(\frac{1}{\sqrt{2}})$ for all $m \ge 1$);
   - `cartan3dJet` / `cartan3dCompactModel` ($n = 3$, $S = 2n = 6$, Cartan's isoparametric minimal hypersurface in $\mathbb{S}^4(1)$ with principal curvatures $(\sqrt{3}, 0, -\sqrt{3})$ and $|h_{123}|^2 = 1$, demonstrating sharpness of the conjectured second gap threshold $S = 2n$).

## Main Mathematical Innovations

1. **Level-Curve Conservation Obstruction (`level_curve_conservation_identity`, `quartic_potential_conservation_primitive`)**:
   Prior single-function approaches maximize a linear combination $F_\mu = \frac{S}{4} f_4 - \frac{\mu}{6} f_3^2$ (Cheng–Li–Wei–Yin use $\mu = \frac{3}{2}$, forcing a constant Hessian-Laplacian penalty $-3\mu |D|^2$ with $\nu_{\mathrm{eff}} = \mu = \frac{3}{2} > 0$). For a general smooth bivariate potential $\Phi(\xi, w)$ ($\xi = f_4/S^2$, $w = f_3/S^{3/2}$), along any differentiable implicit level curve $w \mapsto (\xi(w), w)$ with $\Phi_\xi(w) \neq 0$ and $\Phi_w(w) = -c w \mu_{\mathrm{eff}}(w) \Phi_\xi(w)$, the effective Hessian-Laplacian multiplier satisfies
   $$\nu_{\mathrm{eff}}(w) = \mu_{\mathrm{eff}}(w) + w \mu_{\mathrm{eff}}'(w) = \frac{d}{dw}\bigl[w\,\mu_{\mathrm{eff}}(w)\bigr], \qquad \int_0^w \nu_{\mathrm{eff}}(u)\,du = w\,\mu_{\mathrm{eff}}(w).$$
   Consequently, no single smooth bivariate potential can achieve $\nu_{\mathrm{eff}}(w) \le 0$ globally on $(0, w]$ while keeping $\mu_{\mathrm{eff}}(w) > 0$.
2. **Quartic Auxiliary Potentials & Inductive Multi-Function Omori–Yau Sublevel Cascade (`quarticPotential`, `checkCascade_sound`)**:
   Using the quartic family $F_{\mu_0,\mu_1} = \frac{S}{4} f_4 - \frac{\mu_0}{6} f_3^2 - \frac{\mu_1}{12 S^3} f_3^4$ with $\mu_1 \le 0$, one decouples $\nu_{\mathrm{eff}}(s) = \mu_0 + 3\mu_1 s$ from $\mu_{\mathrm{eff}}(s) = \mu_0 + \mu_1 s$ ($s = f_3^2 / S^3 \in [0, 1]$), making $\nu_{\mathrm{eff}}(s)$ small or negative for large $s$ while an inductive finite cascade of $(\mu_0^{(r)}, \mu_1^{(r)})$ potentials propagates global sublevel caps $g_{\mu_0^{(r)}, \mu_1^{(r)}}(x, s) \le g_{\star}^{(r)}$ (`gVal_le_of_seq_tendsto`) to eliminate small-$s$, large-$x$ regions.
3. **Unrelaxed General-$\mu$ Orthogonal Projection & Fourth-Order Cauchy–Schwarz Bounds (`sharpened_general_mu_projection_bound`, `generalized_fourth_order_cauchy_schwarz`, `master_quartic_bochner_simons_bound`)**:
   - Replaces the relaxed $\alpha = 1$ projection factor of Cheng–Li–Wei–Yin Lemma 3.6 ($\mu = \frac{3}{2}$) by the unrelaxed dimension factor $\alpha_n = \frac{n-2}{n-3} > 1$ for arbitrary $\mu \in \mathbb{R}$ in a polynomial form completely free of denominators when $\psi_\mu = 0$ or $f = 0$;
   - Replaces the fixed fourth-order parameter $\hat{v} = 1$ by a continuous positive parameter $\hat{v} \in \bigl(0, \frac{(3+2u)(n+2)}{4n+2}\bigr]$ combined with affine concave-tangent minorization in $z = |\nabla^\perp h|^2 / |\nabla h|^2 \in [0, \frac{1}{2}]$ (`fourth_order_residual_tangent_bound`).

## Module Guide and Key Declarations

| File | Key Declarations | Role |
| --- | --- | --- |
| `PrincipalFrameAlgebraAndQuarticProjection.lean` | `CSCMinimalHypersurfaceJet`, `equatorJet`, `cliffordSymmetricJet`, `cartan3dJet`, `sum_h3_sq_eq`, `simons_first_gap_dichotomy`, `jacobi_four_block_trace_bound`, `sharpened_general_mu_projection_bound`, `level_curve_conservation_identity`, `quartic_potential_conservation_primitive` | Principal-frame 4-jet algebra, Simons identity, non-vacuity witnesses, Jacobi 4-block trace inequality, unrelaxed $\alpha_n = \frac{n-2}{n-3}$ general-$\mu$ projection bound, and level-curve conservation obstruction |
| `CovariantDerivativeAndSymmetrizedHessianBounds.lean` | `cubic_trace_cauchy_schwarz_bound`, `gram_weighted_projection_bound`, `weighted_vecD_bound`, `gram_lam_vecD_bound`, `generalized_fourth_order_cauchy_schwarz`, `master_quartic_bochner_simons_bound` | Third-order Gram–Cauchy–Schwarz gradient decoupling, all 14 fourth-order symmetrized Hessian contractions, general-$\hat{v}$ fourth-order Cauchy–Schwarz inequality, and master Bochner–Simons inequality monotonic in $t \in (0, t_*]$ |
| `QuarticOmoriYauCascadeAndSecondGap.lean` | `CompactCSCMinimalHypersurfaceModel`, `CompleteCSCMinimalHypersurfaceModel`, `equatorCompactModel`, `cliffordSymmetricCompactModel`, `cartan3dCompactModel`, `gVal_le_of_seq_tendsto`, `checkCascade_sound`, `second_gap_gt_25_div_16`, `compact_second_gap_gt_25_div_16`, `second_gap_gt_8_div_5_of_le_8`, `compact_second_gap_gt_8_div_5_of_le_8`, `csc_minimal_hypersurface_pinching_dichotomy`, `csc_minimal_hypersurface_low_dim_pinching_dichotomy` | Complete/compact Omori–Yau models, pure-`ℤ` fraction checker `checkCascade`, 12 all-dimension band certificates ($n \in [4, \infty)$ at $t_* = \frac{9}{25}$) and 5 low-dimension certificates ($4 \le n \le 8$ at $t_* = \frac{3}{8}$), and headline pinching theorems |
| `Questions.lean` | `ChernSecondGapGt25Div16AllDim`, `ChernCompactSecondGapGt25Div16AllDim`, `ChernSecondGapGt8Div5LowDim`, `SharpenedGeneralMuQuarticProjection`, `ChernLevelCurveConservationObstruction`, `ChernFullSecondGapConjecture`, `ChernCompactFullSecondGapConjecture` | `#frontier` / `#frontier_json` registration of settled results and the open full Chern second gap conjecture |

## Verification

From the repository root:

```bash
LEAN_NUM_THREADS=2 lake build TruthMines.ChernMinimalHypersurfaceSecondGap.Questions
python3 -E -B tools/verify_lean.py --compiled TruthMines/ChernMinimalHypersurfaceSecondGap/*.lean
python3 -E -B tools/check_records.py
python3 -E -B -O tools/check_submission.py TruthMines/ChernMinimalHypersurfaceSecondGap
```
