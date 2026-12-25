# `TruthMines/Results/SubextremalKerrHorizonGluing`

## Overview and Covered Subcase of Kehle–Unger Conjecture 1

`Statement.lean` gives a self-contained four-dimensional differential-geometric specification (depending only on `Mathlib.*`) for non-perturbative, non-axisymmetric **`C²` characteristic gluing** along an outgoing null hypersurface $\mathcal{H} \cong [v_1, v_3] \times S^2$ from any exterior Boyer–Lindquist coordinate sphere $S_1 = \{t_{\mathrm{BL}} = t_1, r = r_1\}$ of a Kerr, Schwarzschild ($a_1 = 0$), or flat 4D Minkowski ($M_1 = a_1 = 0$) spacetime ($0 \le M_1$, $|a_1| \le M_1$, $r_1 > r_+(M_1, a_1)$) to an event-horizon sphere $S_3 = \{v_K = v_3, r = r_+(M_f, a_f)\}$ of a subextremal rotating Kerr black hole of prescribed dimensionless spin $\chi_f = a_f / M_f \in (-1, 1)$ ($0 \le |a_f| < M_f$) and sufficiently large final mass $M_f \ge M_0(k, M_1, a_1, r_1, \chi_f)$.

### External Problem Statement and Exact Scope

Christoph Kehle and Ryan Unger (*Event horizon gluing and black hole formation in vacuum: the very slowly rotating case*, *Adv. Math.* **452** (2024), Paper No. 109816, `arXiv:2304.08455`, **Conjecture 1**, p. 7) posed:

> *"Conjecture 1. The Schwarzschild symmetry sphere of mass $M_i$ and radius $R_i$ can be characteristically glued to any non-antitrapped Kerr coordinate sphere with radius $R_f \gg R_i$ in a Kerr solution with mass $M_f \gg M_i$ and specific angular momentum $0 \le |a_f| \le M_f$."*

`Claim.subextremal_kerr_event_horizon_characteristic_gluing` in `Statement.lean` specifies **only the subextremal event-horizon target subcase $R_f = r_+(M_f, a_f)$, $0 \le |a_f| < M_f$** ($a_f = \chi_f M_f$, $|\chi_f| < 1$, for all $M_f \ge M_0(k, M_1, a_1, r_1, \chi_f)$), generalized at the initial end from Schwarzschild symmetry spheres to arbitrary exterior Kerr, Schwarzschild, or flat Minkowski Boyer–Lindquist spheres ($0 \le M_1$, $|a_1| \le M_1$, $r_1 > r_+(M_1, a_1)$, including $M_1 = a_1 = 0$):

- **Excluded target radii**: Non-horizon interior or exterior target spheres $R_f \ne r_+(M_f, a_f)$ are not treated in this package.
- **Relation to slow-rotation and extremal-horizon results**:
  1. Kehle and Unger (*Adv. Math.* **452** (2024), Theorems 1–2 and Theorem B, `arXiv:2304.08455`) treated event-horizon gluing in the perturbative slow-rotation regime $0 \le |a_f| / M_f \le a_0 \ll 1$, gluing to a perturbed Minkowski sphere whose closeness to an exact symmetry sphere is `"limited by the size of a/M"` (Remark 1.3).
  2. Stefan Czimek (*Characteristic gluing to extremal Kerr horizons and the third law of black hole thermodynamics in vacuum*, `arXiv:2610.35836`, October 2026, Theorem A and Theorem 1.1) settled the degenerate extremal event-horizon target case $R_f = r_+(M_f, a_f)$, $|a_f| = M_f$ ($\kappa_{\mathcal{H}} = 0$), explicitly leaving subextremal Kerr target spheres $|a_f| < M_f$ open (p. 4: *"Target spheres in sub-extremal Kerr, $|a_f| < M_f$, are not treated here"*).

### Regularity Class and External Slab Evolution Disclosure

Along $\mathcal{H} = \{u = 0, v \in [v_1, v_3]\}$, the ambient two-chart 4D double-null Lorentzian metric $(g, U)$ has $C^k$ ($k \ge 4$) regularity, satisfies all 10 components of `ricci4 (g b) z = 0` and all 40 components of `covDerivRicci4 (g b) z = 0` along `{u = 0}`, and matches all 4D spacetime Fréchet derivatives `iteratedFDeriv ℝ j` up to order $j \le 2$ against orientation-preserving $C^k$ diffeomorphism pullbacks of `kerrIngoingPolarMetric4` on open collars around $v_1$ and $v_3$.

This formulates **`C²` characteristic gluing** with $C^k$ ($k \ge 4$) tangential regularity along $\mathcal{H}$ (comparable to the $C^2_u C^k_v$ sphere-data class of Kehle–Unger Theorem B), realized by a $C^k$ ambient 4D double-null metric in true two-foliation optical double-null gauge (`g_{uu} = g_{uX} = g_{uY} = 0`, `g_{uv} < 0`, and `(g⁻¹)^{uu} = 0` throughout $U_\pm$, with `g_{vv} = g_{vX} = g_{vY} = 0` on `{u = 0}`). Because the ingoing Kerr transformations $v_K = t_{\mathrm{BL}} + r_*(r)$ and $\tilde{\phi} = \phi_{\mathrm{BL}} + \phi_*(r)$ depend only on $r$, each ingoing slice $\{v_K = v_{K,1}, r = r_1\}$ is literally the Boyer–Lindquist coordinate sphere $\{t_{\mathrm{BL}} = t_1, r = r_1\}$ up to rigid azimuthal rotation. Off `{u = 0}`, `g` is an ambient $C^k$ metric realizing the solved hypersurface 3-jet rather than an off-hypersurface vacuum spacetime; obtaining a local 4D Einstein vacuum development (governed externally by Jonathan Luk, *Int. Math. Res. Not. IMRN* (2012), no. 20, 4625–4678, `arXiv:1107.0898`, Theorem 1, with zero external axioms in Lean) pairs the solved outgoing characteristic data (at higher internal tangential regularity $k' \ge k$) with the compatible intersecting incoming Kerr transverse germ supplied by the exact endpoint two-jet collars (cf. Czimek `arXiv:2610.35836`, §12.4).

## Four-Dimensional Model Fidelity in `Statement.lean`

All definitions in `Statement.lean` are built directly from standard 4D coordinate differential geometry (`pderiv4`, `christoffel4`, `riemann4`, `ricci4`, `covDerivRicci4`, `covDerivVec4`, `pullbackSym2_4`, `lieDerivMetric4`) on the global two-chart North/South stereographic disk atlas $\{X^2 + Y^2 < 4\}$ of $S^2$ (overlap $\{1/4 < X^2 + Y^2 < 4\}$ via `stereoTransition4`):

1. **Exact Lorentzian signature $(-, +, +, +)$ (`IsLorentzianMatrix4`)**: Requires matrix symmetry, $\det g < 0$, existence of a timelike vector $g(t, t) < 0$, and strict positive-definiteness on a 3D subspace $\operatorname{span}\{e_1, e_2, e_3\}$ (ruling out signatures $(3, 1)$ and $(2, 2)$ by Sylvester's law of inertia).
2. **Certified initial and target 4D Kerr vacuum spacetimes (`SatisfiesEinsteinVacuum4`, `IsSubextremalKerrTargetHorizon4`)**: `Claim.subextremal_kerr_event_horizon_characteristic_gluing` requires a direct proof in 4D coordinates that:
   - both the initial metric `kerrIngoingPolarMetric4 b M₁ a₁` ($0 \le M_1$, $|a_1| \le M_1$, reducing at $M_1 = a_1 = 0$ to flat 4D Minkowski and at $a_1 = 0$ to ingoing Eddington–Finkelstein Schwarzschild) and the target metric `kerrIngoingPolarMetric4 b M_f a_f` are $C^\infty$, Lorentzian of signature $(-, +, +, +)$, and Ricci-flat (`ricci4 = 0`) on `kerrPositiveRadiusDomain4 = {r > 0}`;
   - `kerrIngoingPolarMetric4` is transition-compatible across $S^2 \setminus \{\text{poles}\}$ under `stereoTransition4`;
   - `horizonKillingPolarVec4 M_f a_f` ($\xi_{\mathcal{H}} = \partial_{v_K} + \Omega_{\mathcal{H}} \partial_\phi$) is a 4D Killing vector field on $\{r > 0\}$ (`IsKillingField4`), is everywhere null along $\{r = r_+(M_f, a_f)\}$ across all of $S^2$ (including both poles $(X, Y) = (0, 0)$), and satisfies the true 4D Levi-Civita geometric surface-gravity equation
     $$\nabla_{\xi_{\mathcal{H}}} \xi_{\mathcal{H}} = \kappa_{\mathcal{H}}(M_f, a_f)\,\xi_{\mathcal{H}}, \qquad \kappa_{\mathcal{H}}(M_f, a_f) = \texttt{kerrSurfaceGravity } M_f\ a_f > 0.$$
3. **Orientation and causal cone pinning at both ends**:
   - At $v = v_1$ (`MapsStartToBoyerLindquistSphere4` + `MatchesMetricTwoJetAlong4`), $g_{uv} < 0$, $\det D\Phi_1 > 0$, $\Phi_1(0, v_1, X, Y) = (v_{K,1}, r_1, X, Y)$, and $\partial_v r = (D\Phi_1)_{1,1} > 0$ pin the initial sphere to the exact Boyer–Lindquist coordinate sphere $S_1$ and select the future outgoing null cone.
   - Near $v = v_3$ (`MapsEndToSubextremalKerrHorizon4` + `MatchesMetricTwoJetAlong4`), $\Phi_3(0, v, X, Y) \in \{v_K = v, r = r_+(M_f, a_f)\}$, $(D\Phi_3)(\partial_v) = \xi_{\mathcal{H}}$, $g_{uv} < 0$, and $\det D\Phi_3 > 0$ pin the outgoing generator to the horizon Killing generator and force $\partial_u$ strictly inward across $\mathcal{H}_f^+$.

## Comparison with Stefan Czimek (`arXiv:2610.35836`) and Proof Architecture

Rescaling by $M_f > 0$ reduces the target horizon to unit mass $M = 1$ with dimensionless spin parameter $b := a_f / r_+(M_f, a_f) \in (-1, 1)$ ($\chi_f = 2b / (1 + b^2)$, $r_+ = 2 / (1 + b^2)$, $\kappa_{\mathcal{H}}(b) = (1 - b^2)/4 > 0$).

| Stage | Extremal Kerr $|a_f| = M_f$, $\kappa_{\mathcal{H}} = 0$ (Czimek `arXiv:2610.35836`) | Subextremal Kerr $0 \le |a_f| < M_f$, $\kappa_{\mathcal{H}} > 0$ (This Construction) |
| :--- | :--- | :--- |
| **1. Partial bridge & flat $M_1 = 0$ start** | Disjoint-support $R_\pi$-even rotating shear pulses + backward Raychaudhuri focusing from Kerr/Schwarzschild exteriors to intrinsic extremal horizon data $(\not g_{\mathcal{H}}, \Omega\chi = 0, \underline{\eta}_{\mathcal{H}})$. | Reuses the two-pulse $R_\pi$-even partial bridge architecture, extended explicitly to include flat 4D Minkowski start spheres ($M_1 = a_1 = 0$, $r_+(0,0) = 0 < r_1$, $\Omega\chi = 2/r_1 > 0$, $\Omega^{-1}\underline{\chi} = -2/r_1 < 0$, $\underline{\eta} = 0$). |
| **2. Long neck $[-T, 0]$ & boost matching** | Imposes positive constant non-affinity on the neck (§§8.1, 8.5, Lemma 8.2) to damp incoming data toward *zero*, then transitions back to the affine extremal target ($\kappa_{\mathcal{H}} = 0$) via a degenerate boost $\lambda_T \to 0^+$ whose sign requires an explicit quadratic trace identity. | Uses the intrinsic non-extremal Killing horizon non-affinity $2\omega_{\mathcal{H}} = \kappa_{\mathcal{H}} > 0$ and $\mathcal{E}(\not g_{\mathcal{H}}, \underline{\eta}_{\mathcal{H}}) = \kappa_{\mathcal{H}}\underline{\chi}_{\mathcal{H}}$ (**recorded in Czimek Remark 4.4**) to damp $(\Omega^{-1}\underline{\chi}, \Omega^{-2}\underline{\alpha})$ directly toward the **nonzero stationary subextremal horizon data** $(\underline{\chi}_{\mathcal{H}}, \underline{\alpha}_{\mathcal{H}})$ around **unit boost $\lambda_0 = 1 > 0$** ($\lambda_T = 1 + O(e^{-\kappa_{\mathcal{H}} T}) > 0$). |
| **3. Late-collar gauge & torsion coupling** | At $\kappa_{\mathcal{H}} = 0$, horizon section shifts leave $\underline{\chi}$ undetermined by intrinsic horizon geometry (Remark 4.4) without $\kappa_{\mathcal{H}}\,dF$ torsion coupling, and two exponential moments (Theorem 9.4) linearize around vanishing stationary incoming shear/curvature. | Because $\kappa_{\mathcal{H}} > 0$, intrinsic horizon geometry fixes $\underline{\chi}_{\mathcal{H}} = \kappa_{\mathcal{H}}^{-1}\mathcal{E}(\not g_{\mathcal{H}}, \underline{\eta}_{\mathcal{H}}) \ne 0$ and cut shifts induce $\kappa_{\mathcal{H}}\,dF$ torsion coupling. Modulating $2\omega(v, x) = \kappa_{\mathcal{H}}(1 + \varrho_\omega(v) G(x))$ on $[0, 1]$ couples lapse modulation directly into the Stage 1–2 shear/trace system $\mathcal{Q}_{\mathrm{shear}}(b)(H_1, G)$ around the nonzero stationary background. |
| **4. Linearized late-collar operators ($b \in (-1, 1)$)** | Single extremal point ($|b| = 1$, $\kappa_{\mathcal{H}} = 0$) 4th-order zero-frequency angular Teukolsky–Starobinsky factorization $\mathcal{B}_{\pm 1} \circ \tilde{\mathcal{E}}_{\pm 1}$. | **Modified positive-$\kappa_{\mathcal{H}}$ triangular two-operator hierarchy $(\mathcal{Q}_{\mathrm{shear}}(b), \mathcal{P}_{\mathrm{sub}}(b))$ across the continuum $b \in (-1, 1)$ and $m \in 2\mathbb{Z}$**: linearizing the two exponential-moment channels ($e^{\kappa(v-1)}$ and $e^{2\kappa(v-1)}$) around nonzero stationary $(\underline{\chi}_{\mathcal{H}}, \underline{\alpha}_{\mathcal{H}})$ yields the coupled 2nd-order shear-lapse operator $\mathcal{Q}_{\mathrm{shear}}(b)$ and the boost-weight $-2$ ($\partial_v = -2\kappa_{\mathcal{H}}$) 5-stage 4th-order operator $\mathcal{P}_{\mathrm{sub}}(b)$ (`kerrF5CLM`). |

## Exact Late-Collar Linearized Operators and Full-Mode Invertibility Audit

On the late collar $v \in [0, 1]$ around the stationary unit-mass subextremal Kerr horizon double-null 3-jet (`unitKerrVacJet b`), perturbations supported in $(0, 1)$ enter the endpoint matching at $v = 1$ through two independent exponential moments (`κ := κ_ℋ(b) = (1 - b²)/4 > 0`):
- First moment channel ($e^{\kappa(v-1)}$-weighted metric shear $H_1$ and lapse scalar $G$), governing the Stage-2 transversal metric jump via **Operator 2 (`subextremalQShearCLM`)**;
- Second moment channel ($\int_0^1 e^{\kappa(v-1)}\eta(v)\,dv = 0$, $H_2 = \int_0^1 e^{2\kappa(v-1)}\eta(v)\,dv$), governing the gauge-invariant Stage-5 transversal curvature jump $\delta(h - 2 w_1 k_{\mathrm{bg}})^{\mathrm{tf}}(1)$ via **Operator 1 (`subextremalPSubCLM` / `kerrF5CLM`)**.

### 1. Operator 2 (`subextremalQShearCLM` / $\mathcal{Q}_{\mathrm{shear}}(b)$)

On $R_\pi$-even spin-2 fields $H_1$ ($\ell \ge 2$) and $R_\pi$-even lapse scalars $G$ ($\ell \ge 0$), the literal Stage 1–2 operator (`kerrF2Sym2CLM` + `kerrF2OmegaCLM`) satisfies the exact identity
$$\texttt{F2\_tot}(H_1, \omega_{\mathrm{in}}) = -2\,\mathcal{Q}_{\mathrm{shear}}(b)\bigl(H_1, \Phi_b^{-2}(G \circ \Theta_b)\bigr), \qquad \mathcal{Q}_{\mathrm{shear}}(b)(H_1, G_{\mathrm{cov}}) = -\tilde{\mathcal{E}}_b(H_1) + \tilde{\mathcal{C}}_b(G_{\mathrm{cov}}).$$
- **Exact helicity diagonalization**: $(\tilde{\mathcal{E}}_b k_+)_- \equiv 0$ identically for all $b \in (-1, 1)$, and multiplying by the Carter weight $w_b(z) = 1 + b^2 z^2$ cancels all 2nd- and 1st-order off-diagonal $(H_1, G_{\mathrm{cov}})$ derivatives, leaving a purely 0th-order imaginary coupling $i K_+(z) a_+(z)$.
- **Full-spin invertibility (including $m = 0$)**: Fredholm index 0 holds by uniformization to the round-sphere elliptic symbol (`SubextremalTeukolskyPrincipal.lean` + `SubextremalTeukolskyCompact.lean`), and $\ker \mathcal{Q}_{\mathrm{shear}}(b) = \{0\}$ holds across all $b \in (-1, 1)$ and $m \in 2\mathbb{Z}$:
  - $|m| \ge 4$ and $|m| = 2$: strictly positive pointwise / $\frac{1}{8}$-rational Riccati potential matrices for all $b \in (-1, 1)$;
  - $m = 0$: integrating $w_b(z)\operatorname{tr}_{\not g_{\mathcal{H}}} \mathcal{Q}_{\mathrm{shear}}(b)(H_1, G_{\mathrm{cov}})$ over $[-1, 1]$ yields $(1 - b^2)\ell_0(u, v, G_{\mathrm{cov}}) = 0$ (eliminating the $\ell = 0$ lapse kernel mode because $G_{\mathrm{cov}} \equiv 1$ produces $-\kappa_{\mathcal{H}}\underline{\chi}_{\mathcal{H}} \ne 0$ for $|b| < 1$), while both reflection-parity sectors satisfy explicit coercive lower bounds across $b \in (-1, 1)$ (smallest $m = 0$ singular value $0.1852$ at $b = 0$, $0.2196$ at $b = 0.45101$, $0.1892$ at $b = 0.60$, scaling as $O(1 - b^2) > 0$).

### 2. Operator 1 (`subextremalPSubCLM` / `kerrF5CLM` / $\mathcal{P}_{\mathrm{sub}}(b)$) and Reconciliation of Earlier Preliminary Notes

In an early pre-formalization note (`870289f139c6`), $\mathcal{P}_{\mathrm{sub}}(b)$ was approximated by the zero-frequency composition $4\,\mathcal{B}_b \circ \tilde{\mathcal{E}}_b$, alongside a stale note mentioning an axisymmetric crossing near $|b_*| \approx 0.45101$ from an uncoupled prototype. Direct symbolic and spectral verification of the **actual 5-stage double-null operator `kerrF5Pointwise` (`subextremalPSubCLM`)** settles both points cleanly:

1. **Exact physical ODE agreement and rotating-spin lower-order structure**: Integrating the 5-stage linearized double-null Einstein ODEs on $v \in [0, 1]$ for arbitrary compactly supported smooth profiles satisfying $\int_0^1 e^{\kappa(v-1)}\eta(v)\,dv = 0$ matches the tracefree part of `kerrF5Pointwise` identically. At $b = 0$ (Schwarzschild) and in the extremal limit $|b| \to 1$, `kerrF5_tf` coincides with $4\,\mathcal{B}_b \circ \tilde{\mathcal{E}}_b$ (with exact $b = 0$ spin-2 eigenvalues $-\frac{1}{16}((\ell-1)\ell(\ell+1)(\ell+2) + 6)$ electric and $+\frac{1}{16}((\ell-1)\ell(\ell+1)(\ell+2) - 6)$ magnetic). For $0 < |b| < 1$, because the second exponential moment carries weight $-2\kappa$ (`pSubInitJet`), `kerrF5Pointwise` decomposes as
   $$\texttt{kerrF5} = \texttt{kerrBSubKOnly}(\texttt{kerrKFull}) + \texttt{kerrBSubW1}(\texttt{kerrW1Raw}) + \texttt{kerrRSub3},$$
   whose 4th-order principal symbol coincides identically with $4\,\mathcal{B}_b^{\mathrm{top}} \circ \tilde{\mathcal{E}}_b^{\mathrm{top}}$ (zero 3rd- and 4th-order same-helicity derivatives, already proved in `SubextremalTeukolskyPrincipal.lean` and `SubextremalTeukolskyCompact.lean`), while incorporating the boost-weight $-2$ ($\partial_v = -2\kappa_{\mathcal{H}}$) lower-order Stage 2–5 terms (including order $\le 2$ same-helicity terms when $0 < |b| < 1$).
2. **Computational $L^2$ singular-value check across $(b, m) \in (-1, 1) \times 2\mathbb{Z}$ (zero crossings observed; formal Lean injectivity proof in progress)**:
   Numerical $L^2(S^2, \not g_{\mathcal{H}}(b))$ smallest singular values $s_{\min}(b, m)$ of literal `kerrF5_tf` on $R_\pi$-even spin-2 polynomial bases ($m \in 2\mathbb{Z}$, $s_{\min}(b, -m) = s_{\min}(b, +m)$):

   | $\|b\|$ | $m = 0$ | $m = \pm 2$ | $m = \pm 4$ | $m = \pm 6$ |
   | :--- | ---: | ---: | ---: | ---: |
   | `0.00000` | `1.1250` ($= 9/8$) | `1.1250` ($= 9/8$) | `22.1250` ($= 177/8$) | `104.6250` ($= 837/8$) |
   | `0.20000` | `1.4196` | `4.4145` | `22.7837` | `106.7285` |
   | `0.30000` | `1.8064` | `4.9933` | `23.5932` | `109.1926` |
   | `0.40000` | `2.3923` | `5.4831` | `24.7044` | `112.0519` |
   | `0.45101` | `2.7869` | `5.8746` | `25.3845` | `113.7688` |
   | `0.60000` | `4.4562` | `6.9514` | `27.4842` | `119.5585` |
   | `0.85000` | `10.2802` | `11.0275` | `31.2635` | `130.2413` |
   | `0.98000` | `16.0173` | `14.5410` | `33.2718` | `135.0457` |

   This eliminates the earlier uncoupled prototype crossing note (`|b| ≈ 0.45101`) and extra 1D collar dilation parameter; rigorous fixed-spin Sobolev injectivity (`ker = {0}` across all $m \in 2\mathbb{Z}$ for each fixed $b \in (-1, 1)$) remains to be formalized in `SubextremalTeukolskyKernel.lean`.

## Current Package Status

- `Statement.lean`: Complete, self-contained formal claim specification (`Claim.subextremal_kerr_event_horizon_characteristic_gluing : Prop`), compiled and verified with `tools/verify_lean.py --compiled --require-compiled` and `tools/check_submission.py`.
- `Solution.lean`: In progress on the active development branch (18 supporting double-null, partial-bridge, Sobolev, principal-symbol, and compact-perturbation modules compiled; kernel injectivity, collar contraction, and final `Results/SubextremalKerrHorizonGluing` migration remaining before opening a Ready PR).
