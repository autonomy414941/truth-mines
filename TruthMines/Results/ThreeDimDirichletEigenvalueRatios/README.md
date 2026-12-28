# Three-Dimensional Dirichlet Laplacian Eigenvalue Ratios and Payne–Pólya–Weinberger Sum Bounds

End-to-end Lean 4 (`v4.35.0`) formalization of universal strict upper bounds for the first four Dirichlet Laplacian eigenvalues $0 < \lambda_1(\Omega) \le \lambda_2(\Omega) \le \lambda_3(\Omega) \le \lambda_4(\Omega)$ on bounded open sets $\Omega \subset \mathbb{R}^3$ equipped with a weak Dirichlet spectral datum, accompanied by [`papers/three-dim-dirichlet-eigenvalue-ratios/main.tex`](../../../papers/three-dim-dirichlet-eigenvalue-ratios/main.tex).

## Main Formally Verified Results

Every theorem below quantifies over a bounded open set $\Omega \subset \mathbb{R}^3$ equipped with a weak Dirichlet spectral datum `S : DirichletFirst3Spectrum3D Ω` or `S : DirichletFirst4Spectrum3D Ω` over the concrete Sobolev norm-closure `MemH1Zero3 Ω` ($H^1_0(\Omega) = \overline{C_c^1(\Omega)}^{\|\cdot\|_{H^1}}$, which coincides with $\overline{C_c^\infty(\Omega)}^{\|\cdot\|_{H^1}}$ by smooth mollification density and imposes no boundary regularity, connectedness, or eigenvalue-simplicity assumptions; the classical Rellich–Kondrachov / ultracontractivity PDE theorem providing weak eigenfunctions with $0 \le u_1 \in L^\infty(\Omega)$ on any nonempty bounded open set is taken as the input interface).

1. **Third-to-First Eigenvalue Ratio (`third_to_first_eigenvalue_ratio_lt_3d`, zero external eigenvalue-ratio hypotheses)**:
   $$\frac{\lambda_3(\Omega)}{\lambda_1(\Omega)} < \frac{1283}{500} = 2.566,$$
   advancing the universal higher-ratio problem for the 3D Dirichlet Laplacian (Payne–Pólya–Weinberger 1956; Ashbaugh 1999 §3) by improving pure Yang ($m = 2$, $(35 + 14\sqrt{2})/17 \approx 3.22347$), Yang + Thompson ($25 / 9 \approx 2.77778$), and the author-derived optimization envelope ($2.69504$, attained at $x \approx 1.35043138$) combining Yang (1991), Hile–Protter (1980) / Ashbaugh–Benguria (1993, $x + y + w \le 6 + 1/x$), Cheng–Qi (2011), Wang–Xia (2021), and Li–Tang–Zhang (2026).
2. **Fourth-to-First Eigenvalue Ratio (`fourth_to_first_eigenvalue_ratio_lt_3d`, zero external eigenvalue-ratio hypotheses)**:
   $$\frac{\lambda_4(\Omega)}{\lambda_1(\Omega)} < \frac{323}{100} = 3.23,$$
   improving Ashbaugh–Benguria's nodal-partition bound $4$ (1993), Yang + Thompson ($17 / 5 = 3.40000$), the author-derived Yang + Hile–Protter / Ashbaugh–Benguria envelope ($3.25696$ at $(x_*, y_*) \approx (1.58128682, 1.79414809)$, or $3.25687$ at $(1.59201659, 1.77925200)$ when adjoining $\lambda_4 / \lambda_2 < K_3$), and the full published + preprint envelope ($3.25048$, attained on the diagonal $x = y \approx 1.67353174$ when Cheng–Qi 2011 Theorem 1.1 is adjoined).
3. **Three-Term 3D Payne–Pólya–Weinberger Sum Bound (`ppw_three_term_sum_lt_3d`, `ppw_three_term_sum_lt_of_ashbaugh_benguria_3d`)**:
   Advancing the 3D Payne–Pólya–Weinberger eigenvalue sum conjecture $(\lambda_2 + \lambda_3 + \lambda_4) / \lambda_1 \le 3 K_3 \approx 6.13725$ (Payne–Pólya–Weinberger 1956; Thompson 1969; Ashbaugh 1999 Conjecture 5): whenever $\lambda_2(\Omega) / \lambda_1(\Omega) \le 41 / 20$ (and hence whenever $\lambda_2(\Omega) / \lambda_1(\Omega) \le K_3$ by Ashbaugh–Benguria 1992, *Ann. of Math.* (2) **135**, Theorem 1, combined with our kernel-verified two-sided Bessel enclosure $20456 / 10000 < K_3 < 2046 / 1000 < 41 / 20$),
   $$\frac{\lambda_2(\Omega) + \lambda_3(\Omega) + \lambda_4(\Omega)}{\lambda_1(\Omega)} < \frac{167}{25} = 6.68,$$
   improving Thompson's $7.00000$ (1969), the author-derived Yang + Hile–Protter / Ashbaugh–Benguria envelope ($6.78676$ at $(x_*, y_*) \approx (1.27103576, 2.53326767)$), and the full published + preprint envelope ($6.74881$ at $(x_*, y_*, w_*) \approx (1.33545928, 2.68133300, 2.73201384)$ with $\lambda_4 / \lambda_2 < K_3$; Cheng–Qi 2011, Wang–Xia 2021, and Li–Tang–Zhang 2026 are all strictly slack there).

### Comparison with Derived Envelopes of Known Inequalities in $\mathbb{R}^3$

All multi-inequality baseline figures below are author-derived optimization envelopes over the cited inequalities; explicit derivations, active constraints, and maximizing $(x_*, y_*, w_*)$ coordinates are given in Section 2 of [`papers/three-dim-dirichlet-eigenvalue-ratios/main.tex`](../../../papers/three-dim-dirichlet-eigenvalue-ratios/main.tex). (Two-term sum bounds on $(\lambda_2 + \lambda_3) / \lambda_1$ are omitted from the standalone claims because combining Hile–Protter / Ashbaugh–Benguria 1993 $x + 2y \le 6 + 1/x$ with $w \ge y$ and the 2026 three-term reciprocal-gap preprint of Li–Tang–Zhang `arXiv:2607.01135` already yields $(\lambda_2 + \lambda_3) / \lambda_1 \le 4.13191$, or $4.11276$ with Cheng–Qi 2011.)

| Quantity | Published peer-reviewed envelope | Full published + preprint envelope | This package (Lean 4) | Largest known 3D domain |
| --- | --- | --- | --- | --- |
| $\lambda_3 / \lambda_1$ | $2.69504$ (Yang 1991 + HP / AB 1993) | $2.69504$ | **$< 1283 / 500 = 2.566$** | $43 / 19 \approx 2.26316$ (box) |
| $\lambda_4 / \lambda_1$ | $3.25696$ (Yang + HP / AB 1993); $3.25687$ (+ AB 1993 $\lambda_4/\lambda_2 < K_3$) | $3.25048$ (+ Cheng–Qi 2011) | **$< 323 / 100 = 3.23$** | $5 / 2 = 2.50000$ (box) |
| $(\lambda_2 + \lambda_3 + \lambda_4) / \lambda_1$ | $7$ (Thompson 1969); $6.78676$ (Yang + HP / AB 1993); $6.74881$ (+ AB 1993 $\lambda_4/\lambda_2 < K_3$) | $6.74881$ | **$< 167 / 25 = 6.68$** | $3 K_3 \approx 6.13725$ (ball) |

## Architecture (24 Modules)

| Module | Contents |
| --- | --- |
| [`BesselZeroRatio3D.lean`](BesselZeroRatio3D.lean) | First positive zeros $j_{1/2,1} = \pi$ and $j_{3/2,1}$ defined directly from Mathlib's `Complex.besselJ`, spherical identities, `ashbaughBenguriaConstant3D`, and two-sided enclosure $20456 / 10000 < K_3 < 2046 / 1000 < 41 / 20$ |
| [`SobolevCalculus3D.lean`](SobolevCalculus3D.lean) | 3D Euclidean & Parseval algebra, transverse and 3-step QR-flag orthonormal frame constructors (`exists_transverse_orthonormal_triple3`, `exists_qr_flag_orthonormal_triple3`), $H^1_0(\Omega)$ / $W^{1,1}_0(\Omega)$ $C^1_c(\Omega)$ norm-closure calculus without boundary smoothness, Mathlib `InnerProductSpace.Laplacian` bridge, $u_1^\beta \in H^1_0(\Omega)$ for $\beta > 1$, and `unitCube3` non-vacuity witness |
| [`YangInequalities3D.lean`](YangInequalities3D.lean) | `DirichletFirst3Spectrum3D Ω`, `DirichletFirst4Spectrum3D Ω`, and first-principles proofs of 3D Yang's first inequality for $m = 1$ (Thompson $\lambda_2 / \lambda_1 \le 7/3$), $m = 2$, and $m = 3$, plus square-root-free quadratic elimination |
| [`TransverseSystem3D.lean`](TransverseSystem3D.lean), [`TransverseBatching3D.lean`](TransverseBatching3D.lean) | 29-moment transverse-averaged 3D semidefinite system $\mathcal{S}_{3\mathrm{D}}^{\mathrm{tr}}(x, t; C)$ and proof-free `Bool` / WHNF batch soundness engine |
| [`TransverseVariational3D.lean`](TransverseVariational3D.lean) | $L^2(\Omega; \mathbb{R}^2)$ transverse-pair realization, 3D integration-by-parts moment identities, adapted transverse frame selection, and `lam3_ratio_lt_of_transverse_certified` |
| [`Transverse*Certs3D.lean`](TransverseOnsetACerts3D.lean) (5 modules) | 214 kernel-verified rational dual SDP certificate pairs and BSP cover trees across the 9 subintervals of $[243/200, 7/3]$ |
| [`Full3DSystem.lean`](Full3DSystem.lean), [`TriangleCertificateEngine3D.lean`](TriangleCertificateEngine3D.lean) | 63-moment 3D QR-flag semidefinite system $\mathcal{S}_{3\mathrm{D}}^{\mathrm{full}}(x, y, w; C)$ ($16 \times 16$, $4 \times 4$, and $3 \times 3$ PSD blocks, 6 QR-flag equations, 10 Rayleigh–Ritz / box inequalities) and 3-vertex barycentric multiplier-shared triangle certificate engine (`certified_triangle_of_batch`) |
| [`Full3DVariational.lean`](Full3DVariational.lean) | Full 63-moment realization on `DirichletFirst4Spectrum3D Ω`, 3-step QR-flag frame alignment, and `lam4_ratio_lt_of_triangle_certified` |
| [`TriangleCerts3D_*.lean`](TriangleCerts3D_S1.lean) (9 modules) | 589 kernel-verified 3-vertex rational dual SDP certificate triples and $[0, 1]^3$ BSP cover trees across all 42 triangles of the 10 vertical trapezoid strips covering $[123/100, 7/3]$ |
| [`Statement.lean`](Statement.lean), [`Statement/Bessel.lean`](Statement/Bessel.lean), [`Solution.lean`](Solution.lean) | Canonical `TruthMines.Results` definitions, 4 `Claim.*` propositions, and `Solution` proofs |
| [`MainBounds3D.lean`](MainBounds3D.lean) | Trapezoid diagonal-split engine, lower-trapezoid Yang $m = 3$ sum-of-squares certificates, and end-to-end proofs of `third_to_first_eigenvalue_ratio_lt_3d`, `fourth_to_first_eigenvalue_ratio_lt_3d`, `ppw_three_term_sum_lt_3d`, and `ppw_three_term_sum_lt_of_ashbaugh_benguria_3d` |

## Verification

```bash
lake build TruthMines.Results.ThreeDimDirichletEigenvalueRatios.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/ThreeDimDirichletEigenvalueRatios/*.lean TruthMines/Results/ThreeDimDirichletEigenvalueRatios/Statement/*.lean
python3 -E -B -O tools/check_submission.py --diff upstream/main
```
