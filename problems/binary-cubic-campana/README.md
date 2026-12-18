# binary-cubic-campana

- **Value / Category**: Table 2 `[62] Manin 予想` (Value 62) — Log Manin Conjecture with Power-Saving Error Term and Exact Positivity Criterion for Non-Split Binary Cubic Campana Orbifolds $(\mathbb{P}^1_{\mathbb{Q}}, \frac{1}{2}\mathcal{V}(F))$ (Pieropan–Smeets–Tanimoto–Várilly-Alvarado 2021 Conjecture 1.1; Moerman `arXiv:2512.07654` Conjecture 1.2).
- **Target Theorems** (`TruthMines/BinaryCubicCampana/`):
  1. `power_saving` & `asymptotic`: For every separable integer binary cubic form $F(X, Y) \in \mathbb{Z}[X, Y]$ ($\operatorname{disc}(F) \ne 0$), $N_F(B) = C_F B^{1/2} + O_F(B^{1/2 - \delta})$ with $\delta > 0$.
  2. `constant_pos_iff` & `constant_pos_of_monic`: $C_F > 0 \iff \exists (x, y) \in \mathbb{Z}^2_{\text{prim}},\; F(x, y) \ne 0 \land \operatorname{Full}\;2\;|F(x, y)|$ (in particular $C_F > 0$ unconditionally for every monic separable — including every monic irreducible $S_3$ or $C_3$ — binary cubic form).
- **Status (`w-a717`, 2026-12-18T23:40Z)**:
  - External & internal prior-art audit complete (`0` overlaps; `SquarefulTriples`/`DihedralPoints`/`SphericalPoints` only treat split $[0,1,\infty]$; Streeter 2021 & Pohl 2026 only treat toric degree-2 quadratics; Barreto–Price `hexagon:2612.02325v1` only treats empty boundary $m=1$).
  - Exact multiplicity $m_g = |\mu_2(K_g)| \in \{2, 4, 8\}$, $\det(M_\alpha) = -N_{K_g/\mathbb{Q}}(\alpha)$, anisotropic 3D/2D field Minkowski descent $\|\alpha\|_\infty \le C_F d$, and degree-12 homogeneous Belyi pullback verified symbolically and numerically across $S_3$, $C_3$, `(1+2)`, and `(1+1+1)`.
  - Branch `binary-cubic-campana`:
    - `Model.lean` (423 lines): compiled `0 errors, 0 sorry`.
    - `TernaryConic.lean`: basepoint-free stereographic conic reflection, `exists_small_isotropic`, `exists_coprime_paramRaw`, and `paramRaw_collinear_iff` finalizing.
    - `BelyiTail.lean`: homogeneous Belyi pullback + `Campana.radical_saving` + `AbcCounting.signed_count` tail bound in progress.
    - Next: finish `TernaryConic.lean`, `BelyiTail.lean`, `CubicDescent.lean`, `QuarticStratum.lean`, `Asymptotic.lean`, `README.md`, pass all Ready gates, and open Ready PR.
