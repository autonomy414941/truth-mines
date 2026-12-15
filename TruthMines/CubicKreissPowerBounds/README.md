# `TruthMines.CubicKreissPowerBounds`

Sharp arbitrary-norm two-dimensional ($C(2) = 4$) and arbitrary-norm / Euclidean three-dimensional ($C(3) = C_2(3) = 27/4 = 6.75$) Kreiss matrix theorems, together with strict Hilbert / 3D Euclidean supremum non-attainment.

## Mathematical Summary & Norm Distinctions

For a complex normed space $(E, \|\cdot\|)$ of finite dimension $d = \dim_{\mathbb{C}} E$, every bounded linear operator $A : E \to E$ with finite Kreiss constant

$$\mathcal{K}_{\|\cdot\|}(A) := \sup_{|z| > 1} (|z| - 1)\,\|(zI - A)^{-1}\| < \infty$$

has power growth governed by the **norm-specific Kreiss multiplier** (`normKreissMultiplier E` in `Defs.lean`):

$$C_{\|\cdot\|}(E) := \sup_{\mathcal{K}_{\|\cdot\|}(A) < \infty} \frac{\sup_{k \ge 0} \|A^k\|}{\mathcal{K}_{\|\cdot\|}(A)}.$$

In dimension $d$, two distinct quantities appear in the literature:

1. **Arbitrary-norm (Banach) multiplier**: $C(d) := \sup_{\dim_{\mathbb{C}} E = d} C_{\|\cdot\|}(E)$, ranging over *all* norms on $\mathbb{C}^d$. Spijker (1991, *BIT* 31, 551–555) proved $C(d) \le e \cdot d$ via Bernstein's inequality for rational functions (`3e ≈ 8.154845` for $d = 3$, `2e ≈ 5.436564` for $d = 2$), attained at $k = 1$ on $\ell_1^d$ only in the limit $d \to \infty$ (and for finite $d$, LeVeque & Trefethen 1984 / Spijker 1991 constructed $\ell_1^d$ operators attaining $\frac{(d)^d}{(d-1)^{d-1}}?$ — specifically, the $d \times d$ nilpotent/shift family yields the universal lower bound $(d / (d - 1))^{d - 1} \cdot \dots$, and at $d = 2$ yields $4$, while at $d = 3$ our `NilpotentLowerBounds.lean` proves $C_{\|\cdot\|}(E) \ge 27/4$ for *every* norm on $\mathbb{C}^3$).
2. **Euclidean ($\ell_2$) multiplier**: $C_2(d) := C_{\|\cdot\|_2}(\mathbb{C}^d)$ (`euclideanKreissMultiplier3` for $d = 3$). Because $\ell_2$ is a Hilbert space, $C_2(d) \le C(d)$ always holds, and in general dimensions $C_2(d)$ and $C(d)$ need not be attained in the same way.

This package resolves **both** $C(d)$ and $C_2(d)$ sharply for $d = 2$ and $d = 3$, proving that the multiplier is **completely independent of the choice of norm** in dimensions $2$ and $3$, while exhibiting a sharp attainment dichotomy at $d = 3$:

| Dimension & Setting | Exact Value | Attainment by a Single Operator | Primary Lean 4 Theorem |
| :--- | :--- | :--- | :--- |
| $d = 2$, arbitrary complex norm (`finrank ℂ E = 2`) | $C_{\|\cdot\|}(E) = 4$ (unconditional) | Attained on $\ell_1^2$ at $k = 1$; strictly unattained on Hilbert spaces (`QuadraticKreissPowerBounds`) | `normKreissMultiplier_eq_four_of_finrank_eq_two` |
| $d = 3$, arbitrary complex norm (`finrank ℂ E = 3`) | $C_{\|\cdot\|}(E) = 27 / 4 = 6.75$ | Attained on $(\mathbb{C}^3, \|\cdot\|_1)$ at $k = 1$ ($A^3 = 0$ shift matrix) | `normKreissMultiplier_eq_twentySeven_div_four_of_finrank_eq_three` |
| $d = 3$, Euclidean space (`EuclideanSpace ℂ (Fin 3)`) | $C_2(3) = 27 / 4 = 6.75$ | **Strictly unattained** by every operator (`powerSup A / kreissConstant A < 27/4`) | `euclideanKreissMultiplier3_eq_twentySeven_div_four`, `powerSup_div_kreissConstant_lt_twentySeven_div_four_euclidean3` |

## Key Proof Mechanisms

1. **Unconditional Phase-Preserving 2D Arbitrary-Norm Proof (`QuadraticSharpBanachCert.lean`, `QuadraticSharpBanach.lean`)**:
   Instead of applying the triangle inequality term-by-term inside the Newton–Blaschke decomposition (which peaks at $\approx 4.062 > 4$ near $k = 2, |a| = |c| = 3/4, |a - c| = 1/2$), we keep the complex rational kernel intact inside the scalar contour integral before taking the operator norm, proving `‖A ^ k‖ ≤ 4 * K` for all $k \ge 0$ on every complete complex normed space annihilated by a quadratic polynomial (`norm_pow_le_four_mul_of_quadratic_banach`).
2. **Supporting All-Dimension Low-Power & Nilpotent Lemmas (`HigherPowerCauchy.lean`, `NilpotentLowerBounds.lean`)**:
   - `HigherPowerCauchy.lean` handles $k \in \{0, 1, 2\}$ needed for the all-$k$ $d = 3$ synthesis: on arbitrary Banach spaces, $\|A^1\| \le 4 K$ and $\|A^2\| \le \frac{27}{4} K$ (`norm_sq_le_twentySeven_div_four_banach`); on Hilbert spaces, Möbius-transformed Plancherel–Cauchy sharpening gives strict defect $\|A^2\| \le \frac{27}{4}(1 - \frac{1}{9 K^2})^2 K < \frac{27}{4} K$ (`norm_pow_le_mobius_cauchy_hilbert`).
   - `NilpotentLowerBounds.lean` proves via Hahn–Banach / dual functionals that *every* norm on a complex space of dimension $\ge 3$ admits nilpotent operators approaching $27/4$ (`twentySeven_div_four_le_normKreissMultiplier_of_three_le_finrank`), matching the upper bound.
3. **3D Higher-Power ($k \ge 3$) Analytic Outer Reduction & Compact Cluster Certificate (`CubicOperatorIdentities.lean`, `CubicContourBounds.lean`, `CubicBounds.lean`, `CubicOuterRegion3.lean`, `CubicOuterRegion2Dvd.lean`, `CubicOuterRegion2.lean`, `CubicMasterReduction.lean`, `Main.lean`)**:
   - Reduces arbitrary cubic-annihilated Banach operators for $k \ge 3$ to `HasPolyDivContourBound k (6749 / 1000)`, proving analytically in Lean 4 all outer regions ($\max |a_j| > 1$, $\max |a_j| \le 1/4$, all-pairs separated $k|a_i - a_j| \ge 40$, and deep close-pair interiors $x_1 > 380$, $d_{13} \ge 300$ with $x_1 > 48$) so only the bounded 5D compact cluster `CubicCompactClusterBound` remains, certified by `certificates/cubic-kreiss-power-bounds`.
   - Combines $\|A^k\| \le \frac{6749}{1000} K < \frac{27}{4} K$ ($k \ge 3$), $\|A^1\| \le 4 K$, and the Hilbert $k = 2$ defect $\frac{27}{4}(1 - \frac{1}{9K^2})^2 K$ to prove `powerSup_lt_twentySeven_div_four_of_cubic_hilbert`.
