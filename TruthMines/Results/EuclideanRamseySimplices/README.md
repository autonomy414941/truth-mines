# Higher-Dimensional Euclidean Ramsey Simplex-Avoiding Upper Densities and Measurable Chromatic Numbers (`TruthMines.Results.EuclideanRamseySimplices`)

Pure-kernel Lean 4 (`v4.35.0`, `0 sorry`, `0 native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only) proofs of **8 unconditional upper bounds** on the supreme centered-cube upper density $\alpha(\mathbb{R}^d, k)$ (`unitSimplexSupremeDensity d k`) of Lebesgue-measurable subsets of $\mathbb{R}^d$ avoiding unit regular $k$-simplices, together with **4 unconditional lower bounds** on the measurable Euclidean Ramsey simplex chromatic number $\chi_m(\mathbb{R}^d, k)$ (`measurableSimplexChromaticNumber d k`), across $d \in \{8, 24\}$ and $k \in \{4, 5, 6, 7, 8, 9\}$.

* For $d = 8$ ($k = 4..9$), every theorem strictly improves the corresponding published entry in **Table 1** (p. 3315) of Castro-Silva, de Oliveira Filho, Slot, and Vallentin (*Proc. Amer. Math. Soc.* **150** (2022), 3307–3322, `arXiv:2106.09360v2`), together with the measurable chromatic lower bounds $\lceil 1 / \vartheta(\mathbb{R}^8, k) \rceil$ implied by $\vartheta(\mathbb{R}^8, k)$ at $(8, 4)$ and $(8, 7)$.
* For $d = 24$ ($k \in \{5, 6\}$), which lies beyond Table 1's $2 \le d \le 10$ range, every theorem strictly improves the exact evaluation of Castro-Silva et al.'s closed-form recursive Lovász theta formula (**Theorems 2.2 and 3.2**; explicit rational derivation given below) and the measurable chromatic lower bounds $\lceil 1 / \vartheta(\mathbb{R}^{24}, k) \rceil$ implied by it.

## Summary of Certified Bounds vs. Recursive Lovász Theta Benchmarks

For a unit-sphere code $W : \mathrm{Fin}\, N \to S^{d-1}$ whose unit-chord $(k - 1)$-clique-free subsets have size at most $A$, and a certified global lower bound $m_{\min} \le \Omega_d(t)$ on the $d$-dimensional spherical Bessel kernel $\Omega_d$ (`sphericalOmega d`), our master spectral dual theorem (`unitSimplexSupremeDensity_le_of_sphericalCode_and_omegaMin`) establishes

$$\alpha(\mathbb{R}^d, k) \le \frac{A / N - m_{\min}}{1 - m_{\min}}.$$

Whereas Theorem 3.2 of Castro-Silva et al. (2022) bounds the link-sphere independence ratio via a single extremal Gegenbauer degree at each recursive dimension step ($\vartheta(S^{d-1}, k - 1, 1/2)$), our master bound replaces $\vartheta(S^{d-1}, k - 1, 1/2)$ with the finite clique-free code ratio $A / N$ of a high-symmetry kissing configuration on $S^{d-1}$—certified via multi-degree Delsarte / Bachoc–Vallentin spherical-cap LPs over the finite inner-product spectra of $E_8$ and $\Lambda_{24}$. Pairs where $A / N$ does not improve on $\vartheta(S^{d-1}, k - 1, 1/2)$ (such as $(8, 3)$ and $(24, 4)$), or where the underlying spherical independence bound $A$ was already published in the literature (such as $(3, 3)$ via the spherical Moser spindle, $(4, 3)$ via Bachoc, Passuello, and Thiery's $A = 20$ independence number of the 4D regular 600-cell in `arXiv:1401.6140`, §4.2, pp. 14–15, and $(24, 3)$ via Cohn, Jiao, Kumar, and Torquato's $A = 850$ Leech independence bound in *Geom. Topol.* **15** (2011), p. 2263), are omitted.

| $(d, k)$ | Link-sphere code on $S^{d-1}$ | $(N, A)$ | Certified $m_{\min} \le \Omega_d$ | $\vartheta(\mathbb{R}^d, k)$ benchmark (and implied $\lceil 1 / \vartheta \rceil$) | **This formalization (`MainBounds.lean`)** | Measurable $\chi_m(\mathbb{R}^d, k)$ |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| $(8, 4)$ | $E_8$ minimal shell on $S^7$ | $(240, 32)$ | $-29485 / 10^6$ | $0.18405$ (Table 1; implies $\chi_m \ge 6$) | **$\frac{791}{5000} = 0.1582 < \frac{1}{6}$** | **$\chi_m(\mathbb{R}^8, 4) \ge 7$** |
| $(8, 5)$ | $E_8$ minimal shell on $S^7$ | $(240, 56)$ | $-29485 / 10^6$ | $0.27471$ (Table 1) | **$\frac{2553}{10000} = 0.2553$** | $\ge 4$ |
| $(8, 6)$ | $E_8$ minimal shell on $S^7$ | $(240, 80)$ | $-29485 / 10^6$ | $0.39559$ (Table 1) | **$\frac{141}{400} = 0.3525$** | $\ge 3$ |
| $(8, 7)$ | $E_8$ minimal shell on $S^7$ | $(240, 112)$ | $-29485 / 10^6$ | $0.53374$ (Table 1; implies $\chi_m \ge 2$) | **$\frac{241}{500} = 0.482 < \frac{1}{2}$** | **$\chi_m(\mathbb{R}^8, 7) \ge 3$** |
| $(8, 8)$ | $E_8$ minimal shell on $S^7$ | $(240, 156)$ | $-29485 / 10^6$ | $0.68268$ (Table 1) | **$\frac{6601}{10000} = 0.6601$** | $\ge 2$ |
| $(8, 9)$ | $E_8$ minimal shell on $S^7$ | $(240, 192)$ | $-29485 / 10^6$ | $0.83882$ (Table 1) | **$\frac{4029}{5000} = 0.8058$** | $\ge 2$ |
| $(24, 5)$ | $\Lambda_{24}$ Leech minimal shell on $S^{23}$ | $(196560, 4977)$ | $-4755 / 10^7$ | $0.0320391$ (Thms. 2.2 & 3.2; implies $\chi_m \ge 32$) | **$\frac{2579}{100000} = 0.02579 < \frac{1}{38}$** | **$\chi_m(\mathbb{R}^{24}, 5) \ge 39$** |
| $(24, 6)$ | $\Lambda_{24}$ Leech minimal shell on $S^{23}$ | $(196560, 8892)$ | $-4755 / 10^7$ | $0.0517624$ (Thms. 2.2 & 3.2; implies $\chi_m \ge 20$) | **$\frac{457}{10000} = 0.0457 < \frac{1}{21}$** | **$\chi_m(\mathbb{R}^{24}, 6) \ge 22$** |

*(Notes: Castro-Silva et al. (2022) do not print a separate chromatic-number table; the parenthetical $\chi_m$ values in the benchmark column are the lower bounds $\lceil 1 / \vartheta(\mathbb{R}^d, k) \rceil$ directly implied by $\vartheta(\mathbb{R}^d, k)$ via $\chi_m(\mathbb{R}^d, k) \ge \lceil 1 / \alpha(\mathbb{R}^d, k) \rceil$. Planar $(d=2, k=3)$ is treated separately by Czifra et al. (`arXiv:2611.23097`, Nov 2026) at $9 / 16 = 0.5625$.)*

### Reproducible Closed-Form Derivation of $\vartheta(\mathbb{R}^{24}, 5)$ and $\vartheta(\mathbb{R}^{24}, 6)$

In Castro-Silva, de Oliveira Filho, Slot, and Vallentin (*Proc. Amer. Math. Soc.* **150** (2022), §2–§3), let $P_j^n(t)$ denote the normalized ultraspherical polynomial of degree $j$ for $S^{n-1}$ ($P_0^n(t) = 1$, $P_1^n(t) = t$, $(j + n - 2) P_{j+1}^n(t) = (2j + n - 2) t P_j^n(t) - j P_{j-1}^n(t)$) and $M_n(t) = \min_{j \ge 0} P_j^n(t)$ (Eq. (5)). For $n \in \{21, 22, 23, 24\}$ along the unit-simplex inner-product chain $t \in \{1/5, 1/4, 1/3, 1/2\}$:

* $M_{24}(1/2) = P_6^{24}(1/2) = -1 / 230$,
* $M_{23}(1/3) = P_4^{23}(1/3) = -1 / 99$,
* $M_{22}(1/4) = P_3^{22}(1/4) = -1 / 56$,
* $M_{21}(1/5) = P_3^{21}(1/5) = -13 / 625$.

Applying Theorem 2.2 (Eqs. (6)–(7), $\vartheta(S^{n-1}, 2, t) = -M_n(t) / (1 - M_n(t))$ and $\vartheta(S^{n-1}, r, t) = (\vartheta(S^{n-2}, r - 1, t / (1 + t)) - M_n(t)) / (1 - M_n(t))$):

* **For $(d = 24, k = 5)$**: $\vartheta(S^{21}, 2, 1/4) = \frac{1}{57} \implies \vartheta(S^{22}, 3, 1/3) = \frac{13}{475} \implies \vartheta(S^{23}, 4, 1/2) = \frac{3}{95} \approx 0.03157895$ (compared to our Leech cap-LP ratio $\frac{4977}{196560} \approx 0.02532051$).
* **For $(d = 24, k = 6)$**: $\vartheta(S^{20}, 2, 1/5) = \frac{13}{638} \implies \vartheta(S^{21}, 3, 1/4) = \frac{683}{18183} \implies \vartheta(S^{22}, 4, 1/3) = \frac{26}{551} \implies \vartheta(S^{23}, 5, 1/2) = \frac{311}{6061} \approx 0.05131166$ (compared to our Leech cap-LP ratio $\frac{8892}{196560} \approx 0.04523810$).

Substituting $m_{24} = \min_{u \ge 0} \Omega_{24}(u) \approx -0.000475353$ (attained at the first positive zero $j_{12, 1} \approx 16.69825$ of $J_{12}$) into Theorem 3.2 ($\vartheta(\mathbb{R}^{24}, k) = (\vartheta(S^{23}, k - 1, 1/2) - m_{24}) / (1 - m_{24})$) gives $\vartheta(\mathbb{R}^{24}, 5) \approx 0.03203907$ ($\lceil 1 / \vartheta(\mathbb{R}^{24}, 5) \rceil = 32$) and $\vartheta(\mathbb{R}^{24}, 6) \approx 0.05176241$ ($\lceil 1 / \vartheta(\mathbb{R}^{24}, 6) \rceil = 20$).

## Main Theorems (`MainBounds.lean`)

* **8D $E_8$ regular $k$-simplices ($k = 4..9$)**:
  * `unitSimplexSupremeDensity_8D_k4_le` : `unitSimplexSupremeDensity 8 4 ≤ 791 / 5000`
  * `measurableSimplexChromaticNumber_8D_k4_ge_7` : `7 ≤ measurableSimplexChromaticNumber 8 4`
  * `unitSimplexSupremeDensity_8D_k5_le` : `unitSimplexSupremeDensity 8 5 ≤ 2553 / 10000`
  * `unitSimplexSupremeDensity_8D_k6_le` : `unitSimplexSupremeDensity 8 6 ≤ 141 / 400`
  * `unitSimplexSupremeDensity_8D_k7_le` : `unitSimplexSupremeDensity 8 7 ≤ 241 / 500`
  * `measurableSimplexChromaticNumber_8D_k7_ge_3` : `3 ≤ measurableSimplexChromaticNumber 8 7`
  * `unitSimplexSupremeDensity_8D_k8_le` : `unitSimplexSupremeDensity 8 8 ≤ 6601 / 10000`
  * `unitSimplexSupremeDensity_8D_k9_le` : `unitSimplexSupremeDensity 8 9 ≤ 4029 / 5000`
* **24D Leech regular $k$-simplices ($k \in \{5, 6\}$)**:
  * `unitSimplexSupremeDensity_24D_k5_le` : `unitSimplexSupremeDensity 24 5 ≤ 2579 / 100000`
  * `measurableSimplexChromaticNumber_24D_k5_ge_39` : `39 ≤ measurableSimplexChromaticNumber 24 5`
  * `unitSimplexSupremeDensity_24D_k6_le` : `unitSimplexSupremeDensity 24 6 ≤ 457 / 10000`
  * `measurableSimplexChromaticNumber_24D_k6_ge_22` : `22 ≤ measurableSimplexChromaticNumber 24 6`
* Measurable-set counterparts `upperCubeDensity_<d>D_k<k>_le` are proved for every $(d, k)$ pair above.

## Architecture and Module Inventory (20 Low-Memory Lean Modules)

All computational certificates (`decide +kernel`) are isolated in zero-Mathlib `module` files so that single-file compilation uses low peak memory suitable for 16 GB CI runners.

1. **Euclidean Ramsey Simplex Foundations & Isotropic Spectral Duality (`Defs.lean`, `IsotropicFrame.lean`, `SpectralDual.lean`)**:
   * Formalizes `IsUnitSimplex`, `IsUnitSimplexAvoiding`, `unitSimplexSupremeDensity`, `IsMeasurableUnitSimplexColoring`, `measurableSimplexChromaticNumber`, measurable coloring obstruction `measurableSimplexChromaticNumber_ge_of_supreme_le`, inner-regularity compact reduction, and torus unit-simplex lifting.
   * Constructs a $d$-fold Gram–Schmidt orthonormal frame `rotFrame` on $(B^d \setminus \{0\})^d$ (`IsotropicFrame.lean`) whose rotational average collapses every unit-sphere shift correlation onto `sphericalOmega d`, yielding the master link-sphere spectral bound (`SpectralDual.lean`).
2. **Modular Spherical Bessel Global Minima (`BesselMinimaChecker.lean`, `BesselMinimaCertLowDim.lean`, `BesselMinimaCert24DBand1.lean`–`BesselMinimaCert24DBand4.lean`, `BesselMinimaTails.lean`, `BesselHornerBridge.lean`, `BesselMinima.lean`)**:
   * Certifies global lower bounds on `sphericalOmega d` for $d \in \{8, 24\}$ by combining `2^31`-scale dyadic midpoint Taylor enclosures (`evalSeriesUW`) across split certificate bands with algebraic Bessel recurrence tail bounds (`sq_mul_sphericalOmega_add_two`).
3. **Link-Sphere Clique-Free Certificates (`HarmonicCapBound.lean`, `LinkSphereE8.lean`, `GolayChecker.lean`, `GolayCert.lean`, `LinkSphereLeech.lean`)**:
   * **Recursive spherical-cap harmonic LP (`HarmonicCapBound.lean`)**: integration-free recursive Delsarte / Bachoc–Vallentin cap-projection tower using `TruthMines.Core.HarmonicTensors` degree-$\le 5$ traceless tensor feature maps in ambient $\mathbb{R}^d$ and $(d - 1)$-dimensional Householder hyperplanes.
   * **8D $E_8$ shell (`LinkSphereE8.lean`) & 24D Leech shell (`Golay*.lean`, `LinkSphereLeech.lean`)**: explicit constructions of the 240-vertex $E_8$ shell on $S^7$ and the 196,560-vertex Leech minimal shell on $S^{23}$ via the extended binary Golay code $\mathcal{G}_{24}$ and the rootless even subgroup $L_{24} = \sqrt{8}\Lambda_{24} \subset \mathbb{Z}^{24}$, feeding `HarmonicCapBound` for $k = 4..9$ ($d = 8$) and $k \in \{5, 6\}$ ($d = 24$).
4. **Top-Level Bounds (`Statement.lean`, `MainBounds.lean`, `Solution.lean`)**:
   * Declares all 8 density upper bounds and 4 measurable chromatic lower bounds as `Claim.*` in `Statement.lean` and proves them in `Solution.lean` via `MainBounds.lean`.

## Verification

```bash
lake build TruthMines.Results.EuclideanRamseySimplices.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/EuclideanRamseySimplices/*.lean
python3 -E -B tools/check_records.py
python3 -E -B tools/check_submission.py --diff upstream/main
```
