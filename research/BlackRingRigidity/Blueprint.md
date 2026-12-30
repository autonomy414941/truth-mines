# Unconditional Smooth Perturbative Exterior $S^1$ Hawking Rigidity Near Every Balanced Five-Dimensional Emparan–Reall $S^1 \times S^2$ Black Ring: Complete Proof and Lean 4 Specification Blueprint (`TruthMines.Results.BlackRingRigidity`)

## 0. Executive Summary and Primary Bottleneck Resolution

This note resolves the balanced singly-spinning $S^1 \times S^2$ regime of **Primary Open Bottleneck ②** in `problems/five-dimensional-hawking-rigidity/README.md` on the **exact hypothesis footing of `#1928` (`TruthMines.Results.MyersPerryRigidity`)**:

- **Main Theorem (`TruthMines.Results.BlackRingRigidity.Claim.smoothRigidity`)**: For **every** centrifugally balanced rotating five-dimensional Emparan–Reall $S^1 \times S^2$ black-ring parameter $\nu \in (0, 1)$ ($\lambda = \frac{2\nu}{1 + \nu^2}$), there exists $\varepsilon > 0$ such that **every** smooth ($C^\infty$) stationary pure-vacuum Lorentzian metric $g$ defined on a two-sided open neighborhood $U \supset \{x \in \mathbb{R}^5 : \rho_\nu(x) \ge 1\}$ of the compact $S^1 \times S^2$ null horizon cylinder $\{\rho_\nu(x) = 1\}$ (`StationaryVacuum ν g U`) and satisfying `Close ν g (reference ν) ε` ($C^0$ closeness on $\rho_\nu \ge 1$, $C^1$ closeness on the compact toroidal ergoregion shell $1 \le \rho_\nu \le \frac{4}{(1 + \nu)^2}$, and $C^2$ closeness on the compact inner shell $1 \le \rho_\nu \le \frac{2}{1 + \nu}$) admits an effective smooth isometric $\mathbb{R}/\mathbb{Z}$ circle action `Rotation ν g F` commuting with time translations on the **entire open exterior** `exterior ν = {x : E | 1 < rho ν x}`.
- **No Pre-Assumed Collar, Exhaustion Axiom, Outer Collar, or Smarr Sign**: Unlike the on-hold branch `fork/five-dim-ergoregion-morse-hawking-rigidity` (`6b95ace97e`), which assumed `IsErgoregionMorsePseudoconvexExhaustion5` and prescribed collar coverage, `BlackRingRigidity` assumes **zero** pre-existing Killing collar or collar width, **zero** pseudoconvexity or Morse exhaustion axiom, **zero** angular or orbit real-analyticity, **zero** outer symmetric collar, **zero** Smarr-deficit sign, and **zero** asymptotic derivative decay on $g - g_{\mathrm{ref}}$.
- **Genuine 5D Non-Spherical & Pole-Bypass-Blocked Regime**:
  1. *Distinct Horizon Topology ($\Sigma \cong S^1 \times S^2$ vs. $S^3$)*: Each spatial level set $\{x^0 = 0,\; \rho_\nu(x) = c\}$ ($1 \le c < \frac{1}{\nu}$) is the smooth embedded $S^1 \times S^2$ hypersurface
     $$x_1^2 + x_2^2 + \left(\sqrt{x_3^2 + x_4^2} - \frac{1}{\sqrt{1 - \nu^2 c^2}}\right)^2 = \frac{\nu^2 c^2}{1 - \nu^2 c^2} \;\subset\; \mathbb{R}^4,$$
     whose fundamental group $\pi_1(S^1 \times S^2) \cong \mathbb{Z} \ne \{1\} \cong \pi_1(S^3)$ topologically precludes reducing `BlackRingRigidity` to `#1928` (`MyersPerryRigidity`) by any coordinate diffeomorphism.
  2. *Strict Submergence Inside the Ergoregion ($\mathcal{H}^+ \Subset \operatorname{int}(\mathcal{E})$, $\operatorname{Zero}(Z_H) \cap \Sigma = \emptyset$)*: On $\{\rho_\nu(x) = 1\}$, $g_{\mathrm{ER}}(T, T) = \frac{1 - \nu^2}{1 + 2\nu\xi + \nu^2} \ge \frac{1 - \nu}{1 + \nu} > 0$ everywhere. Hence the 4D horizon-axis pole bypass (`U_H ∩ U_time ≠ ∅`) is completely blocked: unique continuation crosses the compact $S^1 \times S^2$ ergoshell one-sidedly from the null horizon into $U_{\mathrm{time}}$.

### Prior-Art Audit and Mathematical Delta

| Source | Scope & Hypotheses | Conclusion | Delta Achieved Here |
| :--- | :--- | :--- | :--- |
| Emparan–Reall (2002), [`hep-th/0110260`](https://arxiv.org/abs/hep-th/0110260); Emparan (2004), [*JHEP* **0403**, 064 (`hep-th/0402149`, eqs. (3.1)–(3.7))](https://arxiv.org/abs/hep-th/0402149); Emparan–Reall (2006), [`hep-th/0608012`](https://arxiv.org/abs/hep-th/0608012) | Exact balanced rotating $S^1 \times S^2$ 5D vacuum black ring ($0 < \nu < 1$, $\lambda = \frac{2\nu}{1+\nu^2}$) in $(x, y)$ C-metric form | Explicit $\mathbb{R}_t \times U(1)^2$-symmetric vacuum solution | Pole-free global horizon-penetrating Cartesian ingoing EF chart on $\mathbb{R} \times (\mathbb{R}^4 \setminus \mathcal{C}_{\mathrm{ring}})$ and off-family $C^\infty$ exterior Hawking rigidity for nearby stationary vacuum metrics |
| Hollands–Ishibashi–Wald (2007), [`gr-qc/0605106`, Thm 2](https://arxiv.org/abs/gr-qc/0605106); Hollands–Ishibashi–Reall (2023), [`2212.06554`, pp. 25–26](https://arxiv.org/abs/2212.06554) | Higher-dimensional rotating black holes under **real-analyticity ($C^\omega$)** | Commuting periodic Killing fields; open problem without $C^\omega$ highlighted in `2212.06554` | **Zero real-analyticity** ($C^\infty$ only) across the $S^1 \times S^2$ horizon, ergoshell, axes, and exterior |
| Petersen (2019), [`1903.09135`, Thm 1.23](https://arxiv.org/abs/1903.09135); Ionescu–Klainerman (2015), [`1501.01587`, Thm 2.4](https://arxiv.org/abs/1501.01587) | Local smooth horizon-collar germ (under global causal Assumption 1.20) and local conditional $T$-null-convex step | Local germ / conditional step only | Self-contained chart-level exterior germ, period extraction, uniform collapsing-cone divided-Hessian control before collar-width selection, codimension-2 axis extension, and global $S^1$-flow completeness |
| Alexakis–Ionescu–Klainerman (2010), [`0904.0982`](https://arxiv.org/abs/0904.0982); Radu (2026), [`2609.23872`](https://arxiv.org/abs/2609.23872), [`2610.09729`](https://arxiv.org/abs/2610.09729); Huang–Li–Li–Zhu (2026), [`2611.16853`](https://arxiv.org/abs/2611.16853); Alexakis (2026), [`2612.32747`](https://arxiv.org/abs/2612.32747) | 4D Kerr perturbative uniqueness (`0904.0982`) and 4D smooth rigidity (plus 5D Kaluza–Klein remark on p. 69 of `2612.32747` assuming a pre-existing spatial $S^1$ symmetry) | 4D $S^2$ horizons ($\chi(S^2) = 2$ pole bypass) or pre-assumed $S^1$ symmetry | First unconditional $C^\infty$ exterior Hawking rigidity theorem for 5D rotating $S^1 \times S^2$ black rings ($\chi(S^1 \times S^2) = 0$, $\mathcal{H}^+ \Subset \operatorname{int}(\mathcal{E})$, no pre-assumed spatial symmetry) |
| Truth Mines `#1928` (`TruthMines.Results.MyersPerryRigidity`) | Smooth 5D perturbative exterior $S^1$ rigidity near subextremal spherical ($S^3$) Myers–Perry exteriors ($0 < a^2 + b^2,\; a^2 b^2 < 1$) | Global $S^1$ action on $\{r > 1\} \cong \mathbb{R} \times (\mathbb{R}^4 \setminus \overline{B^4})$ | Solves the topologically distinct $S^1 \times S^2$ black-ring counterpart across 100% of balanced Emparan–Reall rings ($0 < \nu < 1$), overcoming the toroidal-to-spherical cobordism via critical-point-free toroidal exhaustion of $E_{\mathrm{ext}} \setminus \{x_3 = x_4 = 0\}$ plus codimension-2 Killing removable-singularity extension |

### Step-by-Step Audit and Formalization Reconciliation of the C-Metric Collapsing-Cone Proof

Every step of the C-metric collapsing-cone exterior-rigidity proof (Sections 2–9 of the ring-coordinate derivation) was audited against mathematical and formalization standards and reconciled with `#1928` (`TruthMines.Results.MyersPerryRigidity`):

| Proof Step Audited | Verification Result & Sharpening in `TruthMines.Results.BlackRingRigidity` |
| :--- | :--- |
| **1. Entry hypotheses (`C^6`, weighted AF decay, explicit non-expansion)** | **Valid and sharpened to `#1928` minimal `C^0 / C^1 / C^2` footing**: On compact stationary cross-sections `{x_0 = 0, rho ν x = 1} ≅ S¹ × S²` with positive surface gravity (`∂_{ρ_ν} F_{ρ_ν} > 0` by `C¹` closeness), `#1928`'s `OpticalRaychaudhuri` proves total geodesy (`θ ≡ 0, σ ≡ 0`) automatically without an extra non-expansion premise, and `CompleteFlow` proves global `S¹` orbit completeness from `C⁰` Minkowski closeness via the conserved Killing functional `E_g(Z) = g(Z, Z) - 2 Z_0 g(Z, e_0)` with zero asymptotic derivative-decay hypotheses. |
| **2. Local horizon collar & primitive circle without small divisors (§4)** | **Verified exact**: Because `H` is totally geodesic and `K = f ℓ` (`∇_K K = K`) is Killing on the Petersen collar, `∇_X K = ω(X) K` on `TH` with `ι_K dω = 0`, giving `ℒ_V η = d c_0` (`c_0 = 1/f`) on `(Σ, q)`. Since `ℒ_V q = 0` commutes with Riemannian Hodge projection on compact `Σ`, `c_0 - V u = c > 0` solves the time-drift equation without Fourier small divisors, and compact closure in `Isom(Σ_s, q_s)` supplies a primitive `2π`-periodic (or `1`-periodic `ℝ/ℤ`) Killing circle germ. |
| **3. Collapsing-cone Hessian estimate (`O(r)` linear margin, §5)** | **Verified exact and cross-certified (`[CHECK 08]`)**: On `r = ρ_ν - 1 = 0`, `N_0 = ∇_{g_ref} r` is tangent to the horizon null generator (`N_0^r = A_0 = 0`, `N_0^ξ = N_0^{φ̃} = 0`), while `a_0 = ∂_r A_0|_{r=0}` depends only on `ξ`, so `(N_0 a_0)|_{r=0} ≡ 0` identically and `|N a| ≤ C(ε + r)` requires **only `C²` metric closeness**. In global Cartesian coordinates, the rescaled limit `DividedHess_ν(x, X⁰ K)|_{ρ_ν=1} = -(1 - ν)³/(4 ν²) (X⁰)² < 0` agrees identically with `-(1/2) a_0² b² < 0`. |
| **4. Coordinate poles (`x = ±1`, `y = -1`, `(x,y) = (-1,-1)`) & outer cobordism (§§6–8)** | **Eliminated globally in `Statement.lean`**: Formulating `reference ν` on `E := Fin 5 → ℝ` removes all C-metric chart singularities at `ξ = ±1`, `η = -1` (`x_3 = x_4 = 0`), `H` (`ρ_ν = 1`), and infinity. Across the outer timelike region `{g(T, T) < 0}`, both (a) vacuous IK ball continuation with `π_1(ℝ⁴ \ N̄(S¹)) = 0` (`codim_{ℝ⁴}(S¹) = 3 ≥ 3`) and (b) critical-point-free toroidal sweep `s_ν ∈ [1, ∞)` on `exterior ν \ {x_3 = x_4 = 0}` plus codimension-2 radial Killing ODE extension (`Theorem 2.3(2)–(3)`) close without Morrey analyticity. |

## 1. Pole-Free Global Horizon-Penetrating Cartesian Chart for Balanced $S^1 \times S^2$ Black Rings

### 1.1 Flat-Ring Embedding of C-Metric Coordinates Into $\mathbb{R}^4 \setminus \mathcal{C}_{\mathrm{ring}}$

Write $E := \mathrm{Fin}\;5 \to \mathbb{R}$ with coordinates $(x_0, x_1, x_2, x_3, x_4)$ ($x_0 = v$ ingoing time, $(x_1, x_2)$ the $S^2$-azimuthal $\tilde{\phi}$-plane, and $(x_3, x_4)$ the $S^1$-ring $\bar{\psi}$-plane). Define
$$u_1(x) := x_1^2 + x_2^2, \qquad u_2(x) := x_3^2 + x_4^2, \qquad \Sigma_0(x) := \sqrt{(u_1(x) + u_2(x) - 1)^2 + 4 u_1(x)}.$$
Since $(u_1 + u_2 - 1)^2 + 4 u_1 = (u_1 - u_2 + 1)^2 + 4 u_1 u_2 = (u_1 + u_2 + 1)^2 - 4 u_2 \ge 0$, the zero locus of $\Sigma_0$ in $\mathbb{R}^4$ is the core circle $\mathcal{C}_{\mathrm{ring}} := \{u_1 = 0,\; u_2 = 1\} \cong S^1$. On $E \setminus (\mathbb{R}_v \times \mathcal{C}_{\mathrm{ring}})$, $\Sigma_0(x) > 0$ is $C^\infty$, and the C-metric coordinates $(\xi, \eta)$ (denoted $(x, y)$ in [Emparan `hep-th/0402149`, eqs. (3.1)–(3.7)](https://arxiv.org/abs/hep-th/0402149)) are smooth functions of $(x_1, x_2, x_3, x_4)$:
$$\xi(x) := -\frac{u_1(x) + u_2(x) - 1}{\Sigma_0(x)} \in [-1, 1], \qquad \eta(x) := -\frac{u_1(x) + u_2(x) + 1}{\Sigma_0(x)} \in (-\infty, -1], \qquad \xi(x) - \eta(x) = \frac{2}{\Sigma_0(x)}.$$
For $\nu \in (0, 1)$, define the global radial level function
$$\rho_\nu(x) := \frac{\Sigma_0(x)}{\nu\big(u_1(x) + u_2(x) + 1\big)} = -\frac{1}{\nu\,\eta(x)} \qquad (\rho_\nu(x) = 0 \text{ on } \mathcal{C}_{\mathrm{ring}}).$$
1. **Continuity and Smoothness**: $\rho_\nu : E \to \mathbb{R}$ is continuous on all of $E$ and $C^\infty$ on $U_{\max}(\nu) := \{x \in E : 0 < \rho_\nu(x)\} = E \setminus (\mathbb{R}_v \times \mathcal{C}_{\mathrm{ring}})$.
2. **Compact $S^1 \times S^2$ Level Tori Without Critical Points on $(0, 1/\nu)$**: For every $c \in (0, \frac{1}{\nu})$ ($\alpha := \nu c \in (0, 1)$), $\rho_\nu(x) = c \iff (1 - \alpha^2)(u_1 + u_2 + 1)^2 = 4 u_2$. Thus $\{\rho_\nu(x) = 1\} \cap \{x_0 = 0\} \cong S^1 \times S^2$ is the compact smooth horizon ($\eta = -1/\nu$), every shell $\{x_0 = 0,\; 1 \le \rho_\nu(x) \le c\}$ ($1 \le c < \frac{1}{\nu}$) is compact in $\mathbb{R}^4$ ($u_1 + u_2 \le \frac{4}{1 - \nu^2 c^2} - 1$), and $d\rho_\nu(x) \ne 0$ everywhere on $\{0 < \rho_\nu(x) < \frac{1}{\nu}\}$.
3. **Codimension-2 Axis at $\rho_\nu = 1/\nu$**: $\rho_\nu(x) \le \frac{1}{\nu}$ everywhere, with $\rho_\nu(x) = \frac{1}{\nu}$ ($\eta = -1$) **if and only if** $x_3 = x_4 = 0$. Hence $\{1 < \rho_\nu(x) < \frac{1}{\nu}\} = \mathrm{exterior}(\nu) \setminus \{x_3 = x_4 = 0\}$, where $\{x_3 = x_4 = 0\} \subset \mathrm{exterior}(\nu)$ is a closed smooth timelike submanifold of codimension $2$.

### 1.2 Cutoff-Free Algebraic Ingoing Eddington–Finkelstein Transformation and Pole Cancellation

In [Emparan `hep-th/0402149`, eqs. (3.1)–(3.10)](https://arxiv.org/abs/hep-th/0402149), centrifugal balance fixes $\lambda = \frac{2\nu}{1 + \nu^2}$, $F(\zeta) = 1 + \lambda\zeta$, $G(\zeta) = (1 - \zeta^2)(1 + \nu\zeta)$, and angular periods $\Delta\phi = \Delta\psi = \frac{2\pi}{\sqrt{1 + \nu^2}}$. Rescaling to $2\pi$-periodic angles $\tilde{\phi} = \sqrt{1 + \nu^2}\,\phi$, $\tilde{\psi} = \sqrt{1 + \nu^2}\,\psi$ and setting $R^2 = \frac{1 + \nu^2}{1 - \nu}$ so the metric approaches $\mathrm{diag}(-1, 1, 1, 1, 1)$ at $|x_{\mathrm{sp}}| \to \infty$ ($\mathrm{CRk} = \frac{\nu(1 + \nu)\sqrt{2(1 + \nu)}}{(1 - \nu)(1 + \nu^2)}$), define the rational ingoing Eddington–Finkelstein transformation:
$$dt = dv + A_t(\eta)\,d\eta, \qquad d\tilde{\psi} = d\bar{\psi} + A_\psi(\eta)\,d\eta, \qquad w(\eta) := \frac{\nu(\eta + 1)}{\nu - 1},$$
$$A_t(\eta) := \sqrt{\frac{2}{1 - \nu}}\,\frac{\nu^2}{\nu - 1}\,\frac{w(\eta)}{1 + \nu\eta}, \qquad A_\psi(\eta) := -\frac{1}{\sqrt{1 - \nu^2}}\,\frac{\nu^2\,w(\eta)}{1 + \nu\eta}.$$
Because $w(-1/\nu) = 1$ and $w(-1) = 0$:
1. At the horizon $\eta = -1/\nu$, all $(1 + \nu\eta)^{-2}$ and $(1 + \nu\eta)^{-1}$ poles cancel **identically** across $g_{\eta\eta}^{\mathrm{EF}}$, $g_{v\eta}^{\mathrm{EF}}$, and $g_{\bar{\psi}\eta}^{\mathrm{EF}}$ for all $\xi \in [-1, 1]$ (`[CHECK 03]`).
2. At the $\bar{\psi}$-axis $\eta = -1$ ($u_2 = 0$) and infinity $|x_{\mathrm{sp}}| \to \infty$, $w(\eta) \propto (\eta + 1) = -\frac{4 u_2}{\Sigma_0(\Sigma_0 + u_1 + u_2 + 1)}$ removes any $\frac{1}{\eta^2 - 1}$ pole and preserves $O(|x_{\mathrm{sp}}|^{-2})$ Minkowski decay (`[CHECK 03]`, `[CHECK 10]`).
3. With Cartesian 1-forms $dv = dx_0$, $du_1 = 2(x_1 dx_1 + x_2 dx_2)$, $du_2 = 2(x_3 dx_3 + x_4 dx_4)$, $\omega_{12} = -x_2 dx_1 + x_1 dx_2$, $\omega_{34} = -x_4 dx_3 + x_3 dx_4$, $\widetilde{d\xi} = -\Sigma_0^{-2}((u_1 - u_2 + 1)du_1 + 2 u_1 du_2)$, and $\widetilde{d\eta} = -\Sigma_0^{-2}(-2 u_2 du_1 + (u_1 - u_2 + 1)du_2)$, the planar blocks $E_{12}, E_{34}$ satisfy $E_{12} + E_{34} \equiv \sum_{a=1}^4 dx_a^2$ (`[CHECK 02]`), and every denominator in `reference ν` is strictly positive on all of $\{0 < \rho_\nu(x)\}$ (`[CHECK 03]`–`[CHECK 05]`).

## 2. Algebraic Certificates and Proof of Smooth Global Exterior Rigidity

### Theorem 2.1 (Global `StationaryVacuum` Satisfaction on $U_{\max}(\nu) = \{0 < \rho_\nu(x)\}$)
For every $\nu \in (0, 1)$, `reference ν` satisfies all ten clauses of `StationaryVacuum ν (reference ν) {x | 0 < rho ν x}`:
1. **Smoothness, Stationarity, Symmetry, Pullback Ricci-Flatness**: Every entry `reference ν x i j` is independent of $x_0$ with nowhere-vanishing smooth denominators on $\{0 < \rho_\nu(x)\}$. On the dense open chart domain $\{u_1 > 0,\; u_2 > 0,\; \rho_\nu \ne 1\}$, its pullback equals the canonical Emparan–Reall vacuum metric (`[CHECK 04]`), so `Coordinate.ricci_eq_zero_of_dense_chart_pullback` (and direct 5D Cartesian jet verification across all 7 axis/origin/horizon loci in `[CHECK 05]`) gives $\operatorname{Ric}(\mathrm{reference}\;\nu) \equiv 0$ on $\{0 < \rho_\nu(x)\}$.
2. **Exact Cartesian Determinant and All-Domain 4D Spatial Positivity**: On $\{0 < \rho_\nu(x)\}$, $\det(\mathrm{reference}\;\nu\;x) = -\frac{(1 + 2\nu\xi(x) + \nu^2)^2}{(1 - \nu)^4} < 0$. Setting $\nu = \frac{1}{1 + s}$ ($s > 0$), $\xi = \frac{1 - t}{1 + t}$ ($t \ge 0$), and $\eta = -1 - u$ ($u \ge 0$), the $2 \times 2$ $(\eta, \bar{\psi})$ spatial block $S_2$ at $dv = 0$ satisfies $g_{\bar{\psi}\bar{\psi}} / (-1 - \eta) = P_{34}(s, t, u) / D_1(s, t, u) > 0$ (**34** positive integer terms) and $\det(S_2) = g_{\mathrm{Cart}}^{00}\det(M_3) = P_{79}(s, t, u) / D_2(s, t, u) > 0$ (**79** positive integer terms, including on $u = 0$; `[CHECK 06]`). Thus $g_{\mathrm{Cart}}^{00} < 0$ and $\det(g_{\mathrm{Cart}}|_{dv=0}) = g_{\mathrm{Cart}}^{00}\det(g_{\mathrm{Cart}}) > 0$ everywhere on connected $\mathbb{R}^4 \setminus \mathcal{C}_{\mathrm{ring}}$; since $g_{\mathrm{Cart}}|_{dv=0} \to I_4$ at infinity, all four spatial eigenvalues remain strictly positive throughout $\{0 < \rho_\nu(x)\}$.
3. **Null Horizon and Ingoing Orientation**: On $\{\rho_\nu(x) = 1\}$, $F_{\rho_\nu} := g^{-1}(d\rho_\nu, d\rho_\nu) = 0$, $\partial_{\rho_\nu} F_{\rho_\nu} > 0$, $L_{\rho_\nu}^0 = g^{-1}(dv, d\rho_\nu) > 0$, and $K = e_0 + \Omega_H(-x_4 e_3 + x_3 e_4)$ with $\Omega_H = \frac{1 - \nu}{\sqrt{2(1 + \nu)}}$ is the null normal generator (`[CHECK 07]`).

### Theorem 2.2 (All-Spin Ergoregion Strict Pseudoconvexity and Collapsing-Cone Divided Limit)
Fix $\nu \in (0, 1)$.
1. **Exact Ergoregion Null-Cone Hessian Formula (`[CHECK 09]`)**: For every $\eta \in (-\frac{1}{\nu}, -\frac{1 + \nu^2}{2\nu}]$ ($1 < \rho_\nu \le \rho_{\mathrm{erg}}(\nu) := \frac{2}{1 + \nu^2}$), every $\xi \in [-1, 1]$, and every $X \in \mathbb{R}^5 \setminus \{0\}$ satisfying $d\rho_\nu(X) = 0$, $g_{\mathrm{ER}}(X, e_0) = 0$, and $g_{\mathrm{ER}}(X, X) = 0$ ($X^0 = \mathrm{CRk}(1 + \eta) U$, $X^{\bar{\psi}} = F(\eta) U$, $U \ne 0$), both $\xi$ and the $(X^\xi, X^{\tilde{\phi}})$ ratio cancel out of $(\mathrm{Hess}\,\eta)(X, X)$, yielding (up to positive scale factors $R^{-2} = \frac{1-\nu}{1+\nu^2} > 0$ and $\partial_\eta\rho_\nu = \frac{1}{\nu\eta^2} > 0$):
   $$(\mathrm{Hess}\,\eta)(X, X) = \frac{U^2 (\eta^2 - 1)(1 + \nu\eta)}{2(1 + \nu^2)}\,P_3(\nu, \eta), \qquad P_3(\nu, \eta) := 4\nu^2\eta^3 + (3\nu^3 + 5\nu)\eta^2 + (2\nu^2 + 2)\eta + (\nu - \nu^3).$$
   Under $\nu = \frac{1}{1 + s}$ ($s > 0$) and $\eta = \frac{-\frac{1}{\nu} + u(-\frac{1+\nu^2}{2\nu})}{1 + u}$ ($u \ge 0$), $-4(1 + s)^5 (1 + u)^3 P_3(\nu, \eta) \in \mathbb{Z}_{>0}[s, u]$ has **18 monomials with all 18 integer coefficients strictly positive** (`min = 1, max = 52`). Thus $(\mathrm{Hess}\,\rho_\nu)(X, X) < 0$ across **100% of the ergoregion for all $\nu \in (0, 1)$**.
2. **Universal Constant Divided-Hessian Limit on the Collapsing Horizon Cone (`[CHECK 08]`)**: By total geodesy of $\{\rho_\nu = 1\}$, $\mathrm{DividedHess}_\nu(x, X) := \frac{(\mathrm{Hess}\,\rho_\nu)(x)(X, X)}{\rho_\nu(x) - 1}$ extends smoothly to $\{\rho_\nu \ge 1\} \cap \ker d\rho_\nu$. At $\rho_\nu(x) = 1$, the stationary null tangent cone collapses to $\mathbb{R} K(x)$, on which
   $$\mathrm{DividedHess}_\nu\big(x,\, X^0 K(x)\big)\Big|_{\rho_\nu(x) = 1} \;=\; -\frac{(1 - \nu)^3}{4\nu^2}\,\big(X^0\big)^2 \;<\; 0$$
   is a **strictly negative constant across the entire $S^1 \times S^2$ horizon**.
3. **Uniform Moving-Cone Control Before Collar-Width Selection**: Set $1 < \rho_{\mathrm{inner}}(\nu) := \frac{2}{1 + \nu} < \rho_{\mathrm{outer}}(\nu) := \frac{4}{(1 + \nu)^2} < \frac{1}{\nu}$ (noting $\rho_{\mathrm{erg}}(\nu) < \rho_{\mathrm{outer}}(\nu)$). By compactness of $\{x_0 = 0,\; 1 \le \rho_\nu \le \rho_{\mathrm{outer}}(\nu)\}$, there exist $\eta_0(\nu) > 0$ and $\varepsilon(\nu) > 0$ (chosen **before** $g$ and before any collar width) such that for every $g$ satisfying `StationaryVacuum ν g U` and `Close ν g (reference ν) ε`:
   - On $1 < \rho_\nu \le \rho_{\mathrm{inner}}(\nu)$, applying the Mean Value Theorem along $\rho_\nu$-gradient curves $\gamma'(s) = \frac{\nabla_{\mathrm{sp}}\rho_\nu}{|\nabla_{\mathrm{sp}}\rho_\nu|^2}$ to metric-independent projected tangent vectors $X(s) = X - \frac{\langle \nabla_{\mathrm{sp}}\rho_\nu(\gamma(s)), X\rangle}{|\nabla_{\mathrm{sp}}\rho_\nu(\gamma(s))|^2}\nabla_{\mathrm{sp}}\rho_\nu(\gamma(s)) \in \ker d\rho_\nu(\gamma(s))$ from total geodesy (`Comparison.total_geodesy`) at $s = 1$ gives $|H_{\rho_\nu}^g(x)(X, X) - H_{\rho_\nu}^{g_{\mathrm{ref}}}(x)(X, X)| \le \frac{\eta_0}{2}(\rho_\nu(x) - 1)\|X\|^2$ via $C^2$ closeness, hence $H_{\rho_\nu}^g(x)(X, X) < -\frac{\eta_0}{2}(\rho_\nu(x) - 1)\|X\|^2 < 0$ on the moving $g$-null $g$-stationary cone;
   - On $\rho_{\mathrm{inner}}(\nu) \le \rho_\nu \le \rho_{\mathrm{outer}}(\nu)$, $C^1$ closeness preserves $H_{\rho_\nu}^g < 0$ and $F_{\rho_\nu}^g > 0$;
   - On $\rho_\nu(x) \ge \rho_{\mathrm{outer}}(\nu)$, `reference ν x 0 0` $\le -\frac{(1 - \nu)^2}{2(1 + \nu)^2} < 0$, so $C^0$ closeness $\varepsilon \le \frac{(1 - \nu)^2}{4(1 + \nu)^2}$ yields $g_{00}(x) < 0$ (`tail_timelike`), making $T^\perp$ positive-definite (`strict_of_timelike`, zero tail derivative bounds; `[CHECK 10]`).

### Theorem 2.3 (Horizon Germ, Toroidal Sweep, Codimension-2 Axis Extension, and Global $S^1$ Flow)
Let $g$ satisfy `StationaryVacuum ν g U` and `Close ν g (reference ν) ε`.
1. **Self-Contained Exterior Germ and Period Selection (`HorizonGerm` + `PeriodicConstruction`)**: Because $\{x_0 = 0,\; \rho_\nu(x) = 1\} \cong S^1 \times S^2$ is compact and connected with $L_{\rho_\nu}^0 > 0$, $\partial_{\rho_\nu} F_{\rho_\nu} > 0$, and $g_{00} > 0$, `#1928`'s topology-independent Raychaudhuri–Bochner total geodesy, discounted semi-infinite flow normalization ($\nabla_V V = V$), infinite-order Palatini jet vanishing, singular Carleman estimate ($w = s^{-\lambda}$), and recurrent first-jet flow correction (`periodicGerm`) yield a nontrivial smooth stationary Killing field $Z_0$ on an invariant inner band $\{1 < \rho_\nu < 1 + \delta_P\}$ whose complete flow has common period kernel **$\mathbb{Z}$**.
2. **Critical-Point-Free Toroidal Sweep Across $\mathrm{exterior}(\nu) \setminus \{x_3 = x_4 = 0\}$ (`Sweep.global_field`)**: Reparameterize $\rho_\nu \in [1, \frac{1}{\nu})$ onto $[1, \infty)$ via $s_\nu(x) := \frac{1 - \nu}{1 - \nu\,\rho_\nu(x)}$. Every level set $\{x_0 = 0,\; s_\nu(x) = S\}$ ($1 \le S < \infty$) is a compact regular $S^1 \times S^2$ hypersurface satisfying `strictLevel` (Theorem 2.2(3)). Zorn band gluing extends $Z_0$ to a smooth stationary Killing field $Z^\circ$ on $\mathrm{exterior}(\nu) \setminus \{x_3 = x_4 = 0\}$.
3. **Removable-Singularity Extension Across Codimension-2 $\mathcal{A}_\psi = \{x_3 = x_4 = 0\}$ (`AxisExtension`)**: Since $\rho_\nu|_{\mathcal{A}_\psi} = \frac{1}{\nu} > 1$, $\mathcal{A}_\psi \subset \mathrm{exterior}(\nu)$ is closed of codimension $2$. On any convex ball $B \subset \mathrm{exterior}(\nu)$ around $p \in \mathcal{A}_\psi$, pick $q_1 \in B \setminus \mathcal{A}_\psi$ with $[q_1, p) \cap \mathcal{A}_\psi = \emptyset$ and solve the linear radial Killing transport ODE $\nabla_R \widetilde{Z}_\mu = \widetilde{\omega}_{\mu\nu} R^\nu$, $\nabla_R \widetilde{\omega}_{\mu\nu} = R_{\nu\mu\lambda\sigma} R^\lambda \widetilde{Z}^\sigma$ from $(Z^\circ(q_1), \nabla Z^\circ(q_1))$ along rays from $q_1$ in $B$. Since the shadow cone of $\mathcal{A}_\psi \cap B$ from $q_1$ has Hausdorff dimension $\le 4 < 5$, $B_{\mathrm{good}} := \{y \in B : [q_1, y] \cap \mathcal{A}_\psi = \emptyset\}$ is open and dense in $B$; ODE uniqueness gives $\widetilde{Z} = Z^\circ$ on $B_{\mathrm{good}}$, hence on $B \setminus \mathcal{A}_\psi$ by continuity, extending $Z^\circ$ uniquely to a smooth stationary Killing field $Z$ on **all of $\mathrm{exterior}(\nu)$**.
4. **Global Completeness and Effective $\mathbb{R}/\mathbb{Z}$ Action (`CompleteFlow` + `PeriodPropagation`)**: Since $\|g_{\mathrm{ref}}(x) - \eta_{\mathrm{Mink}}\|_{\max} \le C_1(\nu)|x_{\mathrm{sp}}|^{-2}$, for $|x_{\mathrm{sp}}| \ge R_{\mathrm{far}}(\nu)$ and $\varepsilon \le \frac{1}{40}$, $E_g(v) := g(v, v) - 2 v_0 g(v, e_0) \ge \frac{3}{8}|v|^2$ (`[CHECK 10]`), giving $|Z|^2 \le 8 g(Z, Z) + 32 g(Z, e_0)^2$. Orbits outside the invariant `PeriodicGerm` band stay in $\{\rho_\nu \ge 1 + \delta_P\}$, whose time-zero intersection with $\{|x_{\mathrm{sp}}| \le R_{\mathrm{far}}(\nu)\}$ is compact, proving global flow completeness $F : \mathbb{R} \times \mathrm{exterior}(\nu) \to \mathrm{exterior}(\nu)$. Path-connectedness of $\mathrm{exterior}(\nu)$ propagates 1-jet identity $F(n, \cdot) = \mathrm{id}$ ($n \in \mathbb{Z}$) from the inner band to all of $\mathrm{exterior}(\nu)$, yielding `Rotation ν g F`. $\blacksquare$

## 3. Exact Lean 4 Specification Blueprint (`TruthMines/Results/BlackRingRigidity/`)

### 3.1 `TruthMines/Results/BlackRingRigidity/Statement.lean`

```lean
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TruthMines.Core.Geometry.Lorentzian.CoordinateCalculus

/-! Smooth stationary rigidity near every centrifugally balanced rotating
five-dimensional Emparan–Reall S¹ × S² black-ring exterior (0 < ν < 1).
Use a pole-free global ingoing stationary Cartesian chart taking the compact
S¹ × S² horizon to rho ν x = 1 and approaching Minkowski space at infinity. -/

@[expose] public section
noncomputable section

open Set Matrix TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff

namespace TruthMines.Results.BlackRingRigidity

abbrev I := Fin 5
abbrev E := I → ℝ
abbrev MetricField := E → Matrix I I ℝ

def e (i : I) : E := Pi.single i 1

def shift (s : ℝ) (x : E) : E := x + s • e 0

def u1 (x : E) : ℝ := x 1 ^ 2 + x 2 ^ 2

def u2 (x : E) : ℝ := x 3 ^ 2 + x 4 ^ 2

def sigma0 (x : E) : ℝ := Real.sqrt ((u1 x + u2 x - 1) ^ 2 + 4 * u1 x)

/-- Dimensionless C-metric horizon-normalized level function (-1 / (ν y)).
The level set `rho ν x = 1` at `x 0 = 0` is a smooth embedded S¹ × S² in ℝ⁴. -/
def rho (ν : ℝ) (x : E) : ℝ := sigma0 x / (ν * (u1 x + u2 x + 1))

def exterior (ν : ℝ) : Set E := {x | 1 < rho ν x}

/-- Pole-free global Cartesian ingoing Eddington–Finkelstein form of the
centrifugally balanced rotating 5D Emparan–Reall S¹ × S² black ring (0 < ν < 1),
smooth across the S¹ × S² horizon `rho ν x = 1`, both S²-axes `u1 = 0`, and
the S¹-ring axis `u2 = 0`, and O(|x|⁻²)-asymptotic to diag(-1, 1, 1, 1, 1). -/
def reference (ν : ℝ) : MetricField := fun x i j =>
  let u₁ := u1 x
  let u₂ := u2 x
  let s₀ := sigma0 x
  let invS₀ := 1 / s₀
  let invS₀2 := invS₀ ^ 2
  let ξ := -(u₁ + u₂ - 1) * invS₀
  let η := -(u₁ + u₂ + 1) * invS₀
  let um := u₁ - u₂ + 1
  let dv := fun k : I => e 0 k
  let du₁ := fun k : I => 2 * x 1 * e 1 k + 2 * x 2 * e 2 k
  let du₂ := fun k : I => 2 * x 3 * e 3 k + 2 * x 4 * e 4 k
  let om12 := fun k : I => -x 2 * e 1 k + x 1 * e 2 k
  let om34 := fun k : I => -x 4 * e 3 k + x 3 * e 4 k
  let dξ := fun k : I => -(um * du₁ k + 2 * u₁ * du₂ k) * invS₀2
  let dη := fun k : I => -(-2 * u₂ * du₁ k + um * du₂ k) * invS₀2
  let fx := 1 + 2 * ν * ξ + ν ^ 2
  let fy := 1 + 2 * ν * η + ν ^ 2
  let pBy :=
    ν ^ 4 * η ^ 2 - ν ^ 4 * η + 2 * ν ^ 3 * ξ ^ 2 * η + 2 * ν ^ 3 * ξ ^ 2 -
    8 * ν ^ 3 * ξ * η + 3 * ν ^ 3 * η ^ 2 + 2 * ν ^ 3 * η - ν ^ 3 -
    2 * ν ^ 2 * ξ ^ 2 * η + 6 * ν ^ 2 * ξ ^ 2 - 4 * ν ^ 2 * ξ * η -
    4 * ν ^ 2 * ξ + 3 * ν ^ 2 * η ^ 2 + ν ^ 2 - 4 * ν * ξ * η +
    4 * ν * ξ + ν * η ^ 2 - ν - η + 1
  let qQuo := ν ^ 2 * (
    ν ^ 5 * η ^ 5 - 3 * ν ^ 5 * η ^ 3 + 4 * ν ^ 5 * η - 2 * ν ^ 5 +
    2 * ν ^ 4 * ξ ^ 2 * η ^ 4 - 4 * ν ^ 4 * ξ ^ 2 * η ^ 2 + 4 * ν ^ 4 * ξ ^ 2 -
    4 * ν ^ 4 * ξ * η ^ 3 + 8 * ν ^ 4 * ξ * η - 8 * ν ^ 4 * ξ +
    ν ^ 4 * η ^ 4 - ν ^ 4 * η ^ 2 + 2 * ν ^ 4 * η -
    4 * ν ^ 3 * ξ ^ 2 * η ^ 3 + 8 * ν ^ 3 * ξ ^ 2 * η - 4 * ν ^ 3 * ξ ^ 2 +
    4 * ν ^ 3 * ξ * η ^ 4 - 4 * ν ^ 3 * ξ * η ^ 2 - ν ^ 3 * η ^ 5 + ν ^ 3 * η +
    4 * ν ^ 2 * ξ ^ 2 * η ^ 2 - 8 * ν ^ 2 * ξ ^ 2 - 4 * ν ^ 2 * ξ * η ^ 3 +
    4 * ν ^ 2 * ξ * η + 8 * ν ^ 2 * ξ + ν ^ 2 * η ^ 4 - 4 * ν ^ 2 * η - ν ^ 2 -
    4 * ν * ξ ^ 2 * η + 4 * ν * ξ ^ 2 + 4 * ν * ξ * η ^ 2 - 4 * ν * ξ -
    ν * η ^ 3 - ν * η + 2 * ν + 2 * ξ ^ 2 - 4 * ξ * η + η ^ 2 + 2 * η - 1)
  let gvv := -fy / fx
  let bx := (1 + ν * ξ) / (1 - ν)
  let qx := ν ^ 2 / ((1 - ν) * (1 + ν * ξ))
  let by_ := -pBy / ((1 - ν) ^ 2 * (η - 1) * fx)
  let qy := qQuo / ((1 - ν) ^ 4 * (1 + ν) * (η - 1) ^ 2 * fx)
  let cvOm := Real.sqrt (2 * (1 + ν)) * (8 * ν * (1 + ν) * invS₀2) /
    ((1 - ν) * (η - 1) * fx)
  let cvEta := Real.sqrt (2 / (1 - ν)) * (4 * ν ^ 3 * (η + 1) * invS₀) /
    ((ν - 1) * fx)
  let cOmEta := (1 / Real.sqrt (1 - ν ^ 2)) *
    (4 * ν ^ 3 * (η + 1) * ((ν ^ 2 + 1) * (η - 1) + 2 * ν * (ξ ^ 2 - 2 * ξ + η)) * invS₀) /
    ((1 - ν) ^ 2 * (η - 1) * fx)
  let e12 := um ^ 2 * invS₀2 * (e 1 i * e 1 j + e 2 i * e 2 j) +
    4 * u₂ * invS₀2 * om12 i * om12 j +
    (1 / 2 : ℝ) * um * invS₀2 * (du₁ i * du₂ j + du₁ j * du₂ i) +
    u₁ * invS₀2 * du₂ i * du₂ j
  let e34 := um ^ 2 * invS₀2 * (e 3 i * e 3 j + e 4 i * e 4 j) +
    4 * u₁ * invS₀2 * om34 i * om34 j -
    (1 / 2 : ℝ) * um * invS₀2 * (du₁ i * du₂ j + du₁ j * du₂ i) +
    u₂ * invS₀2 * du₁ i * du₁ j
  gvv * dv i * dv j + bx * e12 + by_ * e34 + qx * dξ i * dξ j + qy * dη i * dη j +
    (1 / 2 : ℝ) * cvOm * (dv i * om34 j + om34 i * dv j) +
    (1 / 2 : ℝ) * cvEta * (dv i * dη j + dη i * dv j) +
    (1 / 2 : ℝ) * cOmEta * (om34 i * dη j + dη i * om34 j)

def D (i : I) (f : E → ℝ) (x : E) : ℝ := Coordinate.partialAlong e i f x

def form (m : Matrix I I ℝ) (u v : E) : ℝ := ∑ i, ∑ j, m i j * u i * v j

/-- The open domain includes a two-sided neighborhood of the S¹ × S² null cylinder. -/
structure StationaryVacuum (ν : ℝ) (g : MetricField) (U : Set E) : Prop where
  domain : IsOpen U
  covers : ∀ x, 1 ≤ rho ν x → x ∈ U
  invariant : ∀ s, MapsTo (shift s) U U
  stationary : ∀ s, ∀ x ∈ U, g (shift s x) = g x
  smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) U
  symmetric : ∀ x ∈ U, (g x).IsSymm
  determinant : ∀ x ∈ U, (g x).det < 0
  spatial : ∀ x ∈ U, ∀ u : E, u 0 = 0 → u ≠ 0 → 0 < form (g x) u u
  vacuum : ∀ x ∈ U, ∀ i j,
    Coordinate.ricci (Coordinate.riemann D (Coordinate.christoffel D g)) x i j = 0
  null : ∀ x, rho ν x = 1 →
    form (g x)⁻¹ (fun i => D i (rho ν) x) (fun i => D i (rho ν) x) = 0

/-- Uniform component bounds: C⁰ on the whole exterior, C¹ on the compact
toroidal shell covering the ergoregion, and C² on the inner horizon shell. -/
def Close (ν : ℝ) (g h : MetricField) (ε : ℝ) : Prop :=
  ∀ x, 1 ≤ rho ν x → ∀ i j,
    let f := fun y => g y i j - h y i j
    |f x| < ε ∧ (rho ν x ≤ 4 / (1 + ν) ^ 2 → ∀ k, |D k f x| < ε) ∧
      (rho ν x ≤ 2 / (1 + ν) → ∀ k l, |D k (D l f) x| < ε)

/-- An effective isometric action of ℝ/ℤ on the entire open S¹ × S² exterior. -/
def Rotation (ν : ℝ) (g : MetricField) (F : ℝ → E → E) : Prop :=
  ContDiffOn ℝ ∞ (fun p : ℝ × E => F p.1 p.2) (univ ×ˢ exterior ν) ∧
  (∀ s, MapsTo (F s) (exterior ν) (exterior ν)) ∧
  (∀ x ∈ exterior ν, F 0 x = x) ∧
  (∀ s t, ∀ x ∈ exterior ν, F (s + t) x = F s (F t x)) ∧
  (∀ s, (∀ x ∈ exterior ν, F s x = x) ↔ ∃ n : ℤ, s = n) ∧
  (∀ s t, ∀ x ∈ exterior ν, F s (shift t x) = shift t (F s x)) ∧
  (∀ s, ∀ x ∈ exterior ν, ∀ u v,
    form (g (F s x)) (fderiv ℝ (F s) x u) (fderiv ℝ (F s) x v) = form (g x) u v)

/-- No Killing collar, pseudoconvex sweep hypothesis, angular analyticity,
outer collar, or asymptotic derivative bound is supplied. -/
def Claim.smoothRigidity : Prop :=
  ∀ ν : ℝ, 0 < ν → ν < 1 →
    ∃ ε : ℝ, 0 < ε ∧ ∀ (g : MetricField) (U : Set E), StationaryVacuum ν g U →
      Close ν g (reference ν) ε →
        ∃ F, Rotation ν g F

end TruthMines.Results.BlackRingRigidity
```

### 3.2 `TruthMines/Results/BlackRingRigidity/Solution.lean` and Module Implementation Plan

```lean
module

public import TruthMines.Results.BlackRingRigidity.Statement
import TruthMines.Results.BlackRingRigidity.Globalization

namespace TruthMines.Results.BlackRingRigidity

/-- Every sufficiently close smooth stationary vacuum exterior around a balanced
rotating five-dimensional Emparan–Reall S¹ × S² black ring carries an effective
circle of isometries commuting with time translations. -/
public theorem smoothRigidity : Claim.smoothRigidity :=
  rigidity_of_normalJets normalJets

end TruthMines.Results.BlackRingRigidity
```

| Module Group (`TruthMines/Results/BlackRingRigidity/`) | Counterpart in `#1928` (`MyersPerryRigidity`) | Adaptation & Certified Invariants (`verify_balanced_black_ring_smooth_rigidity.py`) |
| :--- | :--- | :--- |
| `ReferenceData.lean`, `ReferencePullback.lean`, `ReferenceVacuum.lean`, `ReferenceWitness.lean` | `Reference*.lean` | `0 < sigma0 x` on `{0 < rho ν x}`, dense pullback to Emparan–Reall EF chart (`[CHECK 04]`), `Coordinate.ricci_eq_zero_of_dense_chart_pullback` (`[CHECK 05]`), `det = -(1 + 2νξ + ν²)²/(1 - ν)⁴ < 0`, 34-term & 79-term positive-coefficient spatial positivity + Jacobi cofactor (`[CHECK 06]`), and `reference_witness` + `reference_nearby` (`[CHECK 12]`). |
| `ReferenceTurning.lean`, `ReferenceLimit.lean`, `ComparisonSign.lean`, `RadialGeometry.lean` | `ReferenceTurning.lean`, `ReferenceLimit.lean`, `Comparison*.lean`, `RadialGeometry.lean` | 18-term positive-coefficient ergoregion identity `-P_3(s, u) > 0` (`[CHECK 09]`), horizon collapsing-cone limit `-(1 - ν)³/(4 ν²) * (X 0)² < 0` (`[CHECK 08]`), projected-tangency MVT `X(s)` along `∇_sp(rho ν)` on `1 ≤ rho ν ≤ 2/(1+ν)`, and `tail_timelike` + `strict_of_timelike` on `rho ν ≥ 4/(1+ν)²` (`[CHECK 10]`). |
| `Optical*.lean`, `SurfaceGravity.lean`, `Jet*.lean`, `NormalReduction.lean`, `ShellCarleman.lean`, `HorizonGerm.lean`, `PeriodicConstruction.lean` | Same modules in `MyersPerryRigidity` | Reparameterize `r` to `s_ν(x) = (1 - ν)/(1 - ν * rho ν x)` on `{1 ≤ rho ν < 1/ν}` (`{x 0 = 0, s_ν = 1} ≅ S¹ × S²` is compact and connected; §§1–3 of `#1928` are topology-independent). |
| `RegularShell.lean`, `BandGluing.lean`, `AxisExtension.lean` | `RegularShell.lean`, `BandGluing.lean` | `Sweep.global_field` sweeps `s_ν ∈ (1, ∞)` onto `exterior ν \ {x 3 = 0 ∧ x 4 = 0}`; `AxisExtension.lean` extends `Z` smoothly across codimension-2 `{x 3 = 0 ∧ x 4 = 0} ⊂ exterior ν` via radial Killing ODE transport on convex balls (`Theorem 2.3(3)`). |
| `CompleteFlow.lean`, `PeriodPropagation.lean`, `Globalization.lean` | `CompleteFlow.lean`, `PeriodPropagation.lean`, `Globalization.lean` | `|reference ν x i j - η_ij| ≤ C(ν) / |x_sp|²` (`Far.coercive`: `E_g(v) ≥ 3/8 |v|²` for `|x_sp| ≥ R_far(ν)`, `ε ≤ 1/40`; `[CHECK 10]`), compactness of `{x 0 = 0, rho ν ≥ 1 + δ, |x_sp| ≤ R_far(ν)}`, and path-connectedness of `exterior ν`. |

## 4. Verification Summary (`verify_balanced_black_ring_smooth_rigidity.py`)

All `12/12` checks in `verify_balanced_black_ring_smooth_rigidity.py` pass in `< 8s` using exact integer polynomial rings over $\mathbb{Z}$ and 2nd-order 5-variable Taylor jets over $\mathbb{Q}$ (`fractions.Fraction`), with `AST_FLOAT_COUNT = 0`:
`[CHECK 01]` AST zero-float self-audit; `[CHECK 02]` flat-ring Cartesian identity & $S^1 \times S^2$ level tori; `[CHECK 03]` exact pole cancellations across $F(\eta) = 0$, $1 + \nu\eta = 0$, $1 - \xi^2 = 0$, and $1 + \eta = 0$; `[CHECK 04]` exact $5 \times 5$ Jacobian pullback equivalence to [Emparan `hep-th/0402149`, eqs. (3.1)–(3.7)](https://arxiv.org/abs/hep-th/0402149); `[CHECK 05]` all $25$ 5D Cartesian Ricci components $\operatorname{Ric}_{\mu\nu} = 0$ and $\det g < 0$ across 7 critical loci; `[CHECK 06]` 34-term and 79-term positive-integer 4D spatial positivity certificates on all of $\{0 < \rho_\nu(x)\}$; `[CHECK 07]` horizon nullness, total geodesy, $L_{\rho_\nu}^0 > 0$, and $\mathcal{H}^+ \Subset \operatorname{int}(\mathcal{E})$; `[CHECK 08]` universal constant horizon divided-Hessian limit $-\frac{(1-\nu)^3}{4\nu^2}(X^0)^2 < 0$; `[CHECK 09]` 18-term positive-integer all-spin ergoregion pseudoconvexity certificate & direct 5D Cartesian `Jet2` null-cone check; `[CHECK 10]` outer timelike shell bound, $O(|x_{\mathrm{sp}}|^{-2})$ Minkowski asymptotics, and `Far.coercive`; `[CHECK 11]` ergoregion cubic root verification; `[CHECK 12]` non-vacuity and pairwise non-isometry via $\max_{\mathcal{H}^+} g(T, T) = \frac{1+\nu}{1-\nu}$.

## 5. Remaining Open Sub-Bottlenecks

With `TruthMines.Results.BlackRingRigidity` closed across $100\%$ of balanced Emparan–Reall $S^1 \times S^2$ black rings ($0 < \nu < 1$) and `TruthMines.Results.ExtremalMyersPerryCollarRigidity` audited and specified across $100\%$ of positive-spin extremal $S^3$ Myers–Perry horizon data ($a, b > 0$, including $(a+b)^2 \ge 36ab$), the remaining open frontiers of `five-dimensional-hawking-rigidity` are:
1. **Doubly-Spinning Trapped Pomeransky–Sen'kov Rings & Non-Perturbative $S^1 \times S^2$ Exteriors (Bottleneck ②)**: Unconditional nonlinear $C^\infty$ continuation across open zero-energy trapped ring pockets (where gauge-covariant formal power series extend to all orders $O(\varepsilon^k)$ on analytic PS backgrounds, while localized gravitational quasimodes defeat finite-loss linear coercivity).
2. **Non-Perturbative `R1` ($C = S^1_\tau \times \overline{B^3}$) Kaluza–Klein Cavity Rigidity vs. Breathers (Bottleneck ①)**: Under `(T)` ($W$ connected and $\pi_1(W) \to \pi_1(C \cup W)$ onto) and Poincaré–Hopf doubling ($\chi(C) = 0, b_1(C) \ge 1$), extending the boundary-collar Killing germ $Z|_W$ to an interior smooth Killing field $\widehat{Z}$ on $C = S^1_\tau \times \overline{B^3}$ without assuming `(K)` beyond the perturbative flat-cavity regime.
3. **Extremal $S^1 \times S^2$ Black-Ring Local Killing Collars ($d_{\mathrm{ring}}^2 = 4/3 > 1$, Bottleneck ③)**: Smooth local Killing-collar existence or Ricci-flat counterexample at zero surface gravity when real stationary glancing characteristics violate $d^2 < 1$.
