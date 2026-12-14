# Explicit Universal Constant in Milman's Reverse Brunn–Minkowski Inequality (`C_{70}`)

## Campaign Goal & External Mathematical Context

In 1986, V. D. Milman (*C. R. Acad. Sci. Paris Sér. I Math.* **302** (1986), 25–28; see also G. Pisier, *The Volume of Convex Bodies and Banach Space Geometry*, Cambridge Univ. Press, 1989, Ch. 7, and J. Bastero, J. Bernués & A. Peña, *Geom. Funct. Anal.* **5** (1995), 572–581) proved the **Reverse Brunn–Minkowski Inequality**: there exists an absolute constant $C > 0$ such that for every dimension $n \ge 1$ and every pair of centrally symmetric convex bodies $B_1, B_2 \subset \mathbb{R}^n$, there exists a volume-preserving linear transformation $u \in \mathrm{GL}_n(\mathbb{R})$ with $|\det u| = 1$ satisfying
$$\mathrm{vol}_n\bigl(u(B_1) + B_2\bigr)^{1/n} \;\le\; C \Bigl(\mathrm{vol}_n(B_1)^{1/n} + \mathrm{vol}_n(B_2)^{1/n}\Bigr).$$

The optimal universal constant $C_{70}$ (tracked as Constant `C70` in T. Tao's *Optimization Constants in Mathematics*, `constants/70a.html`) satisfies the lower bound $C_{70} \ge 1.20194336$ (`[Pin2026]`), while for forty years (1986–2026) the best upper bound recorded in the literature has remained purely existential (`C_{70} < \infty`, with no explicit finite numerical bound published or formalized).

This campaign constructs a self-contained, unconditional Lean 4 proof — stated directly on Mathlib's native Lebesgue measure `MeasureTheory.volume` on `Fin n → ℝ` with zero unproved literature hypotheses — establishing the first explicit universal upper bound on $C_{70}$ (targeting $C_{70} \le 76$ uniformly for all $n \ge 1$ via $C_{70}(1) = 1$ and $C_{70}(n) \le 76$ for all $n \ge 2$, and $C_{70} \le 38$ uniformly for all $n \ge 1$ upon combining with John's ellipsoid bound $\sqrt{n}$ for small dimensions, with asymptotic limit $16\sqrt{2e} \approx 37.34$).

## Proof Architecture & Campaign Status

> **Campaign Status (Draft PR — Relay Turn 1)**: Module 1 (`DampedLinkingKernel.lean`) is implemented and compiled with zero `sorry` and standard Lean axioms. Modules 2–4 below are planned for the next relay turns before promoting this PR to Ready.

1. **`DampedLinkingKernel.lean` (Completed & Compiled)**:
   - `damped_linking_energy_le` & `damped_linking_kernel_abs_le_one`: Proves Kuperberg's damped-oscillator Lyapunov energy inequality $f'(\alpha)^2 + n^2 f(\alpha)^2 \le n^2$ and uniform amplitude bound $|f(\alpha)| \le 1$ for solutions of the $\mathrm{SO}(n, n)$ linking ODE $\cosh \alpha \, f''(\alpha) + 2 n \sinh \alpha \, f'(\alpha) + n^2 \cosh \alpha \, f(\alpha) = 0$ with $f(0) = 1, f'(0) = 0$.
   - `translate_smul_inter_subset_one_add_smul`, `subset_biUnion_two_smul_of_intersecting_packing`, & `convex_ruzsa_packing_volume_le`: Proves the convex Ruzsa packing and covering inequalities on `Fin n → ℝ` with exact optimal factor $(1 + s)/s$ at $s = 1$.

2. **`BourgainMilmanExplicit.lean` (Planned — Turn 2)**:
   - Formalizes the injective monotone-gradient map $F_K(u, v) = \bigl(u + v, \nabla \phi(u) - \nabla \phi(v)\bigr)$ ($\phi(u) = \frac{1}{2}\|u\|_K^2$, Jacobian $\det(\nabla^2 \phi(u) + \nabla^2 \phi(v))$) via `MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image` together with the explicit determinant-divergence primitive (`ratio = (-1)^(n-1) / (n - 1)`) to establish Kuperberg's explicit Bourgain–Milman bound $\mathrm{vol}_n(K)\mathrm{vol}_n(K^\circ) \ge \frac{2^n (n!)^2}{(2n)!} \mathrm{vol}_n(B_2^n)^2$.

3. **`LogLaplaceMEllipsoid.lean` (Planned — Turn 2/3)**:
   - Formalizes Klartag's log-Laplace exponential tilt $\Lambda(y) = \log \int_K e^{\langle x, y \rangle} \, dx$ over $\beta n K^\circ$ ($\beta = 1/4$), Jacobian bound $\det \mathrm{Cov}(X_y) = \det \nabla^2 \Lambda(y)$, Chebyshev ellipsoid intersection bound, and 1D-inductive Prékopa–Leindler centering $\mathrm{vol}_n(K \cap E) \ge \mathrm{vol}_n(K \cap (E + m_y))$ to construct explicit $M$-ellipsoids.

4. **`ReverseBrunnMinkowskiBound.lean` (Planned — Turn 3)**:
   - Combines `BourgainMilmanExplicit`, `LogLaplaceMEllipsoid`, and `convex_ruzsa_packing_volume_le` under volume-preserving linear maps $|\det u| = 1$ to prove the unconditional explicit universal upper bound on Milman's Reverse Brunn–Minkowski constant for all $n \ge 1$.
