# Log Manin Conjecture with Power Saving for Binary Cubic Campana Orbifolds

Status: open

## Problem Statement

Let $F(X, Y) = c_3 X^3 + c_2 X^2 Y + c_1 X Y^2 + c_0 Y^3 \in \mathbb{Z}[X, Y]$ be a separable homogeneous binary cubic form ($\operatorname{disc}(F) \ne 0$). On $\mathbb{P}^1_{\mathbb{Q}}$, the Campana orbifold pair

$$\bigl(\mathbb{P}^1_{\mathbb{Q}},\; \tfrac{1}{2}\,\mathcal{V}(F)\bigr)$$

has log-anticanonical degree $\deg\bigl(-(K_{\mathbb{P}^1} + \tfrac{1}{2}\mathcal{V}(F))\bigr) = 2 - \tfrac{3}{2} = \tfrac{1}{2} > 0$, making $m = 2$ the unique integer weight $m \ge 2$ for which a degree-3 boundary on $\mathbb{P}^1_{\mathbb{Q}}$ is klt log-Fano (and non-toric, since $\operatorname{Supp}(\mathcal{V}(F)_{\overline{\mathbb{Q}}})$ consists of three geometric points). When $F$ is irreducible over $\mathbb{Q}$ (Galois group $C_3$ or $S_3$) or factors as linear times irreducible quadratic (Galois group $C_2$), the boundary is non-split over $\mathbb{Q}$, lying outside all previously solved split/toric Campana families (`SquarefulTriples`, `DihedralPoints`, `SphericalPoints`, Streeter `arXiv:2009.01106`, Shute 2022, Pieropan–Schindler 2023) and directly addressing the generalized Log Manin Conjecture for Campana orbifolds (`Pieropan–Smeets–Tanimoto–Várilly-Alvarado`, *Proc. LMS* 123 (2021), Conjecture 1.1; `Moerman`, `arXiv:2512.07654`, Conjecture 1.2, December 2025; `open-problems.md` Table 2 `[62] Manin 予想`).

Let $N_F(B)$ count projective points $[x : y] \in (\mathbb{P}^1 \setminus \mathcal{V}(F))(\mathbb{Q})$ represented by canonical primitive pairs $(x, y) \in \mathbb{Z}^2$ ($\gcd(|x|, |y|) = 1$, $y > 0 \lor (y = 0 \land x = 1)$) of projective height $\max(|x|, |y|) \le B$ such that $F(x, y) \ne 0$ is squareful (`Campana.Full 2 |F(x, y)|`; when $F$ is irreducible over $\mathbb{Q}$, $F(x, y) \ne 0$ holds automatically for every nonzero integer pair).

## Target Theorems (100% Pure Lean 4, `0 sorry`, `0 native_decide`, Standard 3 Axioms Only)

1. **`BinaryCubicCampana.power_saving` & `BinaryCubicCampana.asymptotic`**:
   For every separable integer binary cubic form $F$, there exist $C_F \ge 0$, $\delta > 0$, and $K > 0$ such that for all real $B \ge 1$,
   $$\bigl|N_F(B) - C_F B^{1/2}\bigr| \le K B^{1/2 - \delta}, \qquad \lim_{B \to \infty} \frac{N_F(B)}{B^{1/2}} = C_F.$$
2. **`BinaryCubicCampana.constant_pos_iff` & `BinaryCubicCampana.irreducible_asymptotic`**:
   $C_F > 0$ if and only if there exists at least one primitive pair $(x, y) \in \mathbb{Z}^2$ with $F(x, y) \ne 0$ squareful (in particular $C_F > 0$ unconditionally whenever $|F(1, 0)|$, $|F(0, 1)|$, $|F(1, 1)|$, or $|F(1, -1)|$ is nonzero and squareful, covering every monic irreducible binary cubic form $X^3 + c_2 X^2 Y + c_1 X Y^2 + c_0 Y^3$).

## Architecture

1. **Number-Field Vojta Short-Interval Cluster Tail (`SplittingTail.lean`)**:
   Maps each rational point $[x : y] \in (\mathbb{P}^1 \setminus \mathcal{V}(F))(\mathbb{Q})$ via the cross-ratio Möbius map over the splitting number field $L/\mathbb{Q}$ of $F$ to $z \in L \setminus \{0, 1\}$ with $h_L(z) = \log\max(|x|, |y|) + O_F(1)$. Because $[x : y]$ is $\mathbb{Q}$-rational, clustering in a real interval of diameter $e^{-\mathcal{L}}$ yields simultaneous archimedean proximity across all infinite places of $L$ (earning full weight $\sum_{w \mid \infty} [L_w : \mathbb{R}]/[L : \mathbb{Q}] = 1$), while unramified primes $p \mid F(x, y)$ contribute at most $\log p$ across places of $L$. Combining `Vojta.Unbounded.LinearForms.uniformFormsBound` over $L$ with `Campana.Powerful` yields the uniform large-residual tail $O_{F, \varepsilon}(B^{1/2 + \varepsilon} / \sqrt{D})$ for residual labels $d \ge D$.
2. **Division-Free Étale Cubic Algebra & Weighted Minkowski Descent (`CubicAlgebra.lean`, `MinkowskiDescent.lean`)**:
   After an $\mathrm{SL}_2(\mathbb{Z})$ shear ensuring $c_3 \ne 0$, works directly in $\mathrm{Alg3}(\mathbb{Z}) \cong \mathbb{Z}[T]/(g(T))$ ($g$ monic separable cubic). Using $h_0 = \gcd(|c_3|, |y|)$, $\gamma^* = (c_3 x / h_0) - T (y / h_0)$ satisfies $\gcd(y^*, u_1) = 1$ with $u / u_1 \mid c_3^2$ and $u_1^2 \mid \operatorname{norm3}(\gamma^*)$. Picking a short nonzero vector $w$ in the index-$u_1$ evaluation-kernel lattice inside the weighted Minkowski box $|\sigma_i(w)| \le C_0 |\sigma_i(\gamma^*)|^{1/2} d^{-1/2}$ produces an integral multiplier $\alpha_0 = \gamma^* (\operatorname{adj3}(w))^2 / u_1^2 \in \mathbb{Z}^3$ with balanced conjugates $|\sigma_i(\alpha_0)| \asymp_F d$. Deduplicating square classes in $\mathrm{Alg3}(\mathbb{Q})^\times$ gives pairwise disjoint fibers $\alpha^\# \zeta^2 = M_0 (c_3 x - T y)$ ($\zeta \in \mathbb{Z}^3$) of constant multiplicity $\kappa(F)/2 \in \{1, 2, 4\}$.
3. **General Indefinite Ternary Conic Cassels Seed & Quartic Domain Sieve (`TernaryConic.lean`, `QuarticRegion.lean`, `Asymptotic.lean`)**:
   Each square-class representative cuts out a smooth projective conic $Q_\alpha(\zeta) = 0$ ($|\det Q_\alpha| \asymp_F d^6$, coefficients $O_F(d^2)$). Cassels's orthogonal-projection reflection descent yields an isotropic seed $p \in \mathbb{Z}_{\text{prim}}^3$ with $\|p\|_\infty \ll_F d^2$, parametrizing primitive points via binary quadratic forms with content dividing $2 |\det Q_\alpha| p_2^3 \ll_F d^{12}$. Substituting into $\alpha^\# \zeta^2$ produces coprime binary quartic forms $(X_\alpha(s, t), Y_\alpha(s, t))$ ($\operatorname{Res}(X_\alpha, Y_\alpha) \ne 0$, bounded polynomially in $d$), so integrality, primitivity $\gcd(x, y) = 1$, and residual-stratum membership reduce to periodic congruences modulo $M_\alpha \ll_F d^{O(1)}$ on a compact degree-4 star-shaped region $B^{1/4} \Omega_\alpha(1) \subset \mathbb{R}^2$. Mesh comparison, coprime Möbius inversion (`Campana.EllipseSieve`), and two-scale dyadic label summation (`Campana.LabelVariation`) deliver the power-saving asymptotic.
