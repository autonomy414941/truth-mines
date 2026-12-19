# Exact Log-Manin Asymptotic Formula for Campana Points on the Rank-One Wonderful Compactification of $\mathrm{PGL}_2$

Unconditional Lean 4 proof of the exact Log-Manin height-counting asymptotic formula—with strictly positive leading constant and explicit power-saving error term across **all integer weights $m \ge 2$**—for Campana points on the rank-one wonderful compactification $(\mathbb{P}^3_{\mathbb{Q}}, (1 - \frac{1}{m}) Q)$ of $\mathrm{PGL}_2$, where

$$Q \;=\; \bigl\{ [a : b : c : d] \in \mathbb{P}^3_{\mathbb{Q}} \;\big|\; a d - b c = 0 \bigr\}$$

is the smooth determinant quadric surface bounding $\mathbb{P}^3 \setminus Q \cong \mathrm{PGL}_2$.

Every theorem in this directory is proved unconditionally in pure Lean 4 (`0 sorry`, `0 native_decide`, standard 3 axioms `[propext, Classical.choice, Quot.sound]`, and no dependency on `TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis`).

## Main Theorems (`Asymptotic.lean`)

Representing rational points $P = [a : b : c : d] \in \mathbb{P}(\mathrm{Mat}_2)(\mathbb{Q}) \cong \mathbb{P}^3(\mathbb{Q})$ canonically by primitive integer $2 \times 2$ matrices $(a, b, c, d) \in \mathbb{Z}^4_{\mathrm{prim}} / \{\pm 1\}$ (`ProjMat2`, validated against $\mathbb{Q}^\times$-homothety in `rat_proportional_iff_projEquiv`) with naive projective Weil height

$$H([a : b : c : d]) \;=\; \max(|a|, |b|, |c|, |d|)$$

(`ProjMat2.height`), a point $P \in (\mathbb{P}^3 \setminus Q)(\mathbb{Q}) = \mathrm{PGL}_2(\mathbb{Q})$ is a weight-$m$ Campana point on the integral model $(\mathbb{P}^3_{\mathbb{Z}}, (1 - \frac{1}{m})\mathcal{Q})$ (`ProjMat2.IsCampana m P`) if and only if $a d - b c \ne 0$ and $|a d - b c|$ is $m$-full (`TruthMines.Core.NumberTheory.Campana.Full m P.detNat`, meaning $p \mid |a d - b c| \implies p^m \mid |a d - b c|$ for every prime $p$). Let `campanaPoints m B` denote the finite set of weight-$m$ Campana points of naive projective Weil height $\le B$.

1. **Power-saving Log-Manin asymptotic across all $m \ge 2$ (`RankOneWonderfulCampana.power_saving`)**:
   For every integer $m \ge 2$, there exists $K > 0$ such that for all $B \ge 1$,
   $$\bigl|\#(\mathrm{campanaPoints}\; m\; B) - C_m \, B^{2 + 2/m}\bigr| \;\le\; K \, B^{2 + 2/m - \delta_m},$$
   where `leadingConstant m` ($C_m$) is given explicitly by the product of $6 / \pi^2$, the radial Archimedean moment $\int_0^{2^{1/m}} W(u^m)\,du$ (`archMoment m`), and the convergent residual Euler-factor series $\sum_{r \ge 1,\, \mathrm{Residual}\; m\; r} \mathrm{residualWeight}(r)\, r^{-1/m}$, and the power-saving exponent is
   $$\delta_m \;=\; \min\!\left(\frac{1}{32},\; \frac{1}{4 m (m + 1)}\right) \;>\; 0 \qquad (\text{\texttt{savingExponent\_pos}}).$$

2. **Strict positivity of the leading constant and normalized Log-Manin limit (`RankOneWonderfulCampana.leadingConstant_pos`, `RankOneWonderfulCampana.asymptotic`)**:
   For every integer $m \ge 2$, $C_m > 0$ and
   $$\lim_{B \to \infty} \frac{\#(\mathrm{campanaPoints}\; m\; B)}{B^{2 + 2/m}} \;=\; C_m \;>\; 0.$$

3. **Uniform hyperbolic determinant counting and composite Weil Kloosterman bound (`DeterminantCount.primCount_approx`, `Kloosterman.norm_kloosterman_le`)**:
   For all integers $n \ge 1$ and $N \ge 1$, the number `primCount n N` of primitive integer $2 \times 2$ matrices in $[-N, N]^4$ of exact determinant $n$ satisfies
   $$\left|\mathrm{primCount}\; n\; N - \frac{6}{\pi^2}\, W\!\left(\frac{n}{N^2}\right) N^2 \sum_{\substack{d \mid n \\ \mu^2(d) = 1}} \frac{1}{d}\right| \;\le\; C_{\mathrm{prim}}\, N^{63/32}$$
   with $C_{\mathrm{prim}} > 0$ independent of both $n$ and $N$, driven by an elementary Stepanov–Mordell–Katz $\mathbb{F}_{p^2}$ fourth-moment and Hensel stationary-phase proof of the Weil-type composite Kloosterman bound
   $$\bigl|S(a, b; q)\bigr| \;\le\; 4^{\omega(q)}\, \tau(q)\, q^{3/4}\, \gcd(|a|, |b|, q)^{1/4}.$$

## External Literature Context and Height-Metric Comparison

- **Chow, Loughran, Takloo-Bighash, & Tanimoto**, *Campana points on wonderful compactifications*, *Math. Ann.* 394 (2026), [doi:10.1007/s00208-026-03384-x](https://doi.org/10.1007/s00208-026-03384-x) (`arXiv:2403.14433v4`): Theorem 1 (p. 2) proves the Log-Manin asymptotic for wonderful compactifications of adjoint semisimple $\mathbb{Q}$-groups under the assumptions of **semisimple rank $\ge 2$** and klt orbifold weight, explicitly leaving the **rank-$1$ case ($G = \mathrm{PGL}_2$)** open (p. 2 and Remark 6.8). Note on height conventions: Chow et al. (§4) equip the log-anticanonical bundle $-(K_{\mathbb{P}^3} + (1 - \frac{1}{m})Q) \simeq \mathcal{O}_{\mathbb{P}^3}(2 + \frac{2}{m})$ with a smooth bi-$K_\infty$-invariant Archimedean metric suited to $L^2(\mathrm{PGL}_2(\mathbb{Q})\backslash\mathrm{PGL}_2(\mathbb{A}))$ spectral expansion, whereas our formalization uses the classical naive projective Weil maximum height $H([a:b:c:d]) = \max(|a|, |b|, |c|, |d|)$ with respect to $\mathcal{O}_{\mathbb{P}^3}(1)$ (so $H([a:b:c:d]) \le B$ corresponds to naive log-anticanonical height $H(P)^{2 + 2/m} \le B'$ with $B' = B^{2 + 2/m}$). Both Archimedean metrics have identical Log-Manin growth invariants ($B^{2 + 2/m}$ in $\mathcal{O}(1)$ height, equivalently $(B')^1 (\log B')^0$ in log-anticanonical height since $\operatorname{rk}\mathrm{Pic}(\mathbb{P}^3) = 1$ and $Q$ is irreducible) and differ only in replacing the smooth Archimedean ball volume by the polyhedral box Archimedean moment `archMoment m`.
- **Mitankin, Nakahara, & Streeter**, *Semi-integral Brauer–Manin obstruction and quadric orbifold pairs* (`arXiv:2209.15582v5`, Theorem 1.3): proves weak approximation for Campana points on $(\mathbb{P}^{n+1}_{\mathcal{O}_S}, (1 - \frac{1}{m})\mathcal{Q})$ for smooth quadrics of dimension $n \ge 2$ (whose $n = 2, S = \{\infty\}$ split case $\mathcal{Q} = \{a d - b c = 0\}$ is our integral model $(\mathbb{P}^3_{\mathbb{Z}}, (1 - \frac{1}{m})\mathcal{Q})$), without establishing a height-counting asymptotic.
- **Pieropan, Smeets, Tanimoto, & Várilly-Alvarado**, *Campana points of bounded height on vector group compactifications*, *Proc. Lond. Math. Soc.* (3) 123 (2021), 57–111 (`arXiv:1908.10263`, Conjecture 1.1 & Definition 3.4): formulates the general Log-Manin conjecture for klt Campana orbifolds $(X, D_\varepsilon)$, predicting $c\, B^{2 + 2/m} (\log B)^0$ with $c > 0$ for $(\mathbb{P}^3_{\mathbb{Q}}, (1 - \frac{1}{m})Q)$ with respect to $\mathcal{O}_{\mathbb{P}^3}(1)$ height across all $m \ge 2$.

## Module Architecture

| Module | Contents |
|---|---|
| `Model.lean` | Primitive $2 \times 2$ integer matrices (`PrimMat2`), projective quotient `ProjMat2` modulo $\{\pm I_2\}$, rational homothety equivalence `rat_proportional_iff_projEquiv`, naive Weil height `ProjMat2.height`, Campana predicate `ProjMat2.IsCampana`, explicit non-vacuity witnesses (`identityPoint` and non-$\mathrm{SL}_2$ `powerDetPoint m` with $\det = 2^m$), and exact $2$-to-$1$ / sign-involution cancellation `card_campanaPoints_eq_sum_primCount`. |
| `Kloosterman.lean` | Complete composite Kloosterman sum bound `norm_kloosterman_le` ($4^{\omega(q)} \tau(q) q^{3/4} \gcd(|a|, |b|, q)^{1/4}$) via CRT multiplicativity, Hensel prime-power stationary phase ($k \ge 2$), and an elementary quadratic-extension $\mathbb{F}_{p^2}$ fourth-moment Stepanov–Mordell–Katz bound at prime moduli, plus Pólya–Vinogradov interval completion `norm_incompleteKloosterman_le`. |
| `Archimedean.lean` | Sub-power divisor and logarithmic bounds (`divisor_card_le_rpow`, `one_add_log_le_rpow`), Möbius reciprocal-square evaluation $\sum_{e \ge 1} \mu(e)/e^2 = 6/\pi^2$ with tail $\le 1/M$, monotone/antitone 1D Riemann sum bounds, exact 1D triangular slice evaluation `archTriangle` removing the $(x, z) \to (0, 0)$ Jacobian singularity of `archWeight`, and coprime 2D lattice-to-integral approximation `coprime_sum_archPhi_approx`. |
| `DeterminantCount.lean` | Four-quadrant folding, clamped congruence fiber reduction $b c = a d - n$ modulo $q = a / \gcd(a, d)$ with total endpoint variation $\le 3 N$, two-regime modulus split at $Q = \lfloor N^{15/16} \rfloor$ using $2$-fold boxcar Fourier smoothing + Parseval + discrete Abel summation (`allCount_approx`, error $O(N^{125/64})$), and square-divisor Möbius inversion to primitive matrices (`primCount_approx`, error $O(N^{63/32})$). |
| `Asymptotic.lean` | Canonical $m$-full factorization $n = r t^m$ via `TruthMines.Core.NumberTheory.Campana`, multiplicative splitting of squarefree reciprocal-divisor sums `sqfree_div_mul_pow_eq`, radial Riemann summation `t_sum_archWeight_approx`, convergence of `Residual m` Dirichlet series for $\sigma > 1/(m+1)$, strict positivity `leadingConstant_pos`, and headline theorems `power_saving` and `asymptotic`. |
