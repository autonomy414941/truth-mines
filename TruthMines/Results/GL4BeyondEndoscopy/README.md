# Unconditional Beyond Endoscopy Poisson-Summation Isolation of $\mathbf{1}_{\mathrm{GL}_4}$ and $-\frac{1}{4}\operatorname{Tr}(\xi_{\mathrm{GL}_4})$ from $I_{\mathrm{ell}}^{\mathrm{reg}}(f^{p, k})$ for $\mathrm{GL}_4(\mathbb{Q})$

## Status (Hardened Specification & Verified Helper Checkpoint)

This package formalizes the unconditional Beyond Endoscopy Poisson-summation zero-mode isolation of
the trivial representation $\mathbf{1}_{\mathrm{GL}_4}$ and the zero-frequency principal-series
contribution $-\frac{1}{4}\operatorname{Tr}(\xi_{\mathrm{GL}_4}(f^{p, k}))$ from the regular
elliptic part $I_{\mathrm{ell}}^{\mathrm{reg}}(f^{p, k})$ of the Arthur–Selberg trace formula for
$\mathrm{GL}_4(\mathbb{Q})$, extending the zero-mode isolation identity of Altuğ
(*Compositio Math.* **151** (2015)) for $\mathrm{GL}_2(\mathbb{Q})$ and Deng & Espinosa
(`arXiv:2603.21506v2`, Theorem 6; cf. Lee, `arXiv:2607.03083v1`, Theorem 1.3) for
$\mathrm{GL}_3(\mathbb{Q})$ to $\mathrm{GL}_4(\mathbb{Q})$ (towards Arthur, *Problems for Beyond
Endoscopy*, *Adv. Math.* **327** (2018), §§2–3).

*(Status note: `Statement/Setup.lean`, `Statement.lean`, `NonVacuity.lean` [certifying Clause 1],
and internal helper `IntermediatePoleCancel.lean` [$m = 2$ residue cancellation and indented-contour
orientation sanity checks] compile with `0` errors, `0` warnings, and `0` custom axioms under
default settings; core analytic modules and `Solution.lean` remain in active formalization.)*

## Mathematical Delta vs. Deng–Espinosa (`GL_3`, `arXiv:2603.21506v2`)

1. **Monogenic Yun $L$-Series Bypassing Degree-4 Non-Gorenstein Overorders**:
   In $\mathrm{GL}_3$, every overorder of a cubic monogenic ring $\mathbb{Z}[X]/(P(X))$ is
   Gorenstein with explicit Dedekind index weights; in degree $4$, non-Gorenstein overorders break
   that recursive correction formula (Deng & Espinosa, `arXiv:2608.22431v1`, §1.5, p. 5). Rather
   than solving the quartic overorder recursion problem, we bypass overorder decompositions by
   applying a single-sum approximate functional equation directly to Yun's monogenic order
   $L$-function $L^{\mathrm{Yun}}(s, R_{a, \epsilon p^k}) = J_{R_{a, \epsilon p^k}}(s) /
   \zeta_{\mathbb{Q}}(s)$, whose coefficients $C_4(a, \epsilon p^k; m)$ are strictly periodic
   modulo $m$ and average at $\xi = 0$ via `HigherRankBeyondEndoscopy` ($\mathbb{D}_4(w; p^k)$).
2. **Swallowtail Threshold $\operatorname{Re}(w) > -3/4$ & Multi-Stratum Derivative Smoothing**:
   The degree-$4$ discriminant $\mathrm{Pol}_4(b, \epsilon)$ has log-canonical threshold $1/2 + 1/4 =
   3/4$ across swallowtail ($A_2$), tacnode/triple-collision ($A_3$), and transversal ($A_1 \times
   A_1$) strata (versus $5/6$ on the planar cuspidal cubic in $\mathrm{GL}_3$). Opening the
   primary contour window $\max(-1, -3/(4\alpha)) < \sigma_1 < -3/4$ separates the $z = 0$ pole and
   all three intermediate zeta poles $z \in \{-1/2, -2/3, -3/4\}$. On the fixed $M$-independent
   compact support of $\theta_\infty^\epsilon(p^{-k\bullet/4} x)$, Harish-Chandra's torus-chamber
   smoothness of $|\Delta(t)|^{1/2}\mathcal{O}(t, f_\infty)$ up to all root walls combined with
   Cramer's rule on the $3 \times 3$ Vieta Jacobian yields $|\partial_x^\beta \theta_\infty^\epsilon|
   \ll |\mathrm{Pol}_4|^{-(2|\beta|-1)/2}$ ($O(|\mathrm{Pol}_4|^{-7/2})$ for $|\beta| \le 4$)
   uniformly across every collision stratum, while $y = M / D(x)^{1-\alpha}$ and $r = M / D(x)^\alpha$
   in $H_{4, r_2}(y) = O_{\sigma'}(y^{-\sigma'})$ ($\forall \sigma' > 0$) simultaneously smooth all
   chamber boundaries across $\{D = 0\}$ and give uniform fourth-derivative $L^1$ decay
   $\|\Delta_x^2 \Theta_{M, \alpha}^\epsilon\|_{L^1} \ll_{\sigma'} M^{1 - \sigma'}$ (including the
   $M / \sqrt{D}$ dual prefactor).
3. **Three Real Cartan Tori ($T_{4, 0}, T_{2, 1}, T_{0, 2}$) & Rank-4 Sign Flip $-1/4$**:
   Unlike $\mathrm{GL}_3(\mathbb{R})$ (two Cartan classes), $\mathrm{GL}_4(\mathbb{R})$ has three
   Cartan classes with Weyl orders $24, 4, 8$ and two non-split chambers ($r_2 \in \{1, 2\}$). At
   $u = 0$, the triple zero of $\mathbb{D}_4(u; p^k)$ cancels the $r_2 = 1, 2$ Gamma poles and
   pairs with the $r_2 = 0$ triple Gamma pole and $\zeta(0)^3 = -1/8$ to isolate
   $\frac{(-1)^{4-1}}{4}\operatorname{Tr}(\xi_{\mathrm{GL}_4}(f^{p, k})) =
   -\frac{1}{4}\operatorname{Tr}(\xi_{\mathrm{GL}_4}(f^{p, k}))$ (flipping sign relative to
   $+\frac{1}{3}$ in $\mathrm{GL}_3$).

## Scope, Residual Spectrum & Prior-Art Attribution

* **Known inputs in Clauses (1)–(4)**: Clauses (1)–(4) act as non-vacuity and definition-fidelity
  witnesses. For non-normal quartic fields $E = \mathbb{Q}[X]/(P(X))$ (e.g. $X^4 - 2$ with $D_4$
  closure, or generic $A_4, S_4$ quartics), holomorphy of $\zeta_E(s)/\zeta_{\mathbb{Q}}(s)$ uses
  **Uchida / van der Waall (1975)** via the solvable Galois closure $M / \mathbb{Q}$
  ($G = \operatorname{Gal}(M / \mathbb{Q}) \le S_4$): the three signed pair-partition vectors
  $(e_1 + e_2) - (e_3 + e_4)$, $(e_1 + e_3) - (e_2 + e_4)$, $(e_1 + e_4) - (e_2 + e_3)$ decompose
  the 3D augmentation representation $\operatorname{Ind}_{\operatorname{Gal}(M/E)}^G(\mathbf{1})
  \ominus \mathbf{1}_G$ into a direct sum of $1, 2,$ or $3$ monomial representations induced from
  non-trivial 1D characters on subfields of $M$ (`TruthMines.Core.NumberTheory.Artin.AnalyticLead` +
  `Continuation.L_analytic_proof`), while $\Lambda_E(s) = \Lambda_E(1 - s)$ and local Gorenstein
  factors come from Tate (`TruthMines.Core.NumberTheory.Arith.Thesis.Test.Z_fe`, `CodifferentHaar`)
  and Yun (`arXiv:1303.2420`, Theorems 1.2 & 2.5, Corollary 4.6). (Note: `IntermediatePoleCancel.lean`
  is an internal algebraic helper analogous to Deng–Espinosa Lemma 10, not a standalone claim.)
* **Non-regular elliptic classes, Speh residual spectrum & asymptotic remainders**:
  1. Full $I_{\mathrm{ell}}(f^{p, k})$ on $\mathrm{GL}_4(\mathbb{Q})$ also contains non-regular
     elliptic classes ($Q(X)^2$ with irreducible quadratic $Q$, and central scalar classes when
     $4 \mid k$), which are outside $I_{\mathrm{ell}}^{\mathrm{reg}}(f^{p, k})$.
  2. Unlike $\mathrm{GL}_2$ and $\mathrm{GL}_3$, the non-tempered residual discrete spectrum of
     $\mathrm{GL}_4(\mathbb{A}_{\mathbb{Q}})$ (Moeglin–Waldspurger) contains Speh representations
     $J(\pi, 2)$ ($\pi$ cuspidal on $\mathrm{GL}_2$) in addition to $\mathbf{1}_{\mathrm{GL}_4}$.
     Only $\mathbf{1}_{\mathrm{GL}_4}$ (at $z = 0$) and $-\frac{1}{4}\operatorname{Tr}(\xi_{\mathrm{GL}_4})$
     (at $u = 0$) arise from the $\xi = 0$ zero mode; Speh residual contributions remain inside the
     dual/contour remainder terms $\Sigma_\alpha^{(4)}(\xi \neq 0)$, $\Sigma_\alpha^{(4)}(f^{p, k})$,
     $\mathcal{C}_{3, \alpha}^{(4)}, \mathcal{C}_{4, \alpha}^{(4)}$, and $\mathcal{Q}_1, \mathcal{Q}_2$,
     whose asymptotic $k \to \infty$ analysis (the Altuğ II/III stage) is future work.
