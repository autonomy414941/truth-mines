# Simultaneous Rational Lefschetz Inversion Across Split Semistable Genus-Zero Resolutions

[Statement.lean](Statement.lean) and `Solution.lean` specify and prove one theorem,
`uniruledFourfoldDegreeThreeLefschetz`, for rational correspondence systems attached to
split strictly semistable genus-$0$ curve fibrations. Its geometric specialization yields
Grothendieck's degree-$3$ Lefschetz standard conjecture $B_3(X_4)$ unconditionally across
all characteristics $p \ge 0$.

Let $X_4$ be a smooth connected projective uniruled fourfold over an algebraically closed
field $k$ of arbitrary characteristic $p \ge 0$, and let $L_{X_4} \in \mathrm{CH}^1(X_4)$
be an ample divisor class. Then there exists an **$\ell$-independent** rational algebraic
correspondence $\Phi_3 \in \mathrm{CH}^3(X_4 \times X_4)_{\mathbb{Q}}$ such that for every
invertible prime $\ell \neq p$ simultaneously (and in Betti, de Rham, or crystalline
cohomology when applicable),

$$
(\Phi_3)_* \big|_{H^5_\ell(X_4)}
  \;=\; \bigl(\cup L_{X_4} \colon H^3_\ell(X_4) \xrightarrow{\;\sim\;} H^5_\ell(X_4)(1)\bigr)^{-1}.
$$

No assumption is made on $B_2(M_3)$ or on the coniveau of $H^3(M_3)$ for a threefold base
$M_3$ of the ruling, and no descent to a finite field, Katz–Messing Frobenius polynomial,
or `[BBD82]` weight decomposition is used.

**Verification boundary.** Lean proves the entire realization-independent correspondence
theorem from the rooted-tree parent maps, the Rosati positivity condition
$\operatorname{tr}(x^\dagger x) > 0$, the cycle orthogonality identities, the Leray Betti
count, and Hard Lefschetz on $X_4$—including exact path-overlap inversion of every reduced
tree Laplacian ($\det L_{T \setminus \{\mathrm{root}\}} = 1$), construction and full-rank
saturation of the mutually orthogonal semistable projectors $P_{\mathrm{base}}, P_{\mathrm{sec}},
P_{\mathrm{bub}}$, minimal-polynomial construction of the rational Moore–Penrose
pseudoinverse in any Rosati-positive $\mathbb{Q}$-algebra (without Wedderburn or complete
reducibility axioms), algebraic Schur-complement elimination of $H^3(M_3)$, contracted-bubble
kernel annihilation $f_*(\ker M_T) = 0$, and non-vacuous rank-deficient witness models.
The passage from an arbitrary smooth projective uniruled fourfold $X_4$ to a split semistable
genus-$0$ diagram $M_3 \xleftarrow{\pi} \mathcal{U}_4 \xrightarrow{f} X_4$ uses de Jong's
semistable curve-alteration theorem, $\ell$-adic proper base change, Serre's Albanese
isomorphism with Rosati trace positivity, and Deligne's Hard Lefschetz theorem on paper.
It does not construct $\ell$-adic cohomology or de Jong alterations on schemes in Lean.

## Why $H^3(M_3)$ and Contracted Vertical Bubbles Cancel

1. **Unimodular tree-Laplacian projectors.** Over each codimension-$1$ stratum $D_i \subset M_3$,
   the non-section components of $\pi^{-1}(D_i)$ correspond to `NonRoot (trees i)` and pair by
   $-L_{T_i \setminus \{\mathrm{root}\}} = -B_i B_i^T$. Direct telescoping along root-directed
   paths gives $B_i P_i^T = P_i^T B_i = I$, so $L_{T_i \setminus \{\mathrm{root}\}}^{-1} = P_i P_i^T$
   has exact nonnegative integer entries counting shared path edges. Together with section
   disjointness $\sigma_0(M_3) \cap \mathcal{E}_{i, v} = \emptyset$ and $\dim(D_i \cap D_{i'}) \le 1 < 2$,
   the three rational correspondences $P_{\mathrm{base}}, P_{\mathrm{sec}}, P_{\mathrm{bub}} \in R$
   are mutually orthogonal idempotents whose images injectively match the Leray Betti count,
   forcing $P_{\mathrm{base}} + P_{\mathrm{sec}} + P_{\mathrm{bub}} = \mathrm{id}_{H^k(\mathcal{U}_4)}$.
2. **Elimination of arbitrary-niveau $H^3(M_3)$.** Because $f \colon \mathcal{U}_4 \to X_4$ is
   generically finite onto a fourfold, $c = \deg(f^* L_{X_4}|_{\mathcal{U}_\eta}) > 0$, so
   $\pi_*(T \cdot \pi^* u_3) = c \cdot u_3$ acts on $H^3(M_3)$ by a nonzero rational scalar
   multiple of the identity correspondence $[\Delta_{M_3}]$—requiring neither $B_2(M_3)$ nor
   coniveau-$1$ generation of $H^3(M_3)$. Subtracting $c^{-1} T \pi^* \pi_*$ eliminates the
   $H^3(M_3)$ component and leaves the Schur operator
   $S_T = (P_{\mathrm{base}} + P_{\mathrm{bub}})(T - c^{-1} T \pi^* \pi_* T)(P_{\mathrm{sec}} + P_{\mathrm{bub}})$,
   which is a rational combination of algebraic $1$-cycles between $M_3$ and $\{D_i\}$.
3. **Rosati polynomial Moore–Penrose inversion and contracted-bubble annihilation.** When $f$
   contracts vertical bubble divisors, both $T_U \colon H^3(\mathcal{U}_4) \to H^5(\mathcal{U}_4)$
   and $S_T$ have nontrivial kernels. In the Rosati-positive $\mathbb{Q}$-algebra $A_1$, setting
   $s = a^\dagger a$ gives $\ker(s^2) = \ker(s) = \ker(a)$, so factoring out a single power of $X$
   from the minimal polynomial of $s$ produces an explicit rational polynomial $q(s)$ with
   $a \cdot (q(a^\dagger a) a^\dagger) \cdot a = a$. Lifting this inner inverse to $M_T^+ \in R$
   gives $T_U M_T^+ T_U = T_U$ on $H^3(\mathcal{U}_4)$. For any $x \in H^3(X_4)$, the residual
   $w_\Delta = f^* x - M_T^+ T_U f^* x$ lies in $\ker T_U$; by the projection formula
   $L_{X_4} \cdot f_*(w_\Delta) = f_*(T_U w_\Delta) = 0$, and Hard Lefschetz injectivity on $X_4$
   forces $f_*(w_\Delta) = 0$, proving $\Phi_3 = d_f^{-1} f_* M_T^+ f^* = L_{X_4}^{-1}$.

## Comparison With Prior Work

* **Conte–Murre (*Math. Ann.* 238, 1978, 79–88)** and **Arapura (*Adv. Math.* 207, 2006,
  `arXiv:math/0502257`, Lemma 1 & Corollary)** prove the complex Hodge conjecture in $H^{2,2}(X_4)$
  for complex uniruled fourfolds, and prove the Lefschetz standard conjecture $B$ for uniruled
  threefolds, rationally connected fourfolds, and unirational fourfolds over $\mathbb{C}$. Neither
  establishes $B_3(X_4)$ when $X_4$ is uniruled over a general-type or Calabi–Yau threefold $M_3$
  with $H^{3,0}(M_3) \ne 0$ and $B_2(M_3)$ open.
* **Vial (*J. Algebraic Geom.* 2013, `arXiv:0907.3539`; *Doc. Math.* 18, 2013, `arXiv:1112.1080`,
  Theorem 1; `arXiv:1203.2650`, Theorem 7.1)** and **Achter–Casalaina-Martin–Vial (*Astérisque* 455,
  `arXiv:2007.07180`, Theorem 12)** establish $B_3$ when $\mathrm{CH}_0$ is supported in dimension
  $\le 2$ (so $H^3 = \widetilde{N}^1 H^3$ has coniveau $1$). For a fourfold uniruled over a
  niveau-$3$ threefold $M_3$, $\mathrm{CH}_0(X_4)$ has support dimension $3$ and
  $\widetilde{N}^1 H^3(X_4) \subsetneq H^3(X_4)$.
* **Katz–Messing (*Invent. Math.* 23, 1974)** and **Charles (*Comment. Math. Helv.* 2013,
  Proposition 8)** require finite-field specialization ($k = \overline{\mathbb{F}}_p$, producing
  a priori $\ell$-dependent Frobenius-polynomial projectors) or complex polarized Hodge structures.
* **Smirnov (*Invent. Math.* 128, 1997)** and **Milne (`arXiv:2011.06563`, §6; `arXiv:2612.32557`)**
  deduce $B$ from global semisimplicity of the full correspondence algebra of $X$ or from $D$; here
  semisimplicity is used only on the $H^1$ Albanese block while $H^3(M_3)$ and $H^2(M_3)$ require no
  standard conjecture.
* **Pham (`hexagon:2612.05009v1`, Dec 20, 2026)** treats Standard Conjecture $D$ over algebraic
  extensions of $\mathbb{F}_p$ conditionally on an unverified higher-dimensional divisorial Tate
  preprint, and does not prove $B_3(X_4)$ or $\ell$-independence over arbitrary algebraically closed
  fields.
