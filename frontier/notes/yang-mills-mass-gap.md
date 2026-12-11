---
status: obstructed
---

# Yang–Mills Existence and Mass Gap

Checked on 2026-12-11. The Clay Millennium Problem (Jaffe and Witten, 2000) asks for a rigorous
four-dimensional quantum Yang–Mills theory on $\mathbb{R}^4$ for every compact simple gauge group
$G$ satisfying the Wightman or Osterwalder–Schrader axioms together with a strictly positive
physical mass gap $\Delta > 0$. Across recent machine-checked lattice and continuum formalizations:

- **OpenAI Yang–Mills Working Group** ([OpenAI-YM-20261028](https://github.com/yang-mills-group/OpenAI-YM-20261028),
  2026-11) formalizes Balaban's four-dimensional Wilson-lattice renormalization-group ultraviolet
  stability program for continuum existence only, explicitly excluding the infrared mass gap.
- **Bhattacharjee, Bhattacharya, Lockwood, and Romanov** ([10.5281/zenodo.23834540](https://doi.org/10.5281/zenodo.23834540),
  2026-10-31) prove that lattice spectral gaps uniform in lattice units ($\Delta_{\mathrm{lat}} \ge c > 0$
  independent of $\beta$) force trivial continuum two-point functions, and establish strong-coupling
  forest-gauge lattice gaps up to $N|\beta| < 2 \kappa_G / 28.840002$.
- **Unconditional Lean 4 claim audits**:
  - **Mills / Imscribing** ([10.5281/zenodo.24907764](https://doi.org/10.5281/zenodo.24907764),
    2026-12-06) leaves `MagneticAnalyticInputs` (uniform clustering and variance witnesses) as
    undischarged hypotheses in `clayYangMills_canonical_unconditional` and defines
    `HasYangMillsUVScaling` without coupling continuum correlators to Wilson lattice limits.
  - **Mitchell / PACLAND** ([10.5281/zenodo.24991058](https://doi.org/10.5281/zenodo.24991058),
    2026-12-09) claims a coupling-free dimensionless formula $\Delta = 1/(2 h^\vee)$, an unblocked
    single-plaquette character/animal spectral gap, and a factorized 4D torus bridge
    `twoPoint4(x, y) = ∏_{μ=0}^3 exp(2 β cos(x_μ - y_μ))`, which fails infinite-distance clustering
    and $SO(4)$ rotational invariance for $\beta \ne 0$.

## Pure-kernel reductions and obstructions (`TruthMines.YangMillsMassGapBarriers`)

- **Two-loop asymptotic-freedom scaling equivalence and sub-critical blow-up**: the pure Yang–Mills
  two-loop exponent $\gamma = b_1 / (2 b_0^2) = 51/121$ is independent of $h^\vee \ne 0$; under
  $a(\beta) = \Lambda_L^{-1} \beta^{-\gamma} e^{-\beta / (2 b_0)}$, a finite continuum mass
  $m_{\mathrm{phys}} = \lim_{\beta \to \infty} \Delta_{\mathrm{lat}}(\beta)/a(\beta)$ exists iff
  $\beta^\gamma e^{\beta/(2 b_0)} \Delta_{\mathrm{lat}}(\beta) \to m_{\mathrm{phys}}/\Lambda_L$,
  whereas *every* sub-critical lower bound $\Delta_{\mathrm{lat}}(\beta) \ge C \beta^{-k} e^{-\alpha \beta}$
  with $\alpha < 1/(2 b_0)$ (including spacing-uniform bounds, single-plaquette Bessel heat-kernel
  gaps $\asymp 1/(4\beta)$, and coupling-free constants $1/(2 h^\vee)$) forces
  $m_{\mathrm{phys}}(\beta) \to +\infty$ and collapses separated connected correlators to $0$.
- **Four-dimensional Bianchi hypersurface and periodic torus kernel failure**: in $d = 2$ plaquettes
  match spanning-tree chords ($|P(\Lambda_L)| - \beta_1(\Lambda_L) = 0$), whereas in $d = 4$
  $|P(\Lambda_L)| - \beta_1(\Lambda_L) = 3 L^4 + 4 L^3 > 0$, every elementary 3-cube obeys an exact
  non-abelian lattice Bianchi identity cutting the 6-plaquette image down to a codimension-1
  hypersurface of cardinality $|G|^5 < |G|^6$, and $\prod_{\mu=0}^3 e^{2\beta \cos(x_\mu - y_\mu)}$
  ($\beta \ne 0$) fails both infinite-distance clustering and $SO(4)$ invariance.
- **Minimax Mayer activity and `SU(N)` polymer ceiling**: for any normalized plaquette functional
  attaining $c_0 < 1$ and $1$, $\min_{Z > 0} \max_{x \in \{c_0, 1\}} |e^{\beta x}/Z - 1| =
  \frac{e^{(1-c_0)\beta}-1}{e^{(1-c_0)\beta}+1}$, forcing unblocked animal/polymer contraction with
  branching $M > 1$ on $SU(N)$ ($N \ge 2$, center trace $\cos(2\pi/N) < 1$) to break down at
  $\beta_{\max}(N, M) = \frac{\ln((M+1)/(M-1))}{1 - \cos(2\pi/N)} < \infty$.
- **Reflection-positive transfer equivalence and UV-decoupling blindness**: uniform contraction on
  $\Omega^\perp$ is equivalent to multi-step variance-normalized connected exponential clustering and
  transfers $0 < v_{\min} \le |S_2^c(t_0)|$ and $|S_2^c(t)| \le v_{\max} e^{-m_0 t}$ across
  scale-varying lattice Hilbert spaces, whereas UV-uncoupled continuum predicates are satisfied
  trivially for every group (including `Unit`) by the Ornstein–Uhlenbeck kernel
  $K_m(t, s) = \frac{1}{2m} e^{-m|t-s|}$.
