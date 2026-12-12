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
  independent of $\beta$) force trivial continuum two-point functions for uniformly bounded
  observables, and establish strong-coupling forest-gauge lattice gaps up to
  $N|\beta| < 2 \kappa_G / 28.840002$.
- **Unconditional Lean 4 claim audits**:
  - **Mills / Imscribing** ([10.5281/zenodo.24907764](https://doi.org/10.5281/zenodo.24907764),
    2026-12-06) leaves `MagneticAnalyticInputs` (uniform clustering and variance witnesses) as
    undischarged hypotheses in `clayYangMills_canonical_unconditional` and defines
    `HasYangMillsUVScaling N Q` in `ClayStatement.lean` without coupling continuum correlators of
    `Q` to Wilson lattice limits.
  - **Mitchell / PACLAND** ([10.5281/zenodo.24991058](https://doi.org/10.5281/zenodo.24991058),
    2026-12-09) claims a coupling-free dimensionless formula $\Delta = 1/(2 h^\vee)$, an unblocked
    single-plaquette character/animal spectral gap, and a factorized 4D torus bridge
    `twoPoint4(x, y) = ∏_{μ=0}^3 exp(2 β cos(x_μ - y_μ))`, which fails infinite-distance clustering
    and $SO(4)$ rotational invariance for $\beta \ne 0$.

## Pure-kernel reductions and obstructions (`TruthMines.YangMillsMassGapBarriers`)

- **Two-loop asymptotic-freedom scaling equivalence and sub-critical blow-up**: in Wilson's
  `SU(N)` coupling convention $\beta = 2 N / g_0^2$ with $b_0 = 11 N / (48 \pi^2)$,
  $b_1 = 34 N^2 / (3 (16 \pi^2)^2)$, and universal two-loop exponent
  $\gamma = b_1 / (2 b_0^2) = 51/121$, the two-loop lattice spacing
  $a(\beta) = \Lambda_L^{-1} (2 N b_0 / \beta)^{-\gamma} e^{-\beta / (4 N b_0)} \propto \beta^{+51/121} e^{-\beta / (4 N b_0)}$
  (Berg and Clarke, `arXiv:1612.07347`, Eq. (34)) satisfies $m_{\mathrm{phys}}(\beta) = 1$ when
  $\Delta_{\mathrm{lat}} = a$, and a finite continuum mass
  $m_{\mathrm{phys}} = \lim_{\beta \to \infty} \Delta_{\mathrm{lat}}(\beta)/a(\beta)$ exists iff
  $\beta^{-\gamma} e^{\beta/(4 N b_0)} \Delta_{\mathrm{lat}}(\beta) \to m_{\mathrm{phys}}/(\Lambda_L (2 N b_0)^\gamma)$.
  Every sub-critical lower bound $\Delta_{\mathrm{lat}}(\beta) \ge C \beta^{-k} e^{-\alpha \beta}$
  with $\alpha < 1/(4 N b_0)$ (including spacing-uniform bounds, single-plaquette Bessel heat-kernel
  gaps $\asymp 1/(4\beta)$, and coupling-free constants $1/(2 N)$) forces divergence of the rescaled
  physical mass $m_{\mathrm{phys}}(\beta) \to +\infty$ (and, when paired with a $\beta$-uniform
  exponential clustering bound $|S_2^c(\beta)| \le M e^{-m_{\mathrm{phys}}(\beta) r}$ at fixed
  physical separation $r > 0$ with $M$ independent of $\beta$, forces $S_2^c(\beta) \to 0$), while
  super-critical decay $\alpha > 1/(4 N b_0)$ forces $m_{\mathrm{phys}}(\beta) \to 0$.
- **Four-dimensional Bianchi constraint locus and periodic torus kernel failure**: in $d = 2$
  plaquettes match spanning-tree chords ($|P(\Lambda_L)| - \beta_1(\Lambda_L) = 0$), whereas in
  $d = 4$ $|P(\Lambda_L)| - \beta_1(\Lambda_L) = 3 L^4 + 4 L^3 > 0$, every elementary 3-cube obeys
  an exact non-abelian lattice Bianchi identity $W_6 W_5 W_4 W_3 W_2 W_1 = 1$ cutting the
  6-plaquette image down to one $G$-valued constraint in $G^6$ (a proper subset parametrized by
  $G^5$ for every nontrivial group $G$—of $G$-factor codimension $1$, hence real codimension
  $\dim G$ for a Lie group $G$, such as real codimension $3$ for $G = SU(2)$—and of finite
  cardinality $|\operatorname{Im}(\partial_1)| = |G|^5 < |G|^6$ for every **finite nontrivial**
  group $G$), and $\prod_{\mu=0}^3 e^{2\beta \cos(x_\mu - y_\mu)}$ ($\beta \ne 0$) fails both
  infinite-distance clustering and $SO(4)$ invariance.
- **Minimax single-plaquette Mayer activity and uniform `SU(N)` plaquette-bound ceiling**: on any
  scalar interval $[c_0, 1]$ ($c_0 < 1$) for $\beta > 0$ and $M > 1$,
  $\min_{Z > 0} \sup_{x \in [c_0, 1]} |e^{\beta x}/Z - 1| = \frac{e^{(1-c_0)\beta}-1}{e^{(1-c_0)\beta}+1}$,
  giving the exact scalar-interval equivalence
  $\exists Z > 0,\ M \sup_{x \in [c_0, 1]} |e^{\beta x}/Z - 1| < 1 \iff \beta < \frac{\ln((M+1)/(M-1))}{1 - c_0}$.
  Evaluating on the identity $I$ and the center generator
  $\operatorname{diag}(e^{2\pi i/N}, \dots, e^{2\pi i/N}) \in Z(SU(N))$ ($N \ge 2$) yields a
  one-way obstruction on $SU(N)$: whenever $\beta \ge \frac{\ln((M+1)/(M-1))}{1 - \cos(2\pi/N)}$,
  for every $Z > 0$ there exists $U \in SU(N)$ violating the pointwise uniform ($L^\infty$)
  single-plaquette inequality $M |e^{\beta \operatorname{Re}\operatorname{Tr}(U)/N}/Z - 1| < 1$
  (for $N = 3$ the center-generator threshold is sharp since $\operatorname{Re}\operatorname{Tr}(U)/3 \in [-1/2, 1]$,
  whereas for $N \ge 4$ matrices with smaller normalized real trace such as the $\lfloor N/2 \rfloor$-th
  power of the center generator—for instance $-I \in SU(4)$—violate the bound over $SU(N)$ at
  strictly smaller $\beta$; this tests naive pointwise single-plaquette
  majorants prior to Haar link integration rather than integrated polymer weights, cf. Jansen and
  Kolesnikov, `10.1007/s10955-022-02992-6`).
- **Reflection-positive transfer equivalence, selected limiting correlator decay, and
  `ClayStatement.lean` UV-clause equivalence**: uniform contraction on $\Omega^\perp$ is equivalent
  to multi-step variance-normalized connected exponential clustering and transfers nonvanishing
  $0 < v_{\min} \le |S_2^c(t_0)|$ ($S_2^c(t_0) \ne 0$) and exponential decay
  $|S_2^c(t)| \le v_{\max} e^{-m_0 t}$ to the limiting two-point correlator of a selected observable
  sequence $A_k$ across scale-varying lattice Hilbert spaces (controlling that chosen correlator
  channel rather than unseen states of a full continuum Hamiltonian spectrum, which would require
  transfer bounds across a dense observable family); the two-time
  1D predicate `UVUncoupledContinuumPredicate` is witnessed for every `TargetGroup` by the
  Ornstein–Uhlenbeck kernel $K_m(t, s) = \frac{1}{2m} e^{-m|t-s|}$; and on the 4D `WightmanQFT4D`
  carrier of `ClayStatement.lean` (`10.5281/zenodo.24907764`), `HasYangMillsUVScaling N Q` is
  equivalent to `IsNonTrivialSeparatedQFT Q` for every fixed `Q` and every $N \ge 2$.
