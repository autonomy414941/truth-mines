# Weak-Coupling Axial Real-Trace Plaquette Decay-Rate Vanishing and Extended-Real Correlation-Length Divergence in Periodic 4D `SU(N)` Lattice Gauge Theory

For the separate finite-volume free-energy theorem on the same Wilson model,
see [Uniform weak-coupling pressure](Pressure.md).

**Scope.** This package formalizes a periodic, real-trace, coordinate-axis weak-coupling theorem for
elementary-plaquette connected correlations in four-dimensional compact `SU(N)` (`N ≥ 2`) Wilson
lattice gauge theory, providing partial progress on
[Sourav Chatterjee, *Yang–Mills for probabilists*, Problem 5.1(ii), p. 9](https://arxiv.org/abs/1803.01950).

The [positive-band theorem and proof guide](Mesoscopic/README.md) also give a
two-sided $r^{-8}$ asymptotic on growing weak-coupling scales. For all
sufficiently large $\beta$, after subtracting $\lim_{n\to\infty} C_\mu(n)$,
the strictly positive remainder has an exponential decay rate bounded above
by $O_N(\beta^{-1/360}(\log\beta)^{2/15})$ in lattice units.

For `N ≥ 2`, inverse coupling `β > 0` in the normalized action
$$S_W(\beta, U) = \beta \sum_{p} \Bigl(1 - \frac{1}{N}\operatorname{Re}\operatorname{Tr} U_p\Bigr)$$
(so $\beta = N \beta_{\mathrm{Ch}}$ for $SU(N)$ relative to Chatterjee's unnormalized trace action, specializing to $\beta = 2 \beta_{\mathrm{Ch}}$ for $SU(2)$), and any
weak subsequential infinite-volume limit $\mu$ (`IsEvenTimePeriodicLimit N β μ`) of finite periodic
4D tori $(\mathbb{Z}/L_{k,0}\mathbb{Z})\times\cdots\times(\mathbb{Z}/L_{k,3}\mathbb{Z})$ with even
temporal extent $L_{k,0} = 2 M_k$ and $L_{k,\nu} \to \infty$ (with **no parity restriction** on the
spatial side lengths $L_{k,1}, L_{k,2}, L_{k,3}$; non-vacuity witnessed unconditionally by
`exists_evenTimePeriodicLimit` in [PeriodicInfiniteVolumeLimit.lean](PeriodicInfiniteVolumeLimit.lean)),
let
$$B_x(\omega) = \beta\Bigl(1 - \frac{1}{N}\operatorname{Re}\operatorname{Tr} U_{x,12}(\omega)\Bigr),
\qquad C_\mu(r) = \operatorname{Cov}_\mu(B_0, B_{r e_0}) \quad (r \in \mathbb{N}).$$

The main theorems in [Main.lean](Main.lean) establish (with zero `sorry` and only standard Lean
axioms `[propext, Classical.choice, Quot.sound]`):
1. **Strict positivity, exact axial decay limit, and weak-coupling upper bound**
   (`plaquetteAxialCorrelator_pos_and_decayRate_le` in [Main.lean](Main.lean)):
   there exist $\beta_1(N) > 1$ and $K_N > 0$ such that for every $\beta \ge \beta_1(N)$ and every
   `IsEvenTimePeriodicLimit N β μ`,
   - $C_\mu(r) > 0$ for all $r \in \mathbb{N}$ and $C_\mu(r)^2 \le C_\mu(r-1) C_\mu(r+1)$ for all $r \ge 1$;
   - $r \mapsto C_\mu(r+1)/C_\mu(r)$ is monotone non-decreasing with limit $r_{\mathrm{edge}}(\mu) \in (0, 1]$;
   - $\lim_{r \to \infty} -\frac{\log C_\mu(r)}{r} = M_\mu := -\log r_{\mathrm{edge}}(\mu)$;
   - $0 \le 1 - r_{\mathrm{edge}}(\mu) \le M_\mu \le K_N \, \beta^{-1/384} (\log \beta)^{35/32}$
     (a qualitative divergence bound via mesoscopic tile coupling and $C_\mu(0) \le 4\beta^2$, not a
     sharp asymptotic exponent).
2. **Uniform weak-coupling vanishing of the axial decay rate and divergence of the extended-real axial correlation length**
   (`plaquetteAxialDecayRate_uniform_tendsto_zero`, `axialCorrelationLengthENN`,
   `axialCorrelationLengthENN_one`, `plaquetteAxialCorrelationLengthENN_uniform_tendsto_top` in
   [Main.lean](Main.lean)):
   $\lim_{\beta \to \infty} \sup_{\mu} M_\mu = 0$ uniformly over all `IsEvenTimePeriodicLimit N β μ`,
   and defining the extended-nonnegative-real axial correlation length
   $$\xi_{\mathrm{axis}}(\mu) := \bigl(\operatorname{ofReal}(-\log r_{\mathrm{edge}}(\mu))\bigr)^{-1} \in [0, \infty]$$
   (`axialCorrelationLengthENN r_edge : ℝ≥0∞`, where $0^{-1} = \top$), for every threshold
   $M \in \mathbb{R}_{\ge 0}$ there exists $B > 1$ such that $\xi_{\mathrm{axis}}(\mu) > M$ for all
   $\beta \ge B$ and all `IsEvenTimePeriodicLimit N β μ` (including $r_{\mathrm{edge}}(\mu) = 1$,
   where $\xi_{\mathrm{axis}}(\mu) = \top$).

**Scope relative to Chatterjee's Problem 5.1 and explicit non-claims.** In Section 5 of
[arXiv:1803.01950](https://arxiv.org/abs/1803.01950) (p. 9, following Section 3 p. 4 and Section 4
p. 8), Eq. (5.1) defines the connected correlation $\langle W_{\gamma_1} W_{\gamma_2}\rangle -
\langle W_{\gamma_1}\rangle\langle W_{\gamma_2}\rangle$ of two fixed-length Wilson loops
$W_\gamma = \operatorname{Tr}(U_\gamma)$ on weak limits of finite hypercubes in $\mathbb{Z}^n$, and
**Problem 5.1** specifically takes any compact non-Abelian Lie subgroup $G \subseteq U(N)$ ($N \ge 2$),
any infinite-volume weak limit of finite-cube 4D lattice gauge theories with gauge group $G$ at
inverse coupling $\beta > 0$, and the correlations $f_\beta(x)$ between $W_{p_0}$ and $W_{p_x}$ for
the nearest elementary plaquettes $p_0, p_x$ ($x \in \mathbb{R}^4$), asking for (i) fixed-$\beta$
existence of $\xi(\beta) \in (0, \infty)$ with $\lim_{|x|\to\infty} (\log f_\beta(x))/|x| = -1/\xi(\beta)$
and (ii) $\lim_{\beta\to\infty} \xi(\beta) = \infty$. The theorems here establish a restricted
periodic, real-trace, coordinate-axis `SU(N)` ($N \ge 2$) variant of Problem 5.1(ii):
- **Gauge group & observable**: Specializes $G$ from general compact non-Abelian Lie subgroups
  $G \subseteq U(N)$ ($N \ge 2$) to `SU(N)` ($N \ge 2$), and uses the real-trace $(1, 2)$-plaquette
  defect $\beta(1 - \frac{1}{N}\operatorname{Re}\operatorname{Tr} U_{x,12})$ (whose connected
  covariance matches $\operatorname{Cov}(W_{p_0}, W_{p_x})$ up to scale for $SU(2)$ where
  $\operatorname{Tr} U_p \in \mathbb{R}$, but differs from the full complex trace
  $W_p = \operatorname{Tr} U_p$ for $N \ge 3$).
- **Boundary conditions**: Infinite-volume states are subsequential weak limits of even-time
  **periodic 4D tori** (`IsEvenTimePeriodicLimit`); no equivalence between periodic-torus limits and
  finite-cube boundary-condition limits is proved or claimed.
- **Direction & channel**: Displacements are restricted to $x = r e_0$ ($r \in \mathbb{N}$) of a
  fixed $(1, 2)$-orientation plaquette along a lattice coordinate axis rather than general
  $x \in \mathbb{R}^4$ with nearest plaquette $p_x$ (where strong-coupling lattice anisotropy breaks
  a single isotropic radial rate). Moreover, $1 - r_{\mathrm{edge}}(\mu)$ is the adjacent-lag ratio
  deficit in this $(1, 2)$-plaquette channel and is not identified with the full transfer operator's
  nontrivial spectral edge.
- **Fixed-$\beta$ finiteness & rate sharpness**: Problem 5.1(i)'s fixed-$\beta$ positivity
  $M_\mu > 0$ ($\xi_{\mathrm{axis}}(\mu) < \top$) is not proved at weak coupling (allowing
  $M_\mu = 0$ at finite lattice spacing, mapped to $\xi_{\mathrm{axis}}(\mu) = \top$), the exponent
  $1/384$ is a qualitative divergence bound rather than a sharp asymptotic rate, and no continuum
  four-dimensional Yang–Mills quantum field theory is constructed.

## Proof Architecture

- [Core/MeasureTheory/GaugeTheory/SUNHaar.lean](../../Core/MeasureTheory/GaugeTheory/SUNHaar.lean),
  [Core/MeasureTheory/GaugeTheory/Lattice4DWilson.lean](../../Core/MeasureTheory/GaugeTheory/Lattice4DWilson.lean),
  [TimeReflectionAction.lean](../../Core/MeasureTheory/GaugeTheory/TimeReflectionAction.lean),
  [OSReflectionPositivity.lean](../../Core/MeasureTheory/GaugeTheory/OSReflectionPositivity.lean),
  [TimeShift.lean](../../Core/MeasureTheory/GaugeTheory/TimeShift.lean),
  [TimeShiftAndZeroSlice.lean](TimeShiftAndZeroSlice.lean),
  [SliceCorrelatorHankel.lean](SliceCorrelatorHankel.lean),
  [LinkReflectionGeometry.lean](../../Core/MeasureTheory/GaugeTheory/LinkReflectionGeometry.lean),
  [LinkReflectionAction.lean](../../Core/MeasureTheory/GaugeTheory/LinkReflectionAction.lean),
  [Core LinkReflectionPositivity.lean](../../Core/MeasureTheory/GaugeTheory/LinkReflectionPositivity.lean), and
  [link reflection correlators](LinkReflectionPositivity.lean):
  compact `SU(N)` bi-invariant probability Haar measure, [4D periodic Wilson Gibbs law](../../Core/MeasureTheory/GaugeTheory/FiniteVolumeWilsonMeasure.lean),
  site-hyperplane reflection positivity ($L_0 = 2 M$ with $M \ge 1$, all $\beta \in \mathbb{R}$,
  giving $|C_O(\tau)| \le C_O(0)$ and even-lag non-negativity $0 \le C_O(2t) \le C_O(0)$ for
  $t \le M$), and link-hyperplane Osterwalder–Seiler reflection positivity ($L_0 = 2 M$ with
  $M \ge 2$ and $\beta \ge 0$, arbitrary spatial side parities) yielding **half-torus** sampled
  shifted Hankel positivity ($C_O(\tau_i + \tau_j + 1)$ for $\tau_j + 1 \le M$), all-lag
  non-negativity $0 \le C_O(\tau)$ ($\tau \in \mathbb{N}$), **half-torus** unit-step log-convexity
  $C_O(\tau)^2 \le C_O(\tau-1) C_O(\tau+1)$ ($1 \le \tau \le M$), and **half-torus** unit-step
  monotonicity $C_O(\tau_2) \le C_O(\tau_1)$ ($\tau_1 \le \tau_2 \le M$).
- [PeriodicInfiniteVolumeLimit.lean](PeriodicInfiniteVolumeLimit.lean):
  sequential Prokhorov compactness on `(ℤ⁴ × Fin 4) → SU(N)`, non-vacuity witness
  `exists_evenTimePeriodicLimit`, infinite-volume transfer of OS unit-step log-convexity, and the
  mesoscopic-to-asymptotic propagation theorem `logConvex_antitone_pos_and_rate_le`
  ($C(r_*) > 0 \implies \forall r, C(r) > 0$ and $-\log r_{\mathrm{edge}} \le r_*^{-1}\log(C(0)/C(r_*))$).
- [FreeMaxwellPlaquetteCovariance.lean](FreeMaxwellPlaquetteCovariance.lean) and
  [TileMaxwellComparison.lean](TileMaxwellComparison.lean):
  finite-box orthogonal projection `boxMaxwellProj m` onto $\operatorname{im}(d_B)$, infinite-volume
  4D Fourier Maxwell operator `infMaxwellBoxOp m` restricted to `BoxPlaquette m`, positive-semidefinite
  projection domination $0 \preceq Q_\infty \preceq P_B$, $O(n^3)$ boundary Euler trace-deficit bound
  $(|E_B| - |V_B| + 1) - |P_B|/2 \le 16 n^3 + 1$, box-summed propagator discrepancy bound
  `sum_abs_boxMaxwellProj_sub_propagator_le` ($\le 16 n^3 + 1$ across `boxAxialSites m r` for
  $1 \le m_\nu \le 2n$; combined with `card_boxAxialSites_ge` giving $\ge n^4/8$ pairs under
  $4 \le n$, $4 r \le n$, $n \le m_\nu$, this controls the average discrepancy at $O(1/n)$ without
  vanishing pointwise at corners) and box-summed Wick comparison `sum_wick_boxMaxwellProj_ge`, plus
  the non-asymptotic free Maxwell lower bounds $g(r) \ge c_0 r^{-4}$ and
  $\frac{N^2 - 1}{2} g(r)^2 \ge c_N r^{-8}$ for all $N \ge 2$, $r \ge 1$.
- [PlaquetteLinearization.lean](PlaquetteLinearization.lean) and
  [SUNLieChartAndHaar.lean](SUNLieChartAndHaar.lean):
  orthonormal real $\mathfrak{su}(N)$ basis, determinant-$1$ exponential chart around $1 \in SU(N)$ (`sunExp` in [SUNSchurWeingarten.lean](../../Core/MeasureTheory/GaugeTheory/SUNSchurWeingarten.lean)),
  continuous local Haar Lebesgue density factor $j(x)$ satisfying evenness $j(-x) = j(x)$ and
  $|j(x) - 1| \le C_{\mathrm{jac}} \|x\|_2^2$, metric small-ball Haar lower bounds, and
  non-asymptotic four-exponential plaquette linearization bounds.
- [GaussianMomentsAndWick.lean](GaussianMomentsAndWick.lean) and
  [GaussianTransportation.lean](GaussianTransportation.lean):
  exact multi-color Gaussian quadratic Wick covariance identity, full connected-covariance
  perturbation bound `covariance_ge_wick_sub_of_l2Coupling` (controlling both uncentered product and
  subtracted one-point expectations under an $L^2$ coupling with $\|v_0\|_2^2 \le 1$, $\|v_r\|_2^2 \le 1$,
  and $0 \le \varepsilon \le 1$), Knothe–Rosenblatt `2 Ent` transport
  bound (`integral_normSq_knotheTransport_sub_le`) for continuous densities bounded strictly away
  from zero and above, and the exported exact-marginal relaxed `2 Ent + 1` Gaussian transport
  coupling (`stdNormalPi_relaxed_T2_coupling`, carrying an additive `+ 1` slack unlike standard
  general Talagrand $T_2(1)$) for continuous non-negative compactly supported densities.
- [TileTreeGaugeAndEntropy.lean](TileTreeGaugeAndEntropy.lean) and
  [TileEntropyAndGaussianCoupling.lean](TileEntropyAndGaussianCoupling.lean):
  4D periodic torus partition into mesoscopic boxes of side scale $n = \lfloor \beta^{1/24}\rfloor$,
  coordinate-ordered spanning-forest gauge fixing, cross-tile partition-function ratio, multi-tile
  relative-entropy subadditivity, good-tile Gaussian $L^2$ plaquette coupling (absorbing the `+ 1`
  slack from `stdNormalPi_relaxed_T2_coupling` into $O(n^3 \log \beta)$), and the finite-torus
  connected covariance lower bound `wilsonPeriodic_mesoscopic_plaquetteCovariance_lowerBound`:
  $$C_{N, L, \beta}(r) \ge \frac{c_{\mathrm{cov}}}{r^8} - C_{\mathrm{err}} \, \beta^{-1/48} (\log \beta)^{3/4}.$$
- [Main.lean](Main.lean):
  transfers the mesoscopic lower bound to every `IsEvenTimePeriodicLimit N β μ`, balances the
  $r^{-8}$ free-Maxwell Wick signal against the $\beta^{-1/48}(\log\beta)^{3/4}$ single-scale
  ($n = \lfloor\beta^{1/24}\rfloor$) tile-coupling error at test separation
  $r_*(\beta) = \lfloor \kappa \beta^{1/384}(\log \beta)^{-3/32}\rfloor$ (explaining the non-sharp
  $1/384$ exponent), and proves the decay-rate vanishing and extended-real correlation-length
  divergence theorems.

## Relation to External Literature and Formalizations

- [Sourav Chatterjee, *Yang–Mills for probabilists*, arXiv:1803.01950](https://arxiv.org/abs/1803.01950)
  (Problem 5.1, p. 9) poses, for any compact non-Abelian Lie subgroup $G \subseteq U(N)$ ($N \ge 2$)
  and any infinite-volume weak limit of finite-cube 4D lattice gauge theories, (i) existence of the
  nearest-elementary-plaquette connected exponential decay rate $1/\xi(\beta) \in (0, \infty)$ for
  $W_p = \operatorname{Tr} U_p$ and (ii) weak-coupling divergence $\lim_{\beta \to \infty} \xi(\beta) = \infty$.
  This package advances Problem 5.1(ii) in the periodic, real-trace, coordinate-axis
  elementary-plaquette `SU(N)` ($N \ge 2$) variant described above.
- [adambetka2/mathematics PR #22](https://github.com/adambetka2/mathematics/pull/22) formalizes for
  **$SU(2)$ ($N = 2$)** a strong-coupling refutation of the literal isotropic radial limit via
  lattice anisotropy and proves existence of the fixed-$\beta$ axial limit
  $\lim_{k \to \infty} k^{-1} \log f_\mu(k) = \log r_{\mathrm{edge}}(\nu_\beta)$ along
  $2(j+2)\times(2j+3)^3$ periodic boxes with lower bound
  $r_{\mathrm{edge}}(\nu_\beta) \ge \frac{\beta^4}{16(64+\beta^4)} e^{-28\beta} \to 0$ as $\beta \to \infty$,
  explicitly leaving the weak-coupling limit $1 - r_{\mathrm{edge}}(\nu_\beta) \to 0$
  ($\lim_{\beta \to \infty} \xi_{\mathrm{axis}}(\beta) = \infty$) open (`ym/notes/neon-plaquettes.md`, §5.2).
  The present package proves that weak-coupling limit quantitatively as
  $0 \le 1 - r_{\mathrm{edge}}(\mu) \le -\log r_{\mathrm{edge}}(\mu) \le K_N \beta^{-1/384}(\log \beta)^{35/32}$
  and $\xi_{\mathrm{axis}}(\mu) \to \top$ in $\mathbb{R}_{\ge 0,\infty}$ for **all $SU(N)$ ($N \ge 2$)**
  and arbitrary spatial side parities.
- [K. Remondière, Zenodo note v1.3, doi:10.5281/zenodo.24157181](https://doi.org/10.5281/zenodo.24157181)
  is an unrefereed preprint restricted to **$SU(2)$ ($N = 2$)** claiming that the transfer-matrix
  spectral gap tends to zero at weak coupling. Even for $SU(2)$, vanishing of the global
  transfer-matrix spectral gap does not imply vanishing of the exponential decay rate for the
  specific elementary-plaquette connected correlator (which could a priori have zero overlap with
  the gap-realizing sector); the present package machine-checks observable-specific real-trace
  $(1, 2)$-plaquette decay-rate vanishing for all $SU(N)$ ($N \ge 2$). Similarly, the unrefereed
  Zenodo record [L. Eriksson, doi:10.5281/zenodo.25234412](https://doi.org/10.5281/zenodo.25234412)
  discusses mixing-collapse and large-$N$ multi-plaquette decay bounds rather than fixed-$N \ge 2$
  weak-coupling connected-plaquette lower bounds or correlation-length divergence.
- [K. Osterwalder and E. Seiler, *Ann. Phys.* 110 (1978), 440–471](https://doi.org/10.1016/0003-4916(78)90039-8)
  establishes reflection positivity and strong-coupling ($\beta \ll 1$) cluster expansion decay.
- [S. Chatterjee, *J. Funct. Anal.* 271 (2016), 2944–3005, arXiv:1602.01222](https://arxiv.org/abs/1602.01222)
  computes the leading weak-coupling free energy of $U(N)$ lattice gauge theory without separated
  two-plaquette connected correlation lower bounds, while
  [S. Chatterjee, *Comm. Math. Phys.* 377 (2020), Theorem 1.1, 607–643, arXiv:1811.09770](https://arxiv.org/abs/1811.09770)
  approximates weak-coupling Wilson-loop expectations for the Ising gauge group $\mathbb{Z}_2$ by
  $\exp(-2 \ell e^{-12\beta})$ (whose perimeter coefficient $2 e^{-12\beta} \to 0$ as $\beta \to \infty$,
  without separated two-loop connected correlation lower bounds), whereas
  [A. Adhikari and S. Cao, *Ann. Probab.* 53 (2025), Theorem 1.1, arXiv:2202.10375](https://arxiv.org/abs/2202.10375)
  proves for finite gauge groups that separated connected Wilson-loop correlations decay
  exponentially in the separation with a decay coefficient growing linearly in $\beta$ as
  $\beta \to \infty$ (diverging rather than vanishing at weak coupling).
- [P. A. Faria da Veiga and M. O'Carroll, *Rep. Math. Phys.* 95 (2025), arXiv:2205.07376](https://arxiv.org/abs/2205.07376)
  proves multi-reflection **upper** bounds on scaled plaquette correlations and $r = 0$ coincidence
  scaling for $U(N)$, without separated $r \ge 1$ lower bounds or correlation-length divergence.
