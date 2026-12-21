# VacuumShrinkingEndContinuation: Scale-Invariant Continuation at a Shrinking 4D Vacuum End

## External Problem & Context

In four-dimensional pure Einstein vacuum general relativity ($\operatorname{Ric}^{(4)}(g) = 0$, signature $(-, +, +, +)$), the Weak Cosmic Censorship Conjecture asks whether generic smooth complete asymptotically flat vacuum initial data admit maximal globally hyperbolic developments with complete future null infinity, excluding visible naked singularities.

A central local evolution obstruction at a candidate first visible singularity—highlighted in Jonathan Luk's ICM survey ([*Nonlinear wave equations in general relativity*](https://web.stanford.edu/~jluk/ICMcorrected.pdf#page=17), §4.4) and Yakov Shlapentokh-Rothman's survey ([*Weak cosmic censorship, trapped surfaces, and naked singularities for the Einstein vacuum equations*](https://comptes-rendus.academie-sciences.fr/mecanique/item/10.5802/crmeca.284.pdf#page=28), *C. R. Mécanique* **353** (2025), §§4.1, 4.5; cf. also [`arXiv:1912.08478`](https://arxiv.org/abs/1912.08478) and [`arXiv:2204.09891`](https://arxiv.org/abs/2204.09891))—is to determine sharp **scale-invariant breakdown vs. local continuation criteria** inside a maximal development at a shrinking causal end where the original time foliation may lose all volume ($O(\tau^3)$) and incur $\int_{-R}^0 H(t)\,dt = +\infty$.

Existing breakdown and local extendability theorems in 4D vacuum do not cover this regime:

- **Klainerman–Rodnianski** ([*On the breakdown criterion in general relativity*](https://arxiv.org/abs/0801.1709), *J. Amer. Math. Soc.* **23** (2010), Theorem 1.1) and **Wang** ([`arXiv:1004.2938`](https://arxiv.org/abs/1004.2938), *Comm. Pure Appl. Math.* **65** (2012), Theorem 1.1; [`arXiv:2209.00090`](https://arxiv.org/abs/2209.00090)) continue global CMC foliations under finite first-power time-integral control $\int \|k\|_{L^\infty} + \|\nabla \log n\|_{L^\infty}\,dt < \infty$.
- **Parlongue** ([`arXiv:1004.4309`](https://arxiv.org/abs/1004.4309), Theorem 1.1.4; [*Local extendability of Einstein vacuum manifolds*](https://arxiv.org/abs/1107.0473), Theorem 3.5.1) requires global maximal slices or harmonic time with $\int \|\nabla T\|_{L^\infty}\,dt < \infty$ and a surviving open subset of the initial slice under the time-vector flow.
- **Burtscher–Grant–LeFloch** ([`arXiv:1105.0168`](https://arxiv.org/abs/1105.0168), Theorem 2.4), **Czimek** ([`arXiv:1807.08306`](https://arxiv.org/abs/1807.08306), Theorem 1.4), and **Rácz** ([`arXiv:0803.0648`](https://arxiv.org/abs/0803.0648), Theorem 4.2) either control only uncommuted Bel–Robinson energy without regular endpoint continuation or assume pre-existing curvature/derivative bounds on maximal or synchronized families without maximality transfer.

## Headline Target (`Main.lean`)

- **`shrinking_vacuum_end_continuation`**:
  For every $\Lambda \ge 2$, there exists $\epsilon > 0$ (depending only on $\Lambda$) such that for **any** smooth connected Hausdorff second-countable maximal globally hyperbolic 4D Einstein vacuum development $(M, g, \Sigma)$ and any smooth oriented shrinking-cone window $\Phi : D(R) \to M$ on $D(R) = \{ -R \le t < 0,\ \|x\| \le -t \}$ ($R > 0$) with acausal base margin in $J^+(\Sigma)$, ADM bounds $\Lambda^{-1} \le n \le \Lambda$, $\Lambda^{-1} I \le h \le \Lambda I$, $\|\beta\| \le \Lambda$, lateral causal outflow $d(t + \|x\|)(V) \ge 0$ at $\|x\| = -t$, unit slice-normal $T = n^{-1}(\partial_t - \beta^i \partial_i)$, observer Riemannian metric $G = g + 2 T^\flat \otimes T^\flat$, and slice deformation maximum $H(t) = \sup_{\|x\| \le -t} |\nabla T|_G$, if
  $$\mathcal{A} = \limsup_{r \downarrow 0} \frac{\int_r^R \tau H(-\tau)^2\,d\tau}{\log(R / r)} < \epsilon^2,$$
  then there exists $p \in M$ in the **original** maximal development to which $\Phi(t, x)$ converges uniformly on $D(R)$ as $t \uparrow 0$.

No symmetry, self-similarity, bounded $\int H\,dt$, surviving slice volume, or external PDE continuation/uniqueness black box is assumed.

## Module Structure

- `Defs.lean`: 4D Lorentzian Einstein vacuum calculus, canonical `3 + 1` ADM decomposition and verified observer-Riemannian algebraic identities (`adm_metric_reconstruction4`, `admObserverCovec4_eq_and_unit`, `observerRiemannianMetric4_mul_inv`), smooth oriented manifold atlases (`SmoothOrientedAtlas4`), locally Lipschitz causal curves and Cauchy developments (`VacuumDevelopment4`), geometric maximality (`IsMaximalVacuumDevelopment4`), shrinking-cone windows (`ShrinkingVacuumEndWindow4`), and logarithmic deformation equivalence (`hasSmallLogDeformationAvg4_iff_limsup_lt`). (`0 sorry`)
- `Main.lean`: Headline statement `shrinking_vacuum_end_continuation` and four-stage proof roadmap (Draft WIP).
