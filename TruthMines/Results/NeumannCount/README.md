# A dimension-free Neumann counting bound

For every finite-volume measurable set $\Omega \subset \mathbb{R}^d$ ($d \ge 1$) and every
energy $\Lambda > 0$, [`neumann_quarter`](Solution.lean) (specified in
[`Statement.lean`](Statement.lean) and proved in [`Counting.lean`](Counting.lean)) shows that
every integer $k$ strictly below one quarter of the Weyl term admits $k+1$ smooth trial
functions whose every nonzero linear combination has positive $L^2(\Omega)$ mass and Dirichlet
energy strictly below $\Lambda$ times its mass.

The construction uses plane waves sampled from a frequency ball together with a uniform bound
on the weighted volume of ball overlaps (`Fourier.lean`, `Moments.lean`, `Radius.lean`,
`Lens.lean`, `OverlapBound.lean`, `Sampling.lean`, `Frequency.lean`, `Waves.lean`,
`Forms.lean`, `Positive.lean`, `Counting.lean`).
