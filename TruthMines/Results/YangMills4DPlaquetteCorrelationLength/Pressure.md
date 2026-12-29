# Joint weak-coupling pressure limit for periodic SU(N)

[The joint limit](PeriodicWilsonPressureTheorem.lean) identifies the
one-loop constant of the normalized Wilson pressure for all $N\ge2$,
$\beta\to\infty$, and $\min_i L_i/\log\beta\to\infty$, with no parity
restriction. The quantitative theorem uses fixed $c_N,C_N$ and
error $C_N\log\beta/n$ for $4\le n\le\beta^p$, $p<1/18$, $L_i\ge2n$
(the threshold depends on $p$). Here $c_N$ is the shrinking-ball Haar
density in the orthonormal exponential chart.

[Axial determinants](BoxAxialDispersion.lean), [quadrature](BoxMaxwellPressureEstimate.lean),
and [whole-tile comparison](WilsonPressureAssembly.lean) use local Haar,
Maxwell Gaussians, forest gauge, and explicit large-field bounds.

- [Faria da Veiga–O'Carroll](https://doi.org/10.1016/S0034-4877(25)00035-7)
  give scaled periodic $SU(N)$ stability in Eqs. (22)–(23). In the joint
  weak-coupling regime above, the limit is unique and given in terms
  of $c_N$. This is not their fixed-coupling continuum step.
- [Chatterjee, Thm. 2.1](https://arxiv.org/pdf/1602.01222#page=3) treats
  $U(N)$ open cubes with boundary counterterms, allowing independent
  sizes and coupling. [Brennecke, Thm. 2](https://link.springer.com/article/10.1007/s10955-026-03649-4)
  identifies the Gaussian Maxwell term, not the Wilson limit.
- [Eriksson](https://airr.science/papers/ARR-2026-70PXF1E9VQ9S49KY/versions/v1/ARR-2026-70PXF1E9VQ9S49KY-v1.pdf):
  Thm. 1.4 gives a finite periodic all-rank lower bound, not one-loop
  sharp; Thm. 1.5 gives a sharp-constant $SU(2)$ infinite-volume lower
  bound with stronger $\beta^{-1/3}$ error. Its attribution of the
  $SU(N)$ result is broader than Chatterjee's stated $U(N)$ theorem.
- [Wang, §5](https://github.com/whyqqe/wilson-cylinders/blob/77e43e1947e9d8514dcb4d58bdcb7ff37fc54b2e/paper/WilsonCylinders.tex):
  stronger $SU(2)$ two-sided vacuum error $\beta^{-1/4}\log\beta$ on
  even cylinders with spatial sides at least $\lfloor\beta^{1/4}\rfloor$.

This is not a mass-gap or continuum-limit result.
