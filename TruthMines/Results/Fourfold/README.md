# A zero-free interval for fourfold products

[Statement](Statement.lean) and [proof](Solution.lean) of
`TruthMines.Results.Fourfold.fourfold`, Theorem 3 of the
[paper](../../../papers/fourfold/main.tex).

For four nonnegative squared traces $x_i$ and the real part $z$ of
a tensor trace with $z^2\le\prod_i x_i$, form the two families
$a_i=x_i-1$ and $b_i=x_i^2-3x_i+1$. Suppose the traces admit common
positively weighted expansions of the real negative logarithmic
derivatives of holomorphic functions, after removing allowed poles.
The functions have relative size at most $e^L$ on $|w-1|\le12$
and are nonzero on its part with $\Re w>0$. See `System` for the
full list of single and pair traces, including the alternative
for two coincident fourth powers. The target function for $z$ then
has **no real zero** on $[-10^{-14}/L,0]$ for $L\ge1$.
No location or multiplicity information is assumed for zeros on or
to the left of the imaginary axis.

## Application and comparison

With $w=200(s-1)$ the result gives the effective logarithmic region
without an exceptional Landau–Siegel zero in Theorem 1 of the paper.
It concerns the degree-sixteen Rankin–Selberg function of two tensor
transfers from four pairwise twist-inequivalent cuspidal representations
on $\mathrm{GL}_2$ over a fixed number field. Each is outside the
dihedral, tetrahedral and octahedral types. All conductors, the
unitary Hecke twist and the height vary simultaneously. The four
squared traces are the squared moduli of the local two-dimensional
traces at each prime power. Section 4 supplies the application on
paper using existing automorphic transfer, pole and growth theorems,
including [Thorner–Zhao, Corollary 3.6](https://arxiv.org/abs/2601.04189v1)
in the coincidence case. The Lean claim concerns the general analytic
theorem and does not formalize those automorphic inputs.

Even with trivial central characters and twist, the standard region
in [Thorner, (1.4)–(1.5)](https://arxiv.org/abs/2608.12257v1) allows one
simple real zero. Theorem 1.2 there uses an ineffective small inverse
power with one partner fixed. [Zhao](https://arxiv.org/abs/2508.06423v3)
and [Thorner–Zhao, Theorem 1.3](https://arxiv.org/abs/2601.04189v1)
exclude exceptional zeros for several triple products. Four independent
degree-two factors give a pair of varying cuspidal degree-four transfers.

## Proof map

* Core [EulerHalfDisk](../../Core/NumberTheory/Analytic/DirichletZeros/EulerHalfDisk.lean)
  uses the canonical quantitative Borel–Carathéodory estimate and halves the
  relative growth budget at each zero removed. It proves the one-sided
  estimates, including the full contribution of a hypothetical zero.
* `Pairs` uses all three complementary pairings to control a cubic sum.
  `Positive` proves the two polynomial inequalities for unbounded inputs.
  After collecting the terms in (8), the coefficient of the constant
  is $5999874$. Four diagonal squares cost one additional pole each.
  The coefficient of the target is $6000000$, leaving a gap of $122$.
  The coincidence case uses (10) multiplied by twelve.
* Core `EulerHalfDisk.Bound` retains convergence under weighted addition of signed traces.
  `Costs` sums the pointwise inequalities and proves the two strict
  contradictions. `Solution` uses the single sample $u=10^{-8}/L$.

[Witness.lean](../../../papers/fourfold/Witness.lean) verifies both
branches independently of the solution, using the first four Catalan
moments and the squared traces of two conjugate icosahedral rows.
The target $w+5$ has a zero inside the disk. The examples test
consistency. Section 4 establishes the number-theoretic application.
[check.py](../../../papers/fourfold/check.py) provides optional exact
symbolic checks and stress tests. Neither file is used by the proof.
