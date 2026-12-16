# Coupling monotonicity of the Ising spectral gap

Status: open

## Target

[Levin and Peres, Markov Chains and Mixing Times, Ch. 26, Q2](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf).
Does increasing a single interaction in an arbitrary finite zero-field
ferromagnetic Ising model always weakly decrease the spectral gap of
heat-bath Glauber dynamics? Equivalently, is the relaxation time
coordinatewise nondecreasing? Use rate one per site. This differs
from uniform random single-site discrete time by a fixed factor.

**Published arguments.** [Nacu](https://arxiv.org/abs/math/0305056)
establishes the comparison for arbitrary couplings on a cycle.
[Kargin](https://www2.math.binghamton.edu/lib/exe/fetch.php/people/kargin/publications/kargin11_relaxation_monotone.pdf)
treats temperature monotonicity in the mean-field model. Monotonicity
at each finite time starting from the plus state fails, as shown by
[Shirai](https://catalog.lib.kyushu-u.ac.jp/opac_download_md/26428/3329_1829.pdf).

**Argument to explore.** Differentiate the gap using the increasing
odd slow eigenfunction of the reversible chain. Only the two
conditional expectations at the endpoints vary as operators. Check
whether equilibrium correlations control the signed terms. Search
small graphs and degenerate couplings for a counterexample, including
the possibility of a crossing from an almost disconnected graph.
A comparison across arbitrary interacting graphs joined at a bridge
may supply a first route beyond one-dimensional models.
