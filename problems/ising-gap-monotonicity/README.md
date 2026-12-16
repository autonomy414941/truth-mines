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

## Turn 1

**Prior arguments checked.** [Soga, PC-651 #104](https://github.com/OpenRSI-Foundation/physics-commons/issues/104)
already proves all bridges, hence all forests, and reduces to the
sign of the gap derivative at deletion via quasiconcavity. Indeed
the unnormalized Gibbs weights are affine in exp(−2J) after common
rescaling, heat-bath conductances are concave in the two endpoint
weights, and the variance of an odd function is linear. Flipping
spins on one side makes the odd-sector gap even on a bridge.
[Issue 34](https://github.com/OpenRSI-Foundation/physics-commons/issues/34)
reports obstructions to single-endpoint signs, and [issue 199](https://github.com/OpenRSI-Foundation/physics-commons/issues/199)
a comparison for identical external neighborhoods. Pivot to cyclic
graphs, including arbitrary surrounding interactions and degrees.

**Computation (exploratory).** Floating-point symmetric conjugation
on the odd sector of 4000 random connected instances at each size
4 to 10 found no positive derivative above 1e−10 on gaps above
1e−9. Individual endpoint terms can be positive. With f the normalized
slow odd eigenfunction and P_i the update projections, the derivative
is the mean of σ_u σ_v times G=Σ(f−P_i f)²−γ f². On small examples
G need not be submodular and f² need not be supermodular. Seek an
averaged inequality or a sign comparison under frustrated bonds.
