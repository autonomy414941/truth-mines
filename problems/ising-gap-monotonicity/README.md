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

## Uniform high-temperature route

**Argument to check.** Seek one explicit condition, e.g.
Δ max_i Σ_j J_ij ≤ 1/100 for background maximum degree Δ, with
no size, minimum bond, connectivity or eigenvector assumptions,
and the tested edge allowed all strengths. This would give a
uniform high-temperature regime even on arbitrarily irregular
cyclic graphs. Soga's ray argument needs a profile-dependent
threshold, including inverse powers of Perron coordinates.

Let f be the increasing odd gap eigenfunction at deletion,
b_i=E[f σ_i], w_i=b_i+ε. For increasing g, E[fg]≥0 by the
Dirichlet identity. Thus Jw≤2ρw for ρ the largest row sum,
using m_i=tanh(Σ J_ij σ_j) and comparison of its discrete
derivatives with J_ij. In particular with R_ij the larger
of w_i/w_j and w_j/w_i, the row sums of J_ij R_ij are small
uniformly in ε.

On spin products χ_S construct a positive weight B(S) with
B({i})=w_i and B(S△{i}△{j})≤R_ij B(S). Integrate parity of
the labels above each threshold on a log-weight scale. For any
weight with this pair-toggle bound, Fourier l1 multiplication
by σ_i m_i has small norm via the product formula for the local
Boltzmann factors. Multiplication by D_j m_i has norm ≤2J_ij
using the tanh difference identity. The eigenfunction equation
for E[f χ_S] and the first multiplier bound imply |E[f χ_S]|≤B(S)
by a maximum principle on |S|≥2.

Apply D_i to the eigenfunction equation and compare the Fourier
mass of D_i f off the constant mode with its full mass, in both
the flat weight and B(S△{j})/w_j. The first multiplier absorbs
terms with two derivatives on f and the second controls transfer
between sites. This should give K_i=E[f σ_j (1−m_i²)D_i f]
within a small multiple of w_i w_j of γ b_i b_j. Let ε decrease
to zero. These K_i are the negatives of the endpoint contributions
to the derivative at deletion. Extend to arbitrary strengths by
the odd-sector variational interpolation. No general-temperature
proof yet.
