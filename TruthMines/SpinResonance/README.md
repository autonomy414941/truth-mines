# A logarithmic locality obstruction in the random Heisenberg chain

This is a quantitative obstruction to **uniform** full-spectrum localization in
[problem 008 on the random-field XXZ chain](https://github.com/jgmcm/problems/blob/main/catalogue/problems/008_full_spectrum_mbl_xxz.txt).
It leaves open localization with sufficiently large site-dependent fluctuations.
In particular it gives no thermalization or avalanche conclusion.

## Statement

Take one iid field on the integers, uniform on $[-W,W]$, and use its restriction
to the open chain $0,\ldots,N+1$. The Hilbert space has a complex coordinate for
each subset of down spins. In hopping units the operator in
[Hamiltonian](Hamiltonian.lean) is

$$
H=\sum_{j=0}^{N}(I-\mathrm{Swap}_{j,j+1})
   +\sum_{j=0}^{N+1}\omega_j n_j-2I,
\qquad n_j=\tfrac12 I-S^z_j.
$$

Since $\mathrm{Swap}_{j,j+1}=2 S_j\cdot S_{j+1}+I/2$, this is the isotropic
spin-$1/2$ chain at $\Delta=1$ multiplied by $-2$ and shifted by a scalar.
The field half-width in the convention with exchange coefficient one is $W/2$.

Let $K$ be a positive integer with $512\cdot 4^K\le W$.
[`logarithmic_obstruction`](LargeVolumes.lean) (all declarations are
in the namespace `TruthMines.SpinResonance`) gives the following result.
Almost surely, for **every** $R>\max(1,2048W/K)$ and every sufficiently large
$N$, there are two interior sites at distance

$$d>\frac{\log N}{\log R}.$$

For every unitary $U$ taking $H$ to a diagonal matrix and every placement of
the output bits on the integer line, at least one of these two sites $p$ satisfies

$$
\|(U X_p U^*-A)U\Omega\|>1/2
$$

for every $A$ commuting with every output down-spin projection whose assigned
center is at distance at least $d/2$ from $p$. Here $X_p$ flips spin $p$ and
$\Omega$ is the all-up unit vector. The pair is chosen before $U$ and the
placement. Which endpoint fails can depend on both. All operators supported
inside the open radius-$d/2$ ball are allowed as approximants. So are operators
with arbitrary diagonal dependence on distant bits. The estimate on one
unit vector implies the corresponding operator norm bound.

[Dressing](Dressing.lean) and [Eigenlabels](Eigenlabels.lean) connect this
statement to the more general conserved-projection formulation.
A family of commuting conserved complex orthogonal projections $P_i$ is
complete if its common bit strings have eigenspaces of complex dimension at
most one. For each such family, at one endpoint a finite subset of distant
labels satisfies

$$
\sum_{i\,\mathrm{in\ the\ subset}}\|[P_i,X_p]\Omega\|^2>1/4.
$$

In particular `no_uniform_envelope` excludes every summable upper bound as
a function of displacement for the squared commutators, simultaneously for
all injective placements, eventually in volume. The envelope may be chosen
after observing the entire field. Neither the basis nor the projections have
to respect the spin sectors.

## Probability and proof

* For a given pair at distance $n+1$ with room on both sides for buffers of
  $2n+2$ sites, set
  $p_n=(65536W^2)^{-1}(K/(2048W))^n$.
  [LocalPair](LocalPair.lean) proves that the failure probability is at most
  $1-p_n$. The event tests all volumes extending the window at once.
  For $m$ disjoint successive windows in the first $(5n+6)m$ interior sites,
  the chance of finding no such pair is at most $\exp(-mp_n)$.
  The bounds on failure hold even for outer measure.
* [Magnon](Magnon.lean) derives the three-term Jacobi relation for single
  flips in the full Hilbert space. [Occupation](Occupation.lean) and
  [Vacuum](Vacuum.lean) prove almost sure simplicity of the polarized energy
  in every finite volume. Holding all other fields fixed, eigenvectors at
  the polarized energy for two different values of a site field have
  orthogonal projections onto occupation of that site. Hence only finitely
  many values allow nonzero occupation. Compact projections and resampling
  justify the null-set argument.
* [Elimination](Elimination.lean) removes a barrier from its far end. Modulo
  the image of a ball of radius $1/64$ under $E-H$, the first interior vector
  is a combination of the endpoints. The exact coefficient through the
  middle barrier is bounded below by $\prod_j(v_j+2)^{-1}$ in either direction.
  The two outer buffers make the exterior errors small relative to this
  coefficient, without hypotheses on the exterior.
* [Well](Well.lean) and [Window](Window.lean) give changed vectors $u,v$
  within $1/32$ of the two flip vectors $x,y$. The residual in
  $(E-H)u\approx a y$ is at most $a/32$, and that in
  $(E-H)v\approx b x$ is at most $b/32$, with $a,b>0$.
  [Gram](Gram.lean) transfers two diagonal pairings to the same mixed
  pairing. For every symmetric contractive form $B$ intertwining $H$,
  $B((E-H)u,v)$ lies within $a/8$ of $aB(y,y)$ and within $b/8$ of
  $bB(x,x)$. This excludes separation by opposite signs of magnitude $1/4$.
  This step adapts the two-argument Gram error estimate in
  [Alpöge–Anonymous–Claude, affine chain transfer](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/42c14b6b850563f3ebbe22978c8aaa9965999cd9/Edition/P/AuxiliaryBounds/A/AffineChainGramTransfer.lean#L25-L94).
  The norm errors here come from exact elimination and the common mixed
  pairing from commutation. The transfer and all its inputs are reproved here.
* [Sector](Sector.lean) and [Distant](Distant.lean) reflect across a joint
  label sector. If both flips could be approximated while preserving their
  distant labels, this reflection would separate them. The proof uses
  finite approximation in the span of the label ranges.
  [Commutator](Commutator.lean) converts this to the two locality tests.
* [Tuning](Tuning.lean) uses the intermediate value theorem to choose the
  first well's energy. Conditional on the other fields, the second well may
  vary in an interval of width proportional to the transmission budget.
  [Bands](Bands.lean) and [Probability](Probability.lean) sum over $K^n$
  disjoint choices of middle barriers, one range $[s,2s]$ per site with
  $s=256\cdot4^j$. The factor $s$ in the probability cancels the factor
  $1/s$ in the tuning width. [Independent](Independent.lean),
  [Recurrence](Recurrence.lean) and [Scale](Scale.lean) give independence,
  Borel–Cantelli and the passage to all large volumes.

## Comparison

[Imbrie](https://arxiv.org/abs/1403.7837) allows resonant regions in a
different spin chain under a level-attraction hypothesis.
[Elgart–Klein](https://arxiv.org/abs/2502.01831) prove localization in
fixed energy intervals in a parameter regime depending on the interval.
[Colbois–Alet–Laflorencie](https://doi.org/10.1103/PhysRevB.110.214210)
numerically study rare systemwide correlations.
[Macera](https://arxiv.org/abs/2307.07626) and
[He](https://doi.org/10.5281/zenodo.25032203) study the decay rate of
an averaged one-particle correlator. A lower bound for that average alone
can come from exponentially small matrix elements. Here a specified local
event forces an order-one error for all diagonalizers and label assignments,
with a strong-disorder probability base proportional to $\log(W)/W$ when
$K$ is chosen as large as allowed. The result concerns increasing finite
open chains in a common infinite disorder sample. It does not assert absence
of infinite-volume localization with probabilistic locality estimates.
