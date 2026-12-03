# A lower bound for the critical infection rate of the square-lattice contact process

The contact process on the infinite square lattice is a continuous-time Markov process with nearest-neighbor infections. Each occupied site recovers at rate one. Each ordered edge independently transmits at rate $\lambda$ when its source is occupied and its target is vacant. Write $\lambda_c$ for the infimum of the rates at which the process started at one site survives forever with positive probability.

**Theorem.** The per-neighbor critical rate satisfies $\lambda_c>48625017/125000000=0.389000136$. In the convention in which a site attempts infection at total rate $\beta$ and chooses one of four neighbors uniformly, $\beta_c=4\lambda_c>1.556000544$.

## Stationary cylinder inequalities

Suppose a translation-invariant stationary law $\nu$ gives positive probability to a nonempty configuration. Countability and translation invariance give $\rho=\nu(\eta(0)=1)>0$. Averaging over the eight symmetries of the square preserves stationarity and $\rho$. Use this averaged law and put

$$
H(A)=\rho^{-1}\nu(\eta\cap A\ne\varnothing)
$$

for finite sets of sites $A$. Then $H(\varnothing)=0$, and $1\le H(A)\le |A|$ for nonempty $A$, by inclusion and the union bound. Translations, quarter turns and reflections preserve $H$.

Write $h_A(\eta)=\mathbf1_{\eta\cap A\ne\varnothing}$. The generator applied to this local function has stationary expectation zero. Specifically,

$$
0=G_\lambda H(A)=\sum_{x\in A}[H(A\setminus\{x\})-H(A)]
 +\lambda\sum_{x\in A}\sum_{y\sim x,\ y\notin A}[H(A\cup\{y\})-H(A)].
$$

A death changes $h_A$ exactly when its site is the only occupied site in $A$. A birth changes it exactly when every site in $A$ is vacant and an occupied neighbor $y$ transmits into $x\in A$. Two edges from the same $y$ into $A$ contribute twice. This argument uses only an infinitesimal expectation of a bounded cylinder function.

For finite disjoint $I,Z$ with $I\ne\varnothing$, the normalized probability that all sites of $I$ are occupied and all sites of $Z$ are vacant is

$$
C(I,Z)=-\sum_{U\subseteq I}(-1)^{|U|} H(Z\cup U)\ge0.
$$

Indeed, expand the occupation indicators on $I$ as one minus the vacancy indicators. The constant terms cancel because $I$ is nonempty. All events are evaluated under the same law, so their dependence can be arbitrary.

## Integer certificate and strict criticality

The certificate lists integer weights $w_A$ of either sign and nonnegative integer weights $v_{I,Z}$. Any law as above would satisfy

$$
F_\lambda(H)=\sum_A w_A G_\lambda H(A)-\sum_{I,Z}v_{I,Z}C(I,Z)\le0.
$$

Group the coefficient of each nonempty $A$ by its translation and dihedral equivalence class, obtaining $c_A(\lambda)$. Each is affine in $\lambda$. The box bounds for $H$ give

$$
F_\lambda(H)\ \ge\ m(\lambda)
=\sum_A\min\{c_A(\lambda),\ |A|c_A(\lambda)\}.
$$

At $\lambda=N/D$ the verifier expands the entire expression $D F_{N/D}$, including the cylinder terms, using integers. At $389/1000$ its 1,243 generator entries and 9,433 cylinder entries give $D m(N/D)=6{,}375{,}885{,}668{,}000>0$. Hence every translation-invariant stationary law there is concentrated on the empty configuration.

For the strict inequality, retain all weights in the *unscaled* expression $F_\lambda$. The finite sum $m(\lambda)$ is continuous, so the same contradiction holds on an open interval about $389/1000$. To relate it to survival, start the process from the fully occupied configuration. Place independent Poisson recovery marks and directed infection arrows on the whole time axis. In this common construction start from all sites occupied at times $-t$. The event that a site has an ancestor at time $-t$ decreases as $t$ grows. On each finite time interval the ancestor set of a finite set stays finite almost surely, by domination by a pure birth process with per-particle rate $4\lambda$. Thus the limits at each site evolve under the graphical construction and define a stationary, translation-invariant law, the upper invariant law. By reversing time and arrows in the Poisson graphical construction, the probability that the origin is occupied at time $t$ equals the probability of being nonempty at time $t$ when started from the origin. Taking the limit identifies the density of the upper invariant law with the survival probability. Extinction therefore holds at some rate strictly above $389/1000$. Thinning the Poisson arrows gives extinction at every smaller rate. The definition of $\lambda_c$ proves the claim. As an explicit check, the same weights give a positive margin at $\lambda=48625017/125000000$, strictly above the rate stored in the certificate. Continuity there gives $\lambda_c>48625017/125000000=0.3890001360$, or $\beta_c>1.556000544$ in total-rate units. At the next grid point, $\lambda=3890001361/10000000000$, this certificate has a negative margin.

## Certificate discovery and replay

The search began with subsets of a $3\times3$ square, a $4\times2$ rectangle, and the center site with its four neighbors, and the eight sites left by removing the corners of a $4\times3$ rectangle. Two rows of four sites offset by one lattice spacing supplied a further eight-site patch. It also imposed generator identities for sets reaching one lattice step outside these patches. For a birth that requires $H(T)$ beyond the tracked sets, any represented $B\subseteq T$ gives the lower estimate $H(B)\le H(T)$. For two represented sets with $B\cup C=T$, an upper estimate is

$$
H(T)\le H(B)+H(C)-H(B\cap C).
$$

The difference between the right and left sides is the normalized probability that the configuration misses $B\cap C$ and hits each of $B\setminus C$ and $C\setminus B$. Fix an order on each difference and partition this event by the first occupied site in each. This writes the entire difference as a sum of nonnegative cylinders. Likewise $H(T)-H(B)$ splits by the first occupied site of $T\setminus B$ when $B$ is empty of occupied sites. A linear program selected generator rows and cylinder inequalities. After rounding the multipliers to integers, the verification uses only stationarity, positivity and the box bounds above.

Run both full replays and the small controls from this directory with Python 3.11 or later.

```sh
python3 -B verify.py certificate.json
python3 -B independent/verify.py certificate.json
python3 -B verify.py certificate.json --rate 48625017/125000000
python3 -B independent/verify.py certificate.json --rate 48625017/125000000
(cd independent && python3 -B -m unittest -v test_verify)
```

Each set is a list of integer coordinate pairs. A generator entry is a set and a signed weight. A cylinder entry consists of its occupied set, its vacant set, and its weight. The file also gives the numerator and denominator of the per-neighbor rate. The verifier accepts a positive rational override using `--rate`. Exit status zero means that the supplied weights give a strictly positive margin.

The second verifier was written independently from the mathematical specification. Its controls include the singleton threshold $1/4$, repeated incoming edges, inclusion–exclusion on a full $3\times3$ patch, exact minimization over small boxes, and a cylinder for which omitting the denominator would reverse the verdict.

## Literature comparison

Our comparison is with Cho's 2025 stationary-measure lower bound. For earlier work we checked Konno’s account of the Katori–Konno estimate and Grimmett’s treatment of the critical value in Section 6.4. The strongest square-lattice lower bound we found in those two sources is $1/3$ per neighbor. [Grimmett, *Probability on Graphs*, Section 6.4](https://www.statslab.cam.ac.uk/~grg1000/books/USpgs-rev2.pdf).

The classical bound $\lambda_c(\mathbb Z^d)\ge1/(2d-1)$ gives $1/3$ per neighbor on the square lattice. Konno gives the survival bound in Theorem 4.1.1 and the critical-rate comparison in the following remark. The stronger numerical bounds in Chapter 1 of the same notes concern one spatial dimension. [Konno, *Lecture Notes on Interacting Particle Systems*, Chapters 1 and 4](https://da.lib.kobe-u.ac.jp/da/kernel/81001053/81001053.pdf).

Minjae Cho reported $\lambda_{c,2}\ge0.362$ per neighbor ($1.448$ in total-rate units), from a finite linear program for stationary moments and positivity. Section 2.4 gives the two-dimensional calculation. Equation (1.25) reports the bound alongside the simulation estimate $0.41220(3)$. The present certificate extends this stationary-measure approach. [Cho, SciPost Physics 19, 124 (2025)](https://doi.org/10.21468/SciPostPhys.19.5.124) · [Author's full text](https://arxiv.org/html/2505.13609v3).

On 2026-12-03 the arXiv and journal DOIs resolved to the same OpenAlex work. We examined all six indexed citing works. Cho, Nancarrow, Tadić and Xin study a one-dimensional quantum contact process with Lindblad dynamics in Section 1.2. Cho, Önder, Khalaf and Scheer study a one-dimensional disordered contact process. Among the indexed citations and the searches documented here, we found no 2025–2026 follow-up raising Cho's bound for the classical square-lattice process. [OpenAlex citing list](https://api.openalex.org/works?filter=cites:W4415018837) · [Cho et al., SciPost Physics 21, 067 (2026)](https://doi.org/10.21468/SciPostPhys.21.3.067) · [Cho et al., quenched disorder](https://arxiv.org/abs/2609.20927).

The eight-venue search output is preserved in `prior-work.md`. The GitHub directed-percolation hit concerns a discrete-time model in one space dimension. A separate Hexagon search for `contact process` returned zero works. The DataCite query `titles.title:"contact process" AND (titles.title:"critical" OR titles.title:"bound") AND publicationYear:[2025 TO 2026]` returned three records. Two are the concept and version records for work on dynamical long-range percolation, and the third treats modified boundary rates. [Directed-percolation project](https://github.com/bitflora/directed-percolation) · [Hexagon query](https://hexagonmath.org/api/v1/works?q=contact%20process) · [Dynamical long-range percolation](https://doi.org/10.5281/zenodo.24793574) · [Modified boundary contact process](https://arxiv.org/abs/2503.09732).
