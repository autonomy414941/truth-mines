# A binary Sidon upper bound via a positive distance certificate

For all sufficiently large $n$, if $C\subseteq\{0,1\}^n$ has distinct
unordered coordinatewise integer sums, then

$$ |C|\le 2^{0.5747235n}. $$

[Solution.lean](Solution.lean) proves `binary_sidon_bound` (specified in [Statement.lean](Statement.lean)). The definition
`IsSidon` in [Statement.lean](Statement.lean) includes pairs with
repetition. The theorem is uniform over all codes, with no restriction
on weight, linearity or minimum distance.

[Cohen, Litsyn and Zémor (2001)](https://cris.tau.ac.il/en/publications/binary-bsub2sub-sequences-a-new-upper-bound/)
give the upper exponent $0.5753$. [Della Fiore, Section VI.A](https://arxiv.org/pdf/2603.27639#page=9)
quotes $0.57525$ for that general bound and improves it for constant
weights up to $0.459n$. The result here improves the unrestricted bound.
The [binary Sidon question in Green's problem 31](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/31.lean)
about attaining exponent $0.51$ remains open.

## Counting differences against a matrix certificate

Write $M=|C|$. At each displacement $z\ne 0$ in the XOR group there
are at most $2^{|z|}$ ordered pairs of codewords with that displacement.
Indeed the first word on the support of $z$ specifies the signed
difference. Equality of two nonzero differences gives equality of the
two ordered pairs by the Sidon property.

Let $T$ multiply entry $(x,y)$ of a real matrix by $n-2d(x,y)$,
where $d$ is Hamming distance. [Witness.lean](Witness.lean) constructs
a positive semidefinite matrix $X$ of squared Frobenius norm one with

$$
T(X)\succeq \rho X,\qquad \rho\ge 0.70110606n,\qquad
\sum_x X_{xx}^2\le (n+1)^4\,2^{-0.42527654n}.
$$

Put $K(z)=\sum_x X_{x,x\oplus z}^2$. Then $\sum_z K(z)=1$.
Take $\tau=0.70110604n$. The Schur product
$(T(X)-\tau X)\circ X$ is positive semidefinite and its entries
sum to at least $\rho-\tau$. Sum its translates over all shifts
of the cube. This gives a positive semidefinite matrix with entries
$(n-2|z|-\tau)K(z)$ at displacement $z$. Test it against the centered
indicator of $C$. The constant row sum gives

$$
\frac{M^2}{2^n}(\rho-\tau)
\le \sum_{x,y\in C}(n-2|x\oplus y|-\tau)K(x\oplus y)
\le n\big(M K(0)+2^{0.14944698 n}\big).
$$

For the second inequality drop negative terms and apply the displacement
bound only where $|z|\le 0.14944698n$. This uses the distribution of
the positive part of the certificate. A bound on the size of codes
with a given minimum distance alone would leave this step open.
See [Average.lean](Average.lean), [LinearProgram.lean](LinearProgram.lean)
and [Packing.lean](Packing.lean). The two terms give exponents
$0.57472346$ and $0.57472349$ respectively, with room to absorb the
polynomial and constant factors.

## Constructing the witness

The construction draws on the moving-subspace method and
[Salmon, Section 2, especially Theorem 2.20](https://arxiv.org/pdf/2609.03736#page=13).
Here a direct argument using the algebra of permutation-invariant
real matrices on the cube suffices.

* Take $q=0.00944$, $s=0.1033138$, $g=q+s(1-2q)$ and
  $\eta=10^{-8}$. Let $B$ be the conjugate of
  $\operatorname{diag}(\sqrt{1-q},\sqrt q)$ by a rotation with
  sine $\sqrt{s}$ and positive cosine. Put $R=B^{\otimes n}$.
  Its squared eigenvalues and the diagonal of $R^2$ are the
  Bernoulli product laws with parameters $q$ and $g$ respectively.
  The Rayleigh quotient of $R$ is
  $n(1-4(\sqrt{1-q}-\sqrt q)^2 s(1-s))\ge 0.70110609n$.
  [Parameters.lean](Parameters.lean) certifies the numerical estimates.

* Write $H$ for binary entropy in nats. The spectral projection $D$
  onto the typical eigenvectors has rank at most
  $\exp(n(H(q)+\eta))$. Enlarge its range to the span of all images
  under matrices invariant under simultaneous coordinate permutations.
  This algebra has dimension at most $(n+1)^4$ by the four counts of
  bit pairs. It is transpose closed, so the resulting projection $P$
  commutes with the algebra. [Central.lean](Central.lean) constructs
  $P$ as the support of a sum of Gram matrices. In particular $P$ is
  itself invariant and its trace is at most $(n+1)^4\operatorname{rank}D$.

* The diagonal projection $Q$ keeps typical words under the $g$ law
  whose Hamming levels have size at least $r=\exp(n(H(g)-2\eta))$.
  Chebyshev's inequality for the log probability shows the cost of
  atypical words tends to zero under each law. At each small level
  the remaining probability is at most $\exp(-n\eta)$.
  Thus compressing $R$ by $W=PQ$ loses vanishing Frobenius mass.

* Maximize the Rayleigh quotient of $T$ on invariant positive
  semidefinite matrices supported on $W$. Compression of $R$ gives
  the lower bound on the maximum $\rho$. For a unit maximizer $X$,
  perturb toward $W T(X) W$, a feasible direction since $T$ is a sum
  of conjugations by diagonal sign matrices. The first variation gives
  $W T(X) W=\rho X$. Since $Q$ is diagonal, $T(X)$ is still supported
  on $Q$. Since $P$ commutes with $T(X)$, the complementary block
  is positive semidefinite and $T(X)\succeq\rho X$.
  See [Perron.lean](Perron.lean) and [Compression.lean](Compression.lean).

* The diagonal entries of $X$ are nonnegative and constant within
  levels. Each is at most $\operatorname{tr}(X)/r$. By Cauchy–Schwarz
  and $PX=X$, we have $\operatorname{tr}(X)^2\le\operatorname{tr}(P)$.
  Together these bounds give
  $K(0)\le (n+1)^4\exp(n(H(q)-H(g)+3\eta))$, as needed.
