# Sub-Weyl estimates with arbitrary periodic coefficients

The public theorem `TruthMines.Results.SubWeyl.raySubWeyl` in
[Solution](Solution.lean) proves the [statement](Statement.lean).
The [paper](../../../papers/ray-moments/main.tex) gives a direct proof.
The [independent specialization](../../../papers/ray-moments/Witness.lean)
uses only the public result and Mathlib.

## Result

In $\mathcal O=\mathbb Z[\sqrt2]$ write $z'$ for the conjugate of $z$,
$u=1+\sqrt2$ and $\lambda=\pi/\log u$. The character
$\psi((z))=\exp(i\lambda\log|z/z'|)$ has infinite order modulo norm
twists. Two ideals of norm seven distinguish every positive power.

For **any** nonzero integral ideal $\mathfrak q$ of norm $Q$, let $a$ be
a complex function on $\mathcal O/\mathfrak q$ invariant under all
global units. Put

$$
 \|a\|^2=\frac1Q\sum_{r\bmod\mathfrak q}|a(r)|^2,\qquad
 L_{a,j}(s)=\sum_{\mathfrak a=(z)\ne0}
 a(z)\psi(\mathfrak a)^j (N\mathfrak a)^{-s}.
$$

Each integral ideal occurs once. For $j\in\mathbb Z\setminus\{0\}$
this series converges absolutely on $\Re s>1$ and continues to an
entire function. At any real $t$ let
$C=Q(2+|\lambda j-t|)(2+|-\lambda j-t|)$. With $\theta=(k+l)/2-1/4$
for any fixed word in the classical $A,B$ processes on $(0,1)$,

$$
 |L_{a,j}(1/2+it)|\ll \|a\|(\sqrt Q+C^\theta)C^\varepsilon .
$$

The **same bound with unit norm** holds for the Euclidean norm over
any finite orthogonal list of such coefficients of norm at most one,
including all ordinary ray characters extended by zero on nonunits.
The constants depend only on the word and $\varepsilon>0$.
No set of moduli, powers or heights is excluded. This includes
$t=\pm\lambda j$ where one parameter vanishes.

The Phillips word gives $\theta=229/1392=1/6-1/464$. A longer word gives
$\theta=335509/2039436<229/1392$. For any fixed $\alpha<1/3$, this
saves a fixed power over $C^{1/6}$ even for the Euclidean norm when
$Q\le C^\alpha$. Taking $Q=1$ recovers the ordinary unramified series.
For $Q\ge C^{335509/1019718}$ the sum of squares is
$O_\varepsilon(QC^\varepsilon)$. Here $Q$ measures the prescribed
modulus even when a twist is induced from a smaller conductor.

## External comparison

The object of comparison at trivial modulus is the individual hybrid
bound of [Söhne, p. 227](https://doi.org/10.1006/jnth.1997.2167) in the
formulation of [Wu, p. 3](https://arxiv.org/abs/1604.08551v6).
See [Balkanova, Frolenkov and Wu, Theorem 1.1](https://arxiv.org/abs/2108.12283v5)
for the Weyl bound at cube-free level over totally real fields.
Both give exponent $1/6$ here. We work in a fixed real quadratic
field, with both infinite parameters variable. The numerical exponent
pairs are classical. [Milićević, Theorems 1–2 and §6](https://arxiv.org/abs/1407.4100v1)
applies such pairs to Dirichlet characters at prime-power levels.

[Feng, Theorem 1.1](https://hexagonmath.org/pdf/2612.07637v1) treats
a real quadratic hybrid large sieve for divisor-bounded coefficients
with discriminant uniformity. At length $C^{1/2}$ the normalized
length term there is $C^{1/2}$. Here the structured weights allow a
$C^{335509/1019718}$ term. This is a subconvexity and mean-value
result. No conclusion about the location of zeros is asserted.

## Formalization

* [Integers](Statement/Integers.lean) defines the quadratic algebra
  with basis $1,X$ and $X^2=2$. The index is Mathlib's
  `Submodule.cardQuot`. The theorem proves positivity for every nonzero
  ideal and the norm formula for principal ideals. The elementary
  identification with the full ring of integers is recalled in §2.
* [Exponents](Statement/Exponents.lean) defines the numerical
  operations and their words. The character, generator map and
  analytic continuations in the claim are chosen before the word.
  `HasSum` over all nonzero integral ideals in $\mathbb C$ gives
  unordered, hence absolute, convergence.
* `Box`, `Supply`, `Shift`, `Difference`, `Poisson`, `Dual` and
  `Program` prove the two processes on an unweighted lattice.
  `Family` through `Mix` supply the local analysis, including
  stationary phase and the inactive regime.
* `Ray/Residues` through `Ray/Poisson` prove the perfect pairing,
  isometry of the finite transform and reflected formula with
  the mean removed. `Ray/Energy` through `Ray/Outer` keep the complete
  residue norm in the first difference. The shift belongs to the
  period lattice, so its absolute norm is at least $Q$. This gives
  the lower bound on the remaining joint frequency. `Ray/Dual`
  through `Ray/Uniform` give the centered bound including the
  summable gain at large volumes.
* `Radical` through `IdealCharacter` and `Seven` handle the arithmetic.
  `Shape` through `Correction` remove apparent poles by subtracting two
  Mellin identities. `Normal`, `Critical`, `Absolute`, `Restore`,
  `Action`, `Identify` and `Ideals` give the entire function, its
  estimate and the equality with the ideal series. `Ray/Normalize`
  and `Ray/Rows` give the full norm and the orthogonal family.
