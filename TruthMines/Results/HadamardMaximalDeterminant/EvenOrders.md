# Large determinants at eight even orders

Let $D(n)$ be the largest absolute determinant of a sign matrix of order
$n=4t+2$. Write $E(n)=(2n-2)(n-2)^{n/2-1}$ for the Ehlich–Wojtas bound.
The following bounds are on the determinant ratio itself, before taking
any $n$th root.

| Order $n$ | $t$ | Strict lower bound on $D(n)/E(n)$ | Lean namespace |
| ---: | ---: | ---: | --- |
| 134 | 33 | 0.916371 | `Order134` |
| 142 | 35 | 0.895922 | `Order142` |
| 190 | 47 | 0.924561 | `Order190` |
| 218 | 54 | 0.880923 | `Order218` |
| 238 | 59 | 0.885796 | `Order238` |
| 254 | 63 | 0.906023 | `Order254` |
| 310 | 77 | 0.900919 | `Order310` |
| 414 | 103 | 0.943808 | `Order414` |

For example, the order 414 matrix attains
$2^{551} 13^{46} 37^{46} 53^{46} 107^{22} 421 \cdot 541^{46}$.
[Statement.lean](Statement.lean) gives each exact
integer as `Order<n>.determinant` and declares all claims (`Claim.*`), proved in [Solution.lean](Solution.lean) via [ExceptionalEvenOrders.lean](ExceptionalEvenOrders.lean). In each namespace, `exact_determinant` evaluates
the witness, `lower_bound` proves the corresponding
`HadamardMaxDetLowerBound`, and `ratio` proves the displayed strict
inequality after multiplication by a million.

## Why these orders

All eight orders fail two arithmetic tests. Each `obstructions` theorem
checks the failure of the first test and rules out even a partial rational
Gram representation for the second.

* Attaining $E(n)$ requires $2n-2$ to be a sum of two squares by the
  [classical equality condition](https://arxiv.org/abs/2104.06756).
* A Type I design in the sense of
  [Lin and Phoa, equation (3.2) and p. 418](https://www3.stat.sinica.edu.tw/statistica/oldpdf/A26n117.pdf#page=6)
  would have determinant magnitude $2(n-2)^{n/2}$ by their Lemma 2.
  The Gram obstruction below requires $t$ to be a sum of two squares.

Each `comparisons` theorem proves that the witness exceeds both
$2(n+2)^{n/2-1}$ and **twice** the following order-specific estimate
from [Brent, Osborn and Smith, Theorem 3.6](https://maths-people.anu.edu.au/~brent/pd/rpb262.pdf)
with $d=2$ and $h=n-2$.

$$
h^{h/2}\left[\left(1+\frac{h\binom{h}{h/2}}{2^h}\right)^2-1\right]
$$

The estimate assumes a Hadamard matrix of order $h$. The first benchmark
is the magnitude of a nonzero order-$n$ minor of a Hadamard matrix of order
$n+2$ by the complementary minor identity. It is also the guarantee in
[Momihara, Suda and Xiang, Proposition 2.1](https://doi.org/10.1016/j.laa.2022.08.028)
for near-Hadamard matrices. Our witnesses and the integer comparisons
are unconditional. The prime-power constructions in classes (4)–(6) of
their Theorem 1.6 require $n-1$ to be a prime power, which fails here.
The [maximal determinant catalog](https://doi.org/10.5281/zenodo.24651232)
ends at order 120. We found no matching or larger published witness at
these eight orders. The comparisons establish improvements over the
specified benchmarks and leave global optimality open.

## A rational criterion for Type I

For $t>0$, `TypeI.rationalGram_iff` proves that the full Type I row Gram
matrix factors as $XX^T$ over the rationals in dimension $4t+2$ exactly
when $t=a^2+b^2$ for natural numbers $a,b$. Necessity already holds after
one border row is deleted, with the original number of columns.
In particular, `typeI_exclusions` rules out the Type I pattern at orders
58, 78 and 94, where Lin and Phoa reported no Type I design.
The criterion leaves Type II untouched. Sufficiency constructs rational
rows and leaves the sign constraint open.

To match equation (3.2), group the positions of each large block by
parity and normalize the two border signs by row negations. Each large
block is $4tI+2qq^T$ for the alternating vector $q$ of length $2t$.
The two blocks are mutually orthogonal. The first border has constant
inner product 2 with the first block and 0 with the second, and the other
border interchanges the blocks. These are precisely the inner products
in `TypeI.HasGram`.

[TypeIObstruction.lean](TypeIObstruction.lean) mixes the two alternating
directions by a rational matrix with orthogonal rows of squared length
$1/2$. This removes their factor of two in the Gram eigenvalues.
Projecting one border off the core and halving all the resulting vectors
gives $4t+1$ orthogonal rational vectors of squared length $t$.
[RationalFrame.lean](RationalFrame.lean) uses rational reflections to
match the first $4t$ with $t$ copies of a four-square matrix. The last
vector has only two coordinates left. Conversely,
[TypeIRationalGram.lean](TypeIRationalGram.lean) gives explicit core and
border formulas from $a,b$.

[Li, Momihara and Xiang, Section 2](https://doi.org/10.1016/j.laa.2026.08.013)
give a necessary two-square condition on $2t$ under a commutativity
assumption. The conditions on $2t$ and $t$ are equivalent by taking sums
and differences, halving in the reverse direction. Here the proof needs
only inner products, even for the partial pattern. There is also a
classical quadratic-form explanation for the full pattern. Grouping each
border with its block gives two identical blocks, to which the
repeated-block Hasse invariant calculation in
[Sanchez, Section 3](https://doi.org/10.5281/zenodo.24660471) applies.
The proof here gives a direct rational construction and cancellation
without invoking a local-to-global theorem.

## Recovering and checking the matrices

For $m=n/2$, read `firstMask` and `secondMask` from bit 0 through bit
$m-1$, using $-1$ for a set bit and $+1$ otherwise. Call the resulting
vectors $a,b$ and form circulants $A_{ij}=a_{j-i}$ and $B_{ij}=b_{j-i}$
with indices modulo $m$. The witness and the smaller determinant are

$$
X=\begin{pmatrix}A&B\\ B^T&-A^T\end{pmatrix},
\qquad |\det X|=|\det(A^TA+B^TB)|.
$$

The search used unions of orbits of subgroups of the units modulo $m$.
It paired vectors by looking up complementary lists of periodic
autocorrelations, targeting a sum of 2 at most nonzero shifts.
The certificates need only the two masks, the proposed determinant and
modular arithmetic parameters.

[ModularBicirculant.lean](ModularBicirculant.lean) proves the determinant
identity and diagonalizes the smaller matrix modulo $p$.
[BicirculantCertificate.lean](BicirculantCertificate.lean) checks a root
$w$, character orthogonality and coprimality of $m,p$ by reduction.
This works for composite moduli as well. If the proposed determinant is
$D$, the verifier checks the residue $D$ and $p>D+n!$. The Leibniz
bound $|\det X|\le n!$ then makes the lift unique. Lean checks the
entire argument independently of the search.

Build all six modules with
`lake build TruthMines.Results.HadamardMaximalDeterminant.Solution`.
