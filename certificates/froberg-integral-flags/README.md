# Integer matrices for the Fröberg flags

These files discharge the `BlockTests` premises of
[the three Lean theorems](../../TruthMines/Results/FrobergIntegralFlags/Solution.lean) (claims in [Statement.lean](../../TruthMines/Results/FrobergIntegralFlags/Statement.lean)).
The [result and proof outline](../../TruthMines/Results/FrobergIntegralFlags/README.md)
explain how this yields the Hilbert function in every degree over every
field. The integer tests are independent of any choice of prime.

From the repository root, with the [pinned verifier packages](../../tools/verifier-requirements.txt)
installed, run

```sh
lake build TruthMines.Results.FrobergIntegralFlags.Solution
python3 -E -B -O tools/verify_certificates.py certificates/froberg-integral-flags --tier standard
```

The [manifest](manifest.toml) pins the input files. There are 35 pure-power
tests, 7 square tests, and 50 rectangular tests. Negative checks introduce
a factor of 3 in each last basis vector and try a rectangular selection
whose replacement minors fail the determinant bound.

## Decoding a flag

All indices into lists are zero-based. Let $A_j$ be the lexicographically
increasing list of $n$-tuples of nonnegative exponents summing to $j$,
each exponent strictly below $d$. The first coordinate is compared first.

* Start with $x_1^d,\ldots,x_n^d$. An entry of `forms` is a sparse list of
  pairs `[i,c]` giving coefficient $c$ at the monomial $A_d[i]$, with all
  unlisted coefficients zero. Append these forms in order and then zeros.
  This defines the integer coefficient function `w` of the Lean theorem.
* Each record in `tests` begins with `[r,j,bound]` in the order of
  [Statement.lean](../../TruthMines/Results/FrobergIntegralFlags/Statement.lean).
  The checker regenerates this entire list using the binomial formula for
  the coefficients and the first truncation in each degree. Lean checks
  the coverage of the tabulated list separately.
* In the reduced matrix the rows are $A_j$. The columns are pairs of an
  extra form among the first $r-n$ and a multiplier in $A_{j-d}$, ordered
  first by form and then by multiplier. Each column gives the coefficients
  of their product on $A_j$. The required minor size is
  $m=|A_j|-\mathrm{bound}$.

For every degree-$j$ monomial outside $A_j$ choose its first exponent
at least $d$ and remove $d$ from it. Multiplying the resulting monomial
by the corresponding pure power gives a unit column. The verifier
enumerates these pivots, checks disjointness and counts all rows. With
these columns first, every selected $m$-minor lifts to a block upper
triangular minor with an identity block of size $\binom{n+j-1}{j}-|A_j|$.
The total size is exactly `size n t` in [Statement.lean](../../TruthMines/Results/FrobergIntegralFlags/Statement.lean).
This is the factorization in `Compressed`. When $r=n$ the reduced minor
is empty.

## Certifying primitivity

For a square block the verifier obtains an inverse from FLINT and checks
that it is integral and its product with the block is the identity.

A rectangular record has three more lists, giving omitted row indices,
omitted column indices and extra vector indices. Keep the remaining
rows and columns in increasing order. When there are omitted rows,
transpose the selection and use the indicated extra rows as columns.
Otherwise use the indicated extra columns. Call the resulting square
matrix $B$ and the sum of the extra columns $b$. All entries of these
rectangular input matrices are zero or one.

The verifier establishes the following facts.

1. Bitwise elimination modulo two proves $\det B\ne 0$.
2. FLINT proposes a rational solution. Python integer arithmetic checks
   $Bx=Db$ with $D>0$ and $\gcd(D,x_1,\ldots,x_m)=1$.
3. An integer upper triangular matrix $T$ with diagonal $L=2^{22}$
   satisfies
   $$\prod_i \sum_j (BT)_{ji}^2 < (2D L^m)^2.$$
   A floating-point QR factorization only proposes $T$ by rounding
   $L R^{-1}\operatorname{diag}(R)$. The verifier checks triangularity,
   every diagonal entry and the inequality exactly. It bounds all
   intermediate signed 64-bit sums before performing them. The final
   product and comparison use unbounded integers.

[Determinant.lean](../../TruthMines/Results/FrobergIntegralFlags/Determinant.lean)
deduces $|\det B|<2D$ by Hadamard's inequality.
[Blocks.lean](../../TruthMines/Results/FrobergIntegralFlags/Blocks.lean)
uses Cramer's rule. If $y_i$ denotes the determinant after replacing
column $i$ by $b$, then $D y_i=\det(B)x_i$. A Bézout combination of
$D,x_1,\ldots,x_m$ giving 1 yields the same combination of $\det B,y_1,\ldots,y_m$
giving $\det(B)/D$. This nonzero integer has absolute value below two.
Linearity in the replaced column puts every $y_i$ in the ideal of the
selected-size minors. Thus the ideal contains 1. This also explains why
checking an odd determinant alone would miss possible exceptional primes.

## How the integer examples were found

The search first chose sparse binary forms and tested endpoint ranks
over $\mathbb F_2$. For the later square blocks this does not suffice.
The entire square determinant has to be a unit. The following construction
allows one last form to enforce that condition.

Take the product rows of all but the last form in the block. Find a
primitive integral basis $Y$ for the right kernel, using Hermite normal
form and lattice reduction. If the last form contributes $t$ rows $W$,
impose unit lower triangular shape on $WY$. These are $t(t+1)/2$ linear
integer equations in the coefficients of one form. Lattice reduction
finds small solutions. The five-variable sextic degree-eight block has
420 rows and requires 120 such equations for its last form. After the
degree-$d+1$ block, complete the degree-$d$ coefficient matrix to an
integer basis. The stored coefficients and selections suffice to replay
the proof without the search, random seeds or any lattice software.
