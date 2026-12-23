# Paterson–Stockmeyer matrix-polynomial evaluation

Foundation track: `circuit-and-proof-complexity`. This is forward arithmetic on
supplied real data, not a claimed new external result.

[Paterson and Stockmeyer, SIAM J. Comput. 2 (1973), §3.2, Algorithm B](https://doi.org/10.1137/0202007)
use an outer Horner evaluation after gathering consecutive coefficient blocks.
[Hoffman, Schwartz, and Toledo, §2, equation (1) and the ensuing paragraph](https://www.tau.ac.il/~stoledo/Bib/Pubs/PolyEvalPPAM2017.pdf#page=3)
give its matrix interpretation and count `(p−1)+(s−1)` matrix products for
block width `p` and `s` blocks. Here `p=k` and `s=floor(d/k)+1`. A final
short block is padded with explicit zero literals. The implementation charges
all its actual additions and scalar multiplications separately from the
matrix-product count. Result statements cover Algorithm B only.

## Statement

[Theorem.lean](Theorem.lean) proves `supplied`: for every degree bound
`d ≥ 0` and every block width `k > 0`, one existing `ArithmeticCircuit`
evaluates the polynomial of the given ordinary real coefficients at the given
real square matrix of any finite dimension. The circuit depends only on
`d,k`, not on the coefficients, the matrix, or its dimension. It has at most

- `(k−1) + floor(d/k)` genuine matrix-matrix multiplication gates;
- `(k−1) + 2k(floor(d/k)+1) + 2 floor(d/k)` gates in total in this implementation.

The same circuit at `k = floor(sqrt(d)) + 1` has at most
`2 floor(sqrt(d))` matrix-matrix multiplication gates and
`2d + 5 floor(sqrt(d)) + 2` total gates. There is no assumption that any
coefficient, matrix, or matrix power is nonzero or invertible.

`evaluate_polynomial` applies the identical construction to the
coefficients of a native Mathlib `Polynomial ℝ` and returns its native
`Polynomial.aeval A` using the supplied `Matrix I I ℝ`. These are
exact arithmetic statements, not floating-point error or bit-complexity
estimates.

## From the shared DAG to the matrix value

* [Statement](Statement.lean): specializes the original
  multivariate-polynomial circuit in the scalar coefficients and then uses
  Mathlib's polynomial algebra homomorphism into matrices. Each binary gate
  is its native matrix operation. A product is not charged as a matrix
  product only if it takes a supplied coefficient or scalar literal as an
  input, in which case the gate is proved to be an actual matrix scale.
* [Powers](Powers.lean): one common chain supplies the actual wires for
  `I,A,…,A^k`. The identity and matrix input are leaves, not new gates.
* [Block](Block.lean): each degree block directly splices the existing
  `mulAddInputs` onto those shared wires. Its cost proof checks that a
  scalar input is still the same syntactic scalar wire after every extension;
  an equation between polynomials alone would not justify ignoring a product.
* [Horner](Horner.lean) and [Grouped](Grouped.lean): Horner steps read the same
  `A^k` wire, with no duplicated powers. The standard finite-product
  quotient/remainder equivalence checks the complete polynomial, including
  a short final block and degree zero.

The shared rectangular multiplication module computes a product of two
matrices. Brent's general formula theorem does not give this separate bound
on actual matrix products for the dense matrix-polynomial evaluator. Mathlib
already supplies matrices, their multiplication and polynomial evaluation;
no duplicate matrix, polynomial, or generic circuit type is introduced.
