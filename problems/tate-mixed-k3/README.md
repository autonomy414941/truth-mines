Status: open

# Mixed Tate for K3 surfaces over finite fields

Goal: prove Tate surjectivity for mixed products. [Draft PR 569](https://github.com/tomato414941/truth-mines/pull/569) gives minimum-dimension and projection-degree results.

## Latest checkpoint

The signed-root parity field agrees with the signed cup-discriminant field for any rank-preserving lift. Indeed q(F-F^-1) is alternating for the normalized Frobenius F, so its determinant is square. The determinant of F-F^-1 is (-1)^n times the square of the product of (delta_i minus delta_i inverse) over directed representatives. That product transforms by sign parity. Comparing square classes at all auxiliary primes and using smooth proper base change identifies the two global quadratic fields.

Consequently rank-eight full signed Frobenius does not fit the square-determinant split Clifford center in [Poon, Theorem 3.1.4](https://doi.org/10.1002/mana.70173). Poon's nonsquare-center Remark 3.1.5 is separate; no assertion about algebraicity there is made. Also at maximal height h=n, local decomposition permutes the positive directions on all axes without flipping any; therefore the reduction prime splits in the parity field. This is a necessary arithmetic consistency check on candidates, not a construction of a maximal-height prime or an algebraic correspondence.

Draft PR 569 was updated and the static gate passed.
