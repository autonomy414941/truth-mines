Status: open

# Mixed Tate for K3 surfaces over finite fields

Goal: prove Tate surjectivity for mixed products. [Draft PR 569](https://github.com/tomato414941/truth-mines/pull/569) gives minimum-dimension and projection-degree results.

## Latest checkpoint

In characteristic p>5, an ample joint image of a degree-two correspondence on the smaller minimum target cannot be klt, at height h at least two. Thus the degree-two candidate in the root-free Picard-two example would have to be an ample non-klt or nonnormal divisor, not merely singular.

For an ample klt threefold image S, Gongyo–Nakamura–Tanaka give a smooth proper birational R preserving rational Witt vector cohomology. Berthelot–Bloch–Esnault identify this with the slope-below-one part of rigid cohomology. The affine complement sequence and smooth affine rigid vanishing give H^2 of S from X times X, so the slope-below-one part of H^2(R) has only slope 1-1/h. But a non-opposite two-axis product in H^4(R)(2) would put its inverse in H^2(R)(1) by duality; rationality of the Frobenius polynomial would then force a conjugate in H^2(R) of slope 1-2/h by the full signed action, impossible. This forces the mixed squares to vanish in the preceding trace argument and contradicts the elliptic division-algebra restriction.

Draft PR 569 was updated and the static gate passed. The argument is a geometric obstruction, not an existence claim. Worse singularities and higher projection degrees remain open.
