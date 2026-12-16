Status: open

# Mixed Tate for K3 surfaces over finite fields

Goal: prove Tate surjectivity for mixed products. [Draft PR 569](https://github.com/tomato414941/truth-mines/pull/569) gives minimum-dimension and projection-degree results.

## Latest checkpoint

The degree-two restriction on the eleven-dimensional Picard-two height-ten model was strengthened in two directions.

First, a joint image divisor in X times X that is ample with only isolated ordinary double points cannot support a numerically nonzero degree-two cycle (in characteristic other than two). Affine-complement Lefschetz gives H^2 of the singular divisor from the ambient product. A resolution by blowing up the nodes adds only Tate possibilities in H^2, since the exceptional quadrics have no H^1 and Tate H^2. Thus the dual H^4 has no non-opposite two-axis eigenvalue. Those mixed products vanish on the resolution, forcing all elliptic lines of the trace to coincide, contrary to the division-algebra argument.

Second, one can choose the Picard-two example so that every irreducible joint image divisor dominating both factors is ample. The initial rank-twenty trace form in the height-ten construction is nine hyperbolic planes plus the binary form (2,-2D), where D is the norm of d. The norm adjustment preserves those finite local forms. Multiplying by a positive rational prime a inert in the real quadratic field Q(sqrt(D)) gives a rational Neron-Severi complement (-2a,2aD), anisotropic and unable to represent -2. A dominating divisor gives an external product of two nonzero movable line bundles; they are nef and have positive square, and absence of -2 classes excludes a perpendicular curve. Hence both are ample. A degree-two joint image for this example must be ample and have singularities more complicated than ordinary double points. No candidate cycle has been constructed. Draft PR 569 was updated and the static gate passed.
