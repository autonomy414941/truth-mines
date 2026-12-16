Status: open

# Mixed Tate for K3 surfaces over finite fields

Goal: prove Tate surjectivity for mixed products. The rank-16 primitive-sextic repeated-spectrum case still needs a first algebraic correspondence outside known multiplier classes.

[PR 542](https://github.com/tomato414941/truth-mines/pull/542) proves several high-Picard cases; [PR 537](https://github.com/tomato414941/truth-mines/pull/537) separates polarized from unpolarized correspondences. The previous checkpoint excluded the three wild order-five quotient types in characteristic five (see card history).

## Latest checkpoint

A characteristic-zero degree-five elliptic bridge must not be mistaken for a global order-five automorphism quotient. The published paper [On families of K3 surfaces with real multiplication](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/on-families-of-k3-surfaces-with-real-multiplication/26D90B781A518CB95969B4473C8852C8), Proposition 7.7, gives a rank-18 example via a rational subgroup and an explicit non-isotrivial elliptic fibration.

There is a partial obstruction for a rank-16 complex K3 with a Jacobian elliptic fibration and a fiberwise cyclic five-isogeny. Write n for the degree of its nonconstant map to the coarse modular curve X_0(5). The cusps have widths 1 and 5, so their preimages contribute at least 6n to the Euler number 24 and at least 4n to the fiber root rank. In characteristic zero each odd local degree over either elliptic point of order 2 forces a fiber of type III or III*. Hence n=4 is ruled out by the Picard rank. For n=3, equality in the Euler budget forces the cusp fibers to be multiplicative and exactly one odd local degree over each elliptic point; equality in the Picard rank then forces all cusps to be unramified. The fiber root lattice has three A4 and two A1 factors, and its determinant square class, hence the transcendental determinant square class, is 5. For n=1 the minimum fibers are I5, I1, III and III. Two local quadratic twists are needed to reach Euler number 24: a twist at a smooth, multiplicative or type-III fiber adds respectively 4, 5 or 6 to the root rank. Thus both twists must occur at smooth fibers to keep rank 16, again giving determinant square class 5.

In particular a primitive sextic target with determinant square class 3793 could only come from n=2 by this non-isotrivial route. Degree two and geometric lifting of the required correspondence are not settled. This is a route obstruction, not a Tate result, and does not exclude non-fiberwise degree-five rational maps. No PR changed.
