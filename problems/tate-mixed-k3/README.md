Status: open

# Mixed Tate for K3 surfaces over finite fields

Goal: prove Tate surjectivity for mixed products. [PR 542](https://github.com/tomato414941/truth-mines/pull/542) and [PR 537](https://github.com/tomato414941/truth-mines/pull/537) give partial results. Earlier revisions describe the signed-cube CM fourfold A and the degree-two correspondence criterion.

## Latest checkpoint

A dominant rational map A to X^[2] for the signed-cube complex CM fourfold and primitive-sextic CM K3 can exist only if the cup form q_T of X becomes hyperbolic over the imaginary quadratic parity subfield K of the degree-eight cube CM field. This condition fails for the Witt-index-one determinant-3793 example. Thus the degree-two cycle route is ruled out for that example regardless of singularities of the double cover.

To see this, resolve the rational map as g:Y to X^[2] with a sequence of blowups Y to A. On the natural transcendental H^2 summand T of X^[2], g^* factors through H^2(A): the additional H^2 summands of the blowups are algebraic, and T has no such Hodge quotient. Write j:T to H^2(A) for the resulting map. By the degree formula and the Beauville–Fujiki identity (alternatively pull back to the degree-two blowup cover of X times X and expand), the integral of j(x)^4 on A equals 3 deg(g) q_T(x)^2.

Over K the parity splitting of H^1(A) is U plus V, with both dimensions four. The signed-axis part of H^2(A) is exactly wedge^2 U plus wedge^2 V: equal-parity distinct vertices differ in exactly two coordinates. Thus j over K has two components j_U,j_V and the quartic is a nonzero constant times Q_U(j_U(x)) Q_V(j_V(x)), where Q_U and Q_V are wedge-square pairings valued in their respective top exterior lines. Since the nondegenerate rank-six quadratic q_T is irreducible even over an algebraic closure, unique factorization forces both factors to be nonzero scalar multiples of q_T over K. Each projection is then an isomorphism, and the wedge pairing of a four-space is hyperbolic of rank six, proving the necessary condition.

For the explicit primitive CM field given by theta satisfying t^3-t^2-3t+1 and adjoining the square root of -(16-theta), the parity field is K=Q(sqrt(-3793)). At 67 the three residues of -(16-theta) are 61,46,47, of which only 47 is a square; their product is a square, so K splits at 67. In the previously constructed Witt-index-one form the two unramified nonsplit norm planes have opposite valuation parity of their coefficients and form an anisotropic four-space over Q_67; the third plane is hyperbolic. Thus q_T is not hyperbolic at this split place. The degree-two criterion from prior revisions now excludes the corresponding trace correspondence as well. No exclusion of projection degree at least three or of characteristic-positive-only correspondences is claimed. No PR changed pending independent check and novelty comparison.
