Status: open

# Mixed Tate for K3 surfaces over finite fields

Goal: prove Tate surjectivity for mixed products. The rank-16 primitive-sextic repeated-spectrum case still needs a first algebraic correspondence outside known multiplier classes. [PR 542](https://github.com/tomato414941/truth-mines/pull/542) and [PR 537](https://github.com/tomato414941/truth-mines/pull/537) give partial results.

## Latest checkpoint

The characteristic-zero non-isotrivial Jacobian elliptic cyclic five-isogeny route cannot reach the rank-16 primitive sextic example of determinant square class 3793, including the previously untested degree-two modular map. The earlier degree-one, three and four cases remain as in card history. A degree-two map to coarse X_0(5) has b=0, 1 or 2 branch values at the two elliptic points of order two. The degree-one rational elliptic model has fibers I5, I1, III, III, as in the equation of [On families of K3 surfaces with real multiplication](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/on-families-of-k3-surfaces-with-real-multiplication/26D90B781A518CB95969B4473C8852C8), Proposition 7.7, before its displayed quadratic twist. Any elliptic curve with the same nonconstant j is its quadratic twist after base change. Locally minimize over twists: a ramified III becomes I0* on the raw pullback and can be twisted to good reduction. The sum of locally minimal Euler numbers is 24 minus 6b, so a K3 has exactly b fibers with the other local twist choice. Each raises the root rank by at least four, with equality for a smooth minimal fiber twisted to I0*.

* If b=2, cusps already give root rank at least eight; the two required twists raise it to at least sixteen, inconsistent with Picard rank sixteen.
* If b=1, the cusps and two remaining III fibers give root rank at least ten. Equality in Picard rank forces unramified cusps and one I0* from a smooth fiber, with no Mordell-Weil rank. The root determinant is 5^2 times 2^2 times 4, a square; the transcendental determinant square class is 1.
* If b=0, the model is the raw quadratic base change (a twist unramified everywhere on the complex projective line is trivial). The rational model has Mordell-Weil rank two by Shioda-Tate, and both sections pull back independently. Cuspidal ramification would force Picard rank above sixteen, so the trivial lattice has fibers two I5 and four III, plus irreducible I1 fibers. The rank-two Mordell-Weil height determinant before base change has square class 1/20 by unimodularity of the rational elliptic surface and the height discriminant formula. Pullback scales both heights by two, and finite-index saturation contributes only a square. The fiber determinant of the new surface is a square, so its transcendental determinant square class is 5.

Together these exclude all degrees for the determinant-3793 target in this specific route; they do not rule out other rational maps, isotrivial routes, or general correspondences. No PR changed.
