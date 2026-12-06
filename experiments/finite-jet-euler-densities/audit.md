# Verification and independent review

## Blind mathematical rederivation

A Gemini session received the mathematical question and the proposed dichotomy, without the manuscript or verifier. Its verdict was **PROVED** for continuous finite-order scalars natural under all coordinate changes. It recovered the logarithmic jet extension, the affine highest-derivative test and the orientation obstruction in dimension four. For the order-two step it used local rescaling, real cosine resonances and divisibility by the determinant on a square matrix of column vectors. The quotient transforms by the determinant character and yields the Gram determinant. Evaluating the resulting curvature polynomials on nearby round spheres distinguishes their degrees. This gives a route independent of the manuscript's analytic continuation along metrics. The session also recovered the negative-sign obstruction in even dimensions at least six.

## Manuscript review

Claude Opus 5.5 reviewed the full proof in a session separate from the blind derivation and implementation. Its first verdict requested revisions. It verified the highest-derivative wave argument, extension to all sphere metrics and the determinant identity, and recomputed the six-dimensional Pfaffian by splitting its row pairings according to the number of mixed pairs. It asked for a common coordinate normalization along a two-jet fiber, the role of orientation, comparisons with the classical uniqueness theorems, and a checkable pinching calculation.

The revised manuscript received **ACCEPT**. The reviewer verified the common one-jet coordinate change, the oriented Pontryagin counterexample, the signs of the two block contributions and the exact change of variable in Bourguignon–Karcher. It also derived the six-dimensional positive-operator bound for pinching above (4/7). Its last bibliographic qualification, the order-two hypothesis in the statement about Lovelock, is included in the manuscript and source notes.

A separate Gemini manuscript review also returned **ACCEPT**. It checked the order of the three limits in the continuous wave test (frequency, collar width, then ball radius), the extension by real analyticity before scaling, and the enlargement of a linear dependence from wave frequencies to all columns of the Gram matrix. It independently partitioned the fifteen row pairings into five types of sizes 3, 6, 1, 3 and 2, recovering the same cubic and both endpoint sectionals. Two small clarifications from that review have been included: the geodesic normal coordinate convention and the treatment of scalars of order less than two.

## Exact replay

`verify.py` checks all 1,296 four-index tuples for the curvature identities, evaluates the Pfaffian at four interpolation points and on rational pinched witnesses, and checks the 1978 change of variable. Sign reversal in one summand changes the sign of the zero-parameter Pfaffian. A dependent list of vectors tests the vanishing in the polarized determinant identity. These are finite algebraic checks; the rigidity statement in arbitrary dimension uses the proof in the manuscript.


A clean-room Claude Opus implementation received only the tensor definition, the test parameter, and the required controls. It had access to neither the manuscript nor the author's code or cubic coefficients. Its 64 exact checks pass under `python3 -E -B -O independent.py`. The exterior algebra computation, signed operator contraction, and orthogonal eigenform expansion recover the same cubic. At the parameter 1/5, the volume coefficient in the Pfaffian is −48/25. Changing the relative sign of the two triples gives +1152/25. Omitting the Bianchi projection preserves all sectional curvatures and the pair symmetries but violates the first Bianchi identity and gives +597/25. Dropping the wedge reordering sign also fails the round-metric control. The stored program clarifies the distinction between the ratio to the round value and the Euler scalar.
