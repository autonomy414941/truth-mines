# Independent checks

The proof, code and manuscript checks used separate Claude Opus 5.5 sessions with tools disabled. The blind proof and implementation sessions received neither the manuscript nor the author's verifier.

## Blind rederivation

The referee received the Fourier convention, the quartic-Gaussian class and the questions about powers and generators. It recovered the density interval \([0,4/9]\), the integer-only exponents for every non-Gaussian member, and the real and complex generator interval \([0,2/7]\). For an unnormalized complex polynomial factor \(A-Cy^2+iDy\), it found \(A\ge2C\ge0\) and \(D^2\le4C(A-2C)\). Its image formula agrees with the manuscript after division by \(A^2\).

The referee independently found a second square-root obstruction at \(c=4/9\). The signed analytic germ at the origin has even moments \(M_k=(2k)!(8k+3)/(3\cdot4^k k!)\) in the \(y\) coordinate. A positive representing measure would make \([M_{i+j}]_{0\le i,j<n}\) positive semidefinite. Direct rational evaluation by the permutation formula gave the leading determinants for \(n=1,\ldots,5\):
\[
1,\quad 25/18,\quad 299/36,\quad 5415/16,\quad -8788675/32 .
\]
This test uses the density with real zeros. The six-point witness in the manuscript uses the strictly positive density at \(c=1/3\).

## Blind implementations

A second session received the family, the test parameter \(c=1/3\), and the generator ansatz. It used the binomial series in \(y^2\) and a Hankel matrix, independently of the imaginary-axis recurrence and the finite-difference verifier. Under the positivity assumption its tenth moment is \(-229005/32\) in the \(y\) coordinate. It also found a sixth-order contradiction: the polynomial \(19v-6v^3\) gives squared integral \(-339\) instead of the Gaussian control's \(+77\). All 56 checks in its raw program passed. The accompanying `independent.py` retains the exact series and moment routines and these controls.

The first implementation tested admissibility of the symmetrized output density when considering generator parameters. That test permits inputs with a negative Fourier transform. It was excluded from the generator certificate. A fresh session received the input polynomial and image formula, with an explicit request to examine the input spectrum. It derived the quadratic minimum, the endpoint \(2/7\), and the difference identity \(7D(2/7-c)=4(1-2r)(1+r)+2\beta^2\) with \(D=2-2r+3r^2+\beta^2\). Its suggested inadmissible input \(r=1,\beta=0\) also gives an inadmissible output. For the intended control, the verifier uses \(r=2/3,\beta=0\): the input spectrum changes sign but the output parameter is exactly \(4/9\). A separate complex control has \(c=1/4\) and negative input spectral polynomial minimum \(-1/8\). The final implementation checks the returned values with explicit failures.

## Manuscript review

A new session received the complete mathematical manuscript, including the six-point bound, without either verifier or the blind responses. **Verdict: ACCEPT.** The reviewer independently expanded the square root, checked the Fourier signs and the generator parameter domain, examined the analytic continuation at both kinds of zeros, and evaluated the finite witness by two methods. Its value was approximately \(-3.03217\times10^{-4}\). The proof uses rational enclosures for that sign.

In response to the referee's presentation comments, the theorem now states the real and complex equivalence directly for each quartic density. The text gives the fixed-spacing Gram entries and their integer enclosures. We checked the original convention against Nosratinia's equation (1), the conjecture and alternative-generator question against the paragraph after Proposition 2, and the polynomial Gaussian version of Hardy's theorem against Jaming and Powell's Theorem 1.1. The referee had no source-browsing tools.

A final separate read of the revised manuscript returned **ACCEPT**. The reviewer rederived the three moments, the contradiction \(361/16>135/16\), the quadratic form \(-339\), and the signed lag weights. Its upper rounding allowance of 240 units in the last place omitted 20 units. The exact floor-based center is \(-303216518\times10^{-12}\), with corrections in \([-512,260]\times10^{-12}\) because the positive weights contribute \(2(120+10)\). Both endpoints are strictly inside the manuscript's certified interval.
