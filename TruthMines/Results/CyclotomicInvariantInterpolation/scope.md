# Scope and verification

The route tested is the following possible step in passing from interpolation to an integral regulator generator. One can lift a primitive invariant value at each weight separately, the global obstruction group in degree two vanishes and the determinant is trivialized over the weight algebra. Must one be able to specialize a single integral class to primitive invariant values at all those weights? The [mixed-signature example](examples.md) disproves the implication for two weights, without requiring invariance of the family. Equations (1)–(4) measure the loss. The [auxiliary calculation](auxiliary.md) changes the answer over a finite range but recovers the loss if integrality and invariance are imposed over the whole range.

## Boundary with the literature

* Burns, Kurihara and Sano, [On Stark elements of arbitrary weight and their p-adic families](https://arxiv.org/abs/1607.06607), §3.3, formulate congruences involving twists, modified cohomology, specified idempotents and Stark elements. Requiring simultaneous raw primitivity in invariant lines is a different condition.
* Bullach, Burns and Sano, [On p-adic families of special elements for rank-one motives](https://arxiv.org/abs/2105.10975), Hypothesis 2.5(ii), Remark 2.7 and Definition 3.16, explicitly address the torsion issue and use modified cohomology and higher-rank Soulé twists. Bullach and Daoud, [On universal norms for p-adic representations in higher-rank Iwasawa theory](https://arxiv.org/abs/2007.07454), Hypotheses (3.1)(3), impose torsion-freeness of the relevant finite level groups. Here even the restriction of \(\chi^n\) to \(G_E\) is trivial modulo \(p\), and \(\mathbf Q_p/\mathbf Z_p(n)\) has finite nonzero invariants. The resulting finite degree-one torsion is retained in the calculation. We make no claim against the conjectures or results of those papers.
* The cyclic resolutions, Shapiro calculation, bidual pairing and Weierstrass division are standard inputs. The tree calculation for the first Koszul boundary is also classical. The proposed contribution is the full finite bidual comparison (9), the exact invariant image at several independent weights including nonsplit overlap, its finite-precision version and the concrete arithmetic failures. A search of the literature on universal norms, Stark congruences, Galois modules over \(p\)-rational fields and higher twists did not identify this joint calculation. Priority remains subject to further review.

## Checks

The [integer script](checks/interpolate.py) starts with the entire regular representation in each component. Let \(L\) be the matrix image obtained from the translates of the column entries times \(1,\ldots,X^{m-1}\) after evaluation at the chosen roots. Let \(M\) denote the direct sum of the prescribed finite invariant lattices, \(M_{-i}\) that sum omitting one line, and \(M_c\) the direct sum at the error precisions. The code supplies the signed finite exponents from (1) as input. Writing \(\iota\) for a Smith length in the common ambient space, it checks
\[
 \iota(L)-\iota(L+M),\quad
 \iota(L+M_{-i})-\iota(L+M),\quad
 \sum a_i+\iota(L+M)-\iota(L+M_c)
\]
against (3), (4), (11), respectively. These are the stated quantities by the second isomorphism theorem. The elimination uses a finite modulus with a check that every pivot is visible. Cases include \(C_9\to C_3\) with kernel of order three and a rank-three transverse kernel.

The [Lean targets](Statement.lean) specify the exact polynomial criterion and the sharp absolute Galois cochain assertion for the cubic. The polynomial target works for any surjective homomorphism of finite abelian groups to a cyclic group if the interpolation points obey the stated regularity, by the polynomial part of (10). It uses the equivalent divisibility by \(\prod x_i\) after multiplying by the kernel size. The cochain target includes existence of primitive individual values, individual surjectivity, simultaneous divisibility and a single sharp family. They are statements awaiting formal proofs. Neither the tests nor these two targets alone establish all the comparison theorems in the research proof.
