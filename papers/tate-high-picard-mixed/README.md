# Tate classes on mixed products of high-Picard K3 surfaces over finite fields

## Statement

Let \(X_1,\ldots,X_s\) be projective K3 surfaces over a finite field \(k\), each of geometric Picard number at least \(18\). Then for every finite extension \(k'/k\), every \(\ell\ne\operatorname{char}k\), every tuple of nonnegative integers \(n_i\), and every \(r\), the cycle class map
\[
\mathrm{CH}^r\!\left(\prod_i X_{i,k'}^{\,n_i}\right)\otimes\mathbb Q_\ell
\longrightarrow H_{\mathrm{et}}^{2r}\!\left(\prod_i\overline X_i^{\,n_i},\mathbb Q_\ell(r)\right)^{\operatorname{Gal}(\bar k/k')}
\]
is surjective. No common Frobenius polynomial, fixed height, or common CM field is required.

More generally the same assertion holds if each factor is either supersingular or admits a projective Picard-preserving CM lift over a finite extension of the Witt fraction field whose rational transcendental quadratic space embeds isometrically in \(U_{\mathbb Q}^3\oplus\langle-d\rangle\) for some positive integer \(d\) (the integer may vary with the factor).

The argument uses the all-abelian Tate theorem as reported in [Milne, Theorem 3.1, version 3](https://hexagonmath.org/2611.00244v3), via the all-CM Hodge theorem; see the independent exposition [van Hoften–Sempliner, version 2](https://hexagonmath.org/2610.00259v2). In dependency terms the transfer below is conditional only on abelian Tate surjectivity for the particular auxiliary products; it does not postulate a K3 Tate theorem in codimension greater than one or a universal algebraic Kuga–Satake correspondence.

## Splitting the transcendental part after finite base change

For a finite-height factor, first extend the finite field to define its geometric Picard group and stabilize its endomorphism field data. [Ito–Ito–Koshikawa, Theorem 3.10](https://arxiv.org/abs/2206.10086) supplies a smooth projective Picard-preserving lift over a finite extension of \(W(k)[1/p]\)'s valuation ring whose generic fiber \(S\) is CM. In this use one chooses a maximal subfield stable under the transpose involution, as in their theorem. By Picard preservation, the dimension of the complex transcendental part is \(22-\rho\), so it is at most four in the headline range. A rational quadratic space of signature \((2,0)\) embeds in \(U^2\), by diagonalizing and placing the two positive lines in distinct hyperbolic planes. A rational space of signature \((2,2)\) embeds in \(U^3\oplus\langle-d\rangle\): diagonalize, place three lines in three distinct hyperbolic planes, and use one remaining negative line, scaling its generator so its negative coefficient is an integer. These are the finite-height possibilities in this range. In the more general statement the required embedding is already an assumption.

Apply [Floccari, Theorem 5.11 and Remark 3.4](https://doi.org/10.2140/gt.2026.30.1129) to the complex lift, using the smaller Kuga–Satake abelian variety \(A=KS'(S)\) of its transcendental Hodge structure. The embedding
\[
T(S)\ \longrightarrow\ H^1(A)^{\otimes2}\ \subset\ H^2(A^2)
\]
is algebraic. It admits an algebraic cohomological retraction by Floccari's Proposition 3.6 (or by the algebraic adjoint with polarizations and polynomial inversion on the image). More explicitly, in degree two on \(S\) use the degree-two Künneth projector minus the algebraic divisor projector, computed with the inverse of the Néron–Severi intersection matrix. The two cycles then have composition equal to the transcendental projector in cohomology. The map from the Hodge group of \(A\) to that of \(T(S)\) has finite kernel (the spin cover on the Hodge group), so the CM property of \(S\) implies that \(A\) is CM.

Fix an embedding of the algebraic closure of the local fraction field into \(\mathbb C\). The CM abelian variety can be taken over that algebraic closure: a complex CM abelian variety is defined over a number field. Transport its chosen complex model and the two correspondence classes to the algebraic closure of the local field. To descend the complex cycle representatives, spread the finitely many irreducible components over an integral finite-type parameter scheme over the algebraically closed local field, make them flat over a nonempty open by generic flatness, and specialize at a closed point of the connected open. The cohomology classes on the fixed smooth proper source and target are locally constant, so this changes none of the cohomological identities. Finitely many data then descend to a finite local extension.

By [Serre–Tate, Theorem 6](https://annals.math.princeton.edu/1968/88-3/p05), after a further finite extension the CM abelian variety has good reduction. One can apply this to the chosen number-field model at the induced finite place, or directly after the local extension. Over a common discrete valuation ring all surfaces and abelian varieties therefore have smooth proper models. Specialization of the two correspondences, compatibility with smooth proper base change, and Picard preservation give a split injection
\[
T_\ell(X)\ \lhook\joinrel\longrightarrow H_{\mathrm{et}}^2(B,\mathbb Q_\ell)
\]
with algebraic left inverse on the special fiber, over a finite extension of the original finite field; here \(B\) is the reduction of \(A^2\). The maps preserve cohomological degree (both are degree-zero correspondences in the appropriate direction) and commute with Frobenius. This specializes the actual algebraic splitting, not just an inclusion of Frobenius eigenvalues.

## Mixed classes and fixed-field descent

For each factor decompose cohomology into \(H^0\), the divisor subspace, \(T_\ell\), and \(H^4\), using algebraic projectors after extending the finite field. A supersingular factor contributes only the algebraic pieces, by the divisorial Tate theorem for K3 surfaces. Tensoring projectors decomposes a Tate class into components of this form, and the pieces involving the algebraic summands are products with algebraic classes. Thus it remains to treat a tensor product of transcendental summands. Tensor the specialized split injections to put such a Tate class in the cohomology of a **single product** of the associated abelian varieties, allowing repetitions. The resulting class is Frobenius-fixed in the appropriate Tate twist. The arbitrary-product abelian Tate theorem supplies a cycle, and the tensor of the specialized retractions sends it back to the given class. This avoids inferring mixed Tate classes from a theorem on powers of individual factors.

The enlarged field may be needed to define cycles, correspondences, and divisors, but not for the statement. If an original class is fixed over \(k'\) and is represented over a further finite extension, push that cycle forward along the finite field projection and divide by the extension degree. The restriction-corestriction identity makes its class the originally specified one. The proof works in every degree and for arbitrary finitely many factors and copies.

## Closest comparisons and scope

[Ito–Ito–Koshikawa](https://doi.org/10.1017/fms.2021.24) prove the square theorem and identify extra assumptions that can be removed for the square. Their [Hodge standard paper](https://arxiv.org/abs/2206.10086), especially Theorem 1.4 and §5, treats powers in a neat case and supplies the Picard-preserving lift used here. [Yu–Yui](https://arxiv.org/abs/0709.1979) prove cases of products of two K3 surfaces, including the different-height case under their hypotheses. The [current large-Picard product Hodge manuscript](https://rstation.ai/problems/hodge_conjecture/papers/29) concerns characteristic zero and includes an extra hypothesis for a family of nonnormal quartic CM fields. The transfer here bypasses compatibility of selected lifts' Hodge and Tate classes by using the algebraic retraction on the special fiber and the full abelian Tate result. It also does not identify ordinary K3 surfaces with equal Frobenius spectra, as in Truth Mines draft #537: there is no equal-spectrum hypothesis.

This is a written motivic transfer argument with its geometric and arithmetic inputs identified; it is not machine formalized. It does not assert that every Picard-16 lift lies in the indicated quadratic locus, that all higher Tate classes lift, or that the Tate conjecture holds for general K3 products or general varieties.
