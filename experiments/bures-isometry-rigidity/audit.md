# Verification and independent review

Three separate Claude Opus 5.5 sessions were used for mathematical rederivation, finite-dimensional verification, and manuscript review. The rederivation and verification sessions received neither the manuscript nor the author's code. The reviewer received the manuscript. All three sessions had tools disabled.

## Manuscript review

**Verdict: ACCEPT.** The reviewer checked the angular coefficient, strict equality in the spectral bound, the logarithmic endpoint, the landmark coordinates, the parallel-line argument at the identity, and the direction of the infimum inequality. In particular, the latter controls preimages of sequences converging inside the cone and suffices for closedness. The final text incorporates the reviewer's requests to specify the factor dividing the rotation coefficient, identify where nonnegativity is proved, and use an explicit existential quantifier for the unitary. The bibliographic checks on Proposition 10 and the earlier Bures proof were made against the primary sources linked in the manuscript.

## Blind mathematical rederivation

**Outcome.** Starting from the two overlap formulas, the blind reviewer proved surjectivity throughout the claimed range and exhibited the exceptions. The bijective classification was supplied as a known result. The following summarizes the independent proof.

Fix \(B>0\) and put \(Y_i=\phi(s_i^2 B)\), where \(s_1=\lambda s_0+(1-\lambda)s_2\) and \(0<s_0<s_1<s_2\). Homogeneity of the source overlap and preservation of the discrepancy make
\[
 K_p(X,Y_1)-\lambda K_p(X,Y_0)-(1-\lambda)K_p(X,Y_2)
\]
constant on the open image. Real analyticity extends the identity to the whole cone. Letting \(X\) tend to zero along the scalar matrices gives constant zero.

For \(p>0\), let \(X\) approach the projection onto a unit vector \(u\). With \(q_i(u)=u^*Y_i^{p/2}u\) and \(r=1/p\), one obtains \(q_1^r=\lambda q_0^r+(1-\lambda)q_2^r\). This extends to all vectors by homogeneity. Make \(q_0\) the identity and \(q_2\) diagonal by congruence. Two unequal diagonal entries of \(q_2\) would make the parallelogram identity for \(q_1\) require additivity of the weighted power mean of order \(r\) on two nonproportional positive vectors. Strict convexity or strict concavity of the scalar power excludes this for \(r\ne1\). The three \(Y_i\) are proportional.

For \(p=0\), take \(X=\exp(tuu^*)\). The largest eigenvalue of \(tuu^*+\log Y_i\) is \(t+u^*(\log Y_i)u+O(1/t)\) by the Schur complement, and the others stay bounded by interlacing and the lower bound on \(\log Y_i\). Dividing by \(e^{t/2}\) leaves the same affine identity for the exponentials of \(u^*(\log Y_i)u/2\). Along a real great circle each exponent has the form \(m+\operatorname{Re}(z e^{2i\theta})\). The exponentials for distinct \(z\) are linearly independent: continue \(2\theta\) to \(a-iT\) and successively isolate the term of largest real growth rate for generic \(a\). All three coefficients in the identity are nonzero, so the three \(z\)'s coincide. Testing pairs of eigenvectors of \(\log Y_i-\log Y_0\) shows that its eigenvalues are equal. Again the \(Y_i\) are proportional.

Each ray thus has the form \(\phi(s^2B)=(s+b_B)^2C_B\), where \(b_B\ge0\) and \(\operatorname{tr}C_B=\operatorname{tr}B\), by scalar half-line isometry. Comparing coefficients in the two-ray preservation identity gives \(b_A\operatorname{tr}A=b_B K_p(A,B)\) and \(b_B\operatorname{tr}B=b_A K_p(A,B)\). For each \(A\) choose a commuting, nonproportional \(B\). Strict Cauchy–Schwarz forces \(b_A=0\). This proves homogeneity and trace preservation. The reviewer then used rank-one tests against a putative singular limit of preimages and the lower overlap bound to prove closedness. This proves surjectivity independently of the Riemannian argument.

## Exact finite checks

The author's verifier passes 312 test cases. These use trace recurrences, translations, diagonal expansions, a finite noncommuting orbit at the logarithmic endpoint, and trace-one tests approaching a pure state. Six negative controls changed the normalization, recurrence sign, second-order correction, exceptional parameter, logarithmic overlap, or minimum-overlap inequality. Each failed in optimized Python.

The independent implementation uses rational rotations to check the trace and determinant of the two-dimensional sandwich. For the logarithmic endpoint it exponentiates the matrix directly in the truncated Taylor algebra through degree two. A submultiplicative norm bounds the matrix-exponential remainder, and outward-rounded rational intervals enclose each coefficient. The resulting enclosures agree with the closed-form values to interval widths below \(2^{-120}\) on the stated examples. The retained exact portion of the independent program passes 81 tests. Its logarithm uses exact rational powers for the analytic remainder so the calculation terminates promptly even below the dyadic rounding scale. Three additional negative controls reverse the second-order coefficient, distort a rational rotation, and change the second Taylor coefficient of the cosine. Each fails at the intended identity.

Both programs were run with `python3 -E -B -O`. They use the standard library and explicit exceptions. The dimension-independent and real-parameter conclusions rely on the manuscript proof.
