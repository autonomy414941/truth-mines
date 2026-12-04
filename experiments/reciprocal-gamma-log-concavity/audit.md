# Verification and scope

The proof covers every admissible sequence and all positive parameters. The scripts test finite instances by different methods. Both use only the Python standard library. Run from this directory.

~~~sh
python3 -E -B -O verify.py
python3 -E -B -O independent.py
~~~

## Exact reflection and triangle checks

For integers \(u,v\ge2\), put \(1-t=r y,\ 1-s=r(1-y)\) on the upper triangle. The Jacobian is \(r\). Expanding the integer powers of \(1-r y\) and \(1-r(1-y)\) reduces the integral of \((2-t-s)^m\) to a finite sum. Its term indexed by \(i,j\) contains \(B(i+1,j+1)/(m+i+j+2)\). The verifier compares the resulting rational difference, including normalization and \(m!\), with a direct Cauchy product in 180 cases. These include the endpoint \(a=1\), where the outer triangle term is zero.

For the mixed pair \((a,d)=(1/6,11/6)\) and \((b,c)=(1/2,3/2)\), reflection gives \(\pi/(\Gamma(a)\Gamma(d))=3/5\) and \(\pi/(\Gamma(b)\Gamma(c))=2\). All subsequent coefficients of \(\pi D_h\) are rational by gamma recurrence. The verifier checks every degree through 50 for unit weights and for a triangular sequence with leading and trailing zeros. Each occupied degree is strictly positive and each empty degree vanishes.

The half-integer tuple \((1/2,3/2,3/2,5/2)\) supplies a further 51 rational comparisons after scaling by \(\pi\).

For \((a,b,c,d)=(1/6,1/2,1/2,5/6)\), the corresponding reflection factors are \(1/2\) and \(1\). The first negative coefficient is at degree 43. Direct summation with a geometric remainder certifies \(D(1)>0>D(64)\). A truncation of the unit sequence after index 43 retains the negative coefficient and has a positive final coefficient at degree 86. This illustrates why the single sign change in the theorem is stated for the unit sequence. In another control the positive sequence \((1,1/4,1/4,1/4,1)\) fails log-concavity. At \((a,b,c,d)=(1,2,2,3)\), its fourth coefficient is \(-11/2304\).

## Related results

Liu's asymptotic theorem supplies the negative region for the same classical gamma series and the same positive parameters. For related questions, a formal counterexample addresses the original coefficient clause at negative base, and Derbazi's Proposition 3.7 concerns shifted ratios of gamma products under a positive Laplace representation. [Liu](https://doi.org/10.5281/zenodo.22729164) · [Formal coefficient counterexample](https://www.trureturing.org/research/kalmykov-karp-2013-reciprocal-gamma-turanian-coefficients/) · [Derbazi, §3.5](https://arxiv.org/html/2607.02511v1#S3.SS5)

## Independent proof and manuscript review

Claude Opus 5.5 worked from the definitions and the proposed boundary in a fresh, tool-disabled session. It had no access to the manuscript, the triangle representation, or the verifiers. It independently recovered the cancellation of the lower triangle, the folded hyperbolic-cosine comparison, the centered-interval reduction for log-concave weights, and the distinction between the boundary and the mixed-sign case. It obtained both of Liu's leading terms, the single change of coefficient sign for unit weights, and the unique positive zero. It also observed directly that truncating the unit weights can give two changes of coefficient sign.

A separate tool-disabled Claude Opus 5.5 session read the manuscript and returned **ACCEPT**, with no required revisions. The referee recalculated the normalization of both integrals, checked the uniform corner bounds needed for analytic continuation, and checked the treatment of zero gamma prefactors at the boundary. The referee also verified the sign orientations in both crossing arguments and the derivative proving simplicity of the zero. The manuscript now explicitly states continuity of the integrated density ratio.

## Blind coefficient verifier

A third tool-disabled Claude Opus 5.5 session received the coefficient definitions and test objectives. It proposed clearing the rising-factorial denominators with integer suffix products and supplied the coefficient-sign routine and rational test cases. Its response omitted the beginning of the proposed gamma-enclosure code. A fourth, manuscript-blind Opus 5.5 session independently supplied the missing arithmetic by a different method. The deposited script combines the integer comparison and examples from the first implementation with the second implementation's gamma bounds.

Write \(\rho=\Gamma(b)\Gamma(c)/(\Gamma(a)\Gamma(d))\). For each positive rational \(s\le4\) the second implementation evaluates a rational enclosure of \(G(s)=e^T T^{-s}\Gamma(s)\) at \(T=450\). Expanding \(e^{T-t}\) on \([0,T]\) gives the positive series \(\sum_{k\ge0}T^k/(s)_{k+1}\), where \((s)_j\) denotes the rising factorial. The integral over \([T,\infty)\) adds a term between zero and one. The factors \(e^T T^{-s}\) cancel in the ratio. Outward rounding and a geometric remainder give an interval of width less than \(2^{-560}\) for every input ratio. Three gamma recurrence identities and a duplication/reflection identity check these enclosures against exact values.

The system interpreter ran both scripts with environment isolation, bytecode output disabled, and optimization enabled. The independent program certified 1,460 coefficient signs and support checks at eight parameter triples, including two with \(d=1\). On the two triples below the boundary, the first negative degrees were 7 and 28 respectively, with negative coefficients again at degrees 300 and 500. A separate scratch calculation using Taylor bounds for \(e^{-t}\) in the defining gamma integral returned overlapping enclosures for all eight ratios.
