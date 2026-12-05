# Verification and independent review

Both verifiers use the Python standard library and run under optimization.

~~~sh
python3 -E -B -O verify.py
python3 -E -B -O independent.py
~~~

## Checks on the explicit example

The first program integrates monomials by polynomial primitives, checks \(L(1)=0\), \(\pi L(z)=-1/16\) and \(L(a^j)=0\) for \(0\le j\le12\), then evaluates the Taylor series of \(1/a\) through degree 300. An exact tail majorant and rational bounds on \(\pi\) enclose \(L(1/a)\) between \(1-10^{-8}\) and \(1+10^{-8}\). Changing the shift from \(11/10\) to \(9/10\), negating the polynomial primitive, or admitting unit gain in the open unit ball each caused the corresponding check to fail.

Claude Opus 5.5 received the cubic and segment, with no access to the manuscript or first verifier. It computed the index in two ways. One counts signed crossings at the midpoint and the identified endpoints. The other factors the cubic. Each factor stays in the right half-plane. With the forward orientation the three endpoint products \(w_{\rm end}\overline{w_{\rm start}}\) have positive imaginary parts and product \(25/1024\). Hence each argument increment lies in \((0,\pi)\), and their sum is the unique multiple of \(2\pi\) in \((0,3\pi)\). Both methods also give \(-1\) in reverse. The submitted independent verifier retains these computations in shortened form. Changing the numerator of the product check or reversing the ray-crossing sign caused it to fail.

The first blind program correctly found \(\operatorname{dist}(0,J)=1/32\). It interpreted the requested critical radius as that geometric distance. A separate manuscript-blind session received the definitions of \(K=a(\overline{\mathbb D})\) and the scalar feedback equation. It verified \(\operatorname{dist}(0,K)\ge1/1000\), certified \(12\) as an exterior resolvent point, and evaluated all nine combinations of index \(0,\pm1\) and radius \(1/2,1,2\) under both gain conventions. Those checks complete the independent verifier. Both original blind programs and the consolidated program were executed under the flags above.

## Manuscript review

A separate Claude Opus 5.5 session reviewed the manuscript, recomputed the cubic identities, and returned **ACCEPT**. It checked the compact-channel hypothesis, gain normalization for orthogonal projections, optimality of band span three, and the boundary-integral construction with repeated traversals, cusps, tangencies and degenerate vertical sides. Following its suggestion, the manuscript subdivides each vertical cut at every graph point before pairing opposite orientations, and gives the transfer norm for the orthogonal output projection explicitly. The referee worked from the transcribed conjecture; the comparison with the original paper and the related publications was checked separately against the sources linked in the manuscript.

A problem-only rederivation recovered the signed index, the rank-one channels, both gain conventions and the sharp band span. It used a separate argument for analytic quadratics: when the translated disk contains zero its squared image is star-shaped about zero; otherwise squaring is injective on the closed disk. The reader also derived a partial-loop construction for producing a jump on a hole. That construction alone does not prescribe zero transfer on every other hole. The reader qualified the blindness of its session, so we did not use it as the sole blind rederivation.

A fresh Opus 5.5 session with a replacement system prompt, automatic memory and hooks disabled, and no tools received the symbol, segment and question only. It independently recovered the gain-one jump and the indicator of any specified hole. Its construction puts the derivative in the input vector, then integrates the output over one circle preimage of each signed boundary edge. The finite graph decomposition was supplied as a permitted lemma in this last session; the manuscript referee separately checked its proof. The blind derivation's auxiliary boundary-norm estimate omitted the normalization of circle measure (for normalized Hardy norm the full-circle bound is \(2\pi\|h\|_{H^2}\)). Its phrase “stable under compact perturbation” refers here to persistence of the old spectral points under addition of compact operators, while new points can enter. The manuscript uses normalized Cauchy–Schwarz and needs only the zero feedback to retain the original spectrum in the union.
