# Independent checks and reproduction

Run the two certificates in this directory:

```sh
python3 -E -B -O verify.py
python3 -E -B -O independent.py
```

The polynomial certificate expands the score in ascending monomials over the rationals, checks every normalized coefficient enclosure in the manuscript and tests the signs at each isolating endpoint. It also substitutes 864 Taylor coefficients into the conjugated Gaussian hypergeometric equation, tests strict radial descent and a finite boundary mode, and exhibits rectangle minors and mixed derivatives of both signs.

The second certificate expands the untransformed beta integral in powers of the complement of its integration variable. Its partial sums bound the integral below, and a geometric majorant bounds the remainder above. It encloses the four log derivatives and all six isolating endpoint signs. Its additional checks exhibit elasticity above its limiting level for the three cases of the endpoint integral ($e+b<1$, $e+b=1$ and $e+b>1$). It checks pointwise strict TP2 for $e=0,1,3/2$ and a negative mixed derivative for $e=1/2$. The scripts require only standard-library rational arithmetic.

The first manuscript referee supplied a second polynomial construction. Expanding $(D+E)^{25}$ in the conditional gamma density gives positive weights for $j=0,\ldots,25$, proportional to

$$
 {25\choose j}\Gamma(65-j)\Gamma(j+1/2)(101+y)^{j-65}(1+y)^{-j-1/2}.
$$

After including $y^{24}$, the log derivative of the $j$th summand is $24/y-(65-j)/(101+y)-(j+1/2)/(1+y)$. Clearing common positive factors gives a polynomial of degree at most 27. The independent verifier evaluates it at the integers from 0 through 27 and recovers all monomial coefficients by Newton interpolation. It obtains the same four coefficient sign runs and checks the interpolant at three additional inputs.

Three deliberate changes in temporary copies each caused the expected optimized-mode failure. These changed a coefficient floor from $-46$ to $+46$, shifted a root bracket by one thousandth, and truncated the raw integral before its geometric majorant dropped below one.

## Manuscript review

A Claude Opus 5.5 session received the complete initial manuscript without the verifiers or any blind responses. It rederived the gamma normalizer, the conjugated equation, strict radial descent, the pointwise strict TP2 implication, and both branches of the necessity proof. It also recovered the four conditional score signs by a different positive finite sum obtained by expanding the conditional gamma density. The initial verdict requested a minor revision. The reviewer asked for coefficient magnitudes sufficient to reproduce Descartes' count, explicit identification of the conditioning direction in the source, and separation of search records from the proof.

The revised manuscript gives integer enclosures for all 28 normalized coefficients, identifies equations (7) and (8) of the accepted manuscript separately, and distinguishes the finite mode at $n_1=2<n_2$ from the unbounded density at $n_1<2<n_2$. It moves literature-search details to the [source notes](sources.md). We checked both source passages directly. The reviewers did not have browsing tools.

A fresh Claude Opus 5.5 session reviewed the revised manuscript and the two core verifier listings. **Final verdict: ACCEPT**, with no required changes. It checked the use of the strict second derivative, the singular and finite endpoint cases, three normalized coefficient enclosures by hand, and the geometric remainder bound. We ran the verifiers separately. The gamma interpolation replay above implements the first referee's suggestion and was also executed independently of the review.

## Blind implementation

A separate Claude Opus 5.5 session received the original beta integral, the witness parameters and the four test inputs. It received neither a proof nor a target sign pattern. Its program bounds a single signed series for the differentiated integral, compares it with a finite sum after a fractional-linear substitution, and builds a signed pseudo-remainder Sturm chain. At the four inputs its signed-tail test certified the signs after 584, 400, 270 and 185 terms, respectively. Its independent Sturm counts on the intervals cut by 0, 16, 24, 36, 50 and infinity were 0, 1, 1, 1, 0. The final nonzero constant in the chain certifies absence of repeated roots.

We replayed the returned program under optimized Python and checked its printed verdicts. All 31 passed, including three defect-detection controls and four supplementary floating-point quadrature comparisons. The square-free count and all signs have rational certificates. The accompanying independent verifier retains the signed pseudo-remainder method, applied to the separately interpolated gamma score. It checks the counts using explicit exceptions.

## Blind analytic rederivation

A fourth completed Claude Opus 5.5 session received only the independent gamma ratios and the questions, together with the four degrees and conditioning value to examine. It recovered the complete boundary/interior classification and strict TP2 criterion without the manuscript or any verifier. Its mode proof is different. Given $y$, $z=x/(1+y)$ has the law of the product of an independent beta-prime variable and a reciprocal beta variable. On the log scale, tilting by $e^{-u}$ converts their convolution into the profile evaluated at $e^u$. For $a>1$ the tilted beta-prime factor is integrable and log-concave, and the tilted log-reciprocal-beta factor is unimodal. Strong unimodality and analyticity then give a unique peak. The manuscript supplies the direct differential equation proof, which also gives negative second derivative at the crossing.

For dependence the blind reviewer used the tilted variable $q=zT/(1+zT)$ supported below $r=z/(1+z)$. Its density is proportional to $q^{U-1}(r-q)^{e-1}(1-q)^b$. For $e>1$, differentiating its mean with respect to $r$ gives a positive covariance, and for $e=1$ the moving upper boundary gives a positive term. The reviewer separately recovered failure below one and the elementary shared-denominator case. It left the finite conditional witness undecided by hand. The blind implementation and both repository certificates settle that finite example exactly. Additional asymptotic conditional suggestions in the blind response are outside this manuscript's claims.
