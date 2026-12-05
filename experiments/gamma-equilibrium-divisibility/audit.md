# Verification record

To reproduce the finite certificates, run both commands in this directory.

```sh
python3 -E -B -O verify.py
python3 -E -B -O independent.py
```

Both programs use only the standard library. The three unedited prior-art searches cover the [original conjecture](prior-work.md), [alternate terminology](prior-work-aliases.md), and [unequal rates](prior-work-rates.md). Each records a response from all ten venues.

## Blind rederivation

A Claude Opus 5.5 session received the definitions and the two classification questions. It had no manuscript, code, claimed answers or tool access. It derived the cutoff at four for real gamma shapes, precisely the positive integers above four, and the universal four-phase cutoff for exponential sums, including the open sets of distinct rates.

It recovered gamma positivity by a keyhole-contour inversion of the logarithmic derivative and exclusion by the abscissa of convergence for a positive Laplace transform. For four rates it found a different real-root estimate. With ordered rates, let \(L=\lambda_4\) and \(m=(\lambda_1+\lambda_2+\lambda_3)/3\). The outer real root parameter \(u>L\) satisfies \(u\le L+m\). Indeed \(\prod_{j\le3}(m+L-\lambda_j)\ge m^2(3L-2m)\ge m^2L\) and \(\prod_{j\le3}\lambda_j\le m^3\). Hence \(\prod_j(L+m-\lambda_j)\ge\prod_j\lambda_j\), and the left product increases above \(L\). If the other roots form a conjugate pair, their common real part is at least \(m\) by the sum of the roots. This gives an independent AM–GM bound for their kernel contribution.

## Exact arithmetic

The primary verifier compares 192 rational Taylor coefficients from the Erlang mixture with coefficients from its logarithmic derivative. The first negative coefficient at shape five and tilt two occurs at order 19. Shapes one through four give positive controls through order 24. It also checks the endpoint kernel, the shape-transfer identity, and examples of both real and nonreal root pairs at four unequal rates.

For the five distinct rates, it checks the polynomial division at six integers and evaluates the real and imaginary parts along the curve in the proof by exact arithmetic in pairs. Three deliberately altered copies were run under optimized Python. Changing the constant coefficient from 3024 to 3025, reversing the endpoint sign at zero, and reversing the nineteenth-cumulant sign each failed its corresponding check.

A second Claude Opus 5.5 session wrote the independent verifier from the probability model, the five rates, the tilt and the requested control cases. It had no access to the manuscript, the primary verifier or any tools. The only edits to its implementation changed display formatting and comments. Its 21 checks passed on replay.

The code builds the transform both by summing phase occupancies and by polynomial division. Rational Routh tables enclose a simple conjugate pair for the five rates in \(-4.84<\Re s<-4.83\), \(6.37<|\Im s|<6.39\). The four-rate controls \((5,6,7,8)\) and \((6,7,8,9)\) each have zero roots to the right of their rightmost pole. A cyclic polynomial product over the rationals and a separate integration of the tilted Erlang density give identical cumulants at each order through 19 for shapes four and five. The negative rational value at shape five agrees with the primary verifier. Reversing the predicted root count or cumulant sign, or enlarging the inner disk to radius 6.5, each caused the independent verifier to fail.

## Manuscript review

A separate Claude Opus 5.5 reader checked the full proofs, including the analytic continuation, repeated roots and rates, the open sets of counterexamples, and the explicit polynomial certificate. It found the theorems sound and requested minor revisions. The revision distinguishes the known infinite-divisibility implications in the introduction, identifies the precise Ferreira–Simon estimates, and limits attribution of the original conjecture to the published equal-rate statement. It also adds references for classical tools, gives the exact cumulant recurrence in the paper, and spells out finite-support approximation and stability at the explicit rate vector.

A fresh Claude Opus 5.5 reader reviewed the revised manuscript, rechecked its central identities and the six revision items, and returned **ACCEPT**. Both readers worked with the manuscript text alone. The source checks and the exact execution of both programs were performed separately.
