# The zero-error binary adder with three or more users

Status: solved

For h users sending binary words, all coordinatewise integer sums must be distinct across message tuples. Seek a strict gap between the supremum of log product sizes per coordinate and the vanishing-error entropy benchmark H(Bin(h,1/2)) for every h≥3. Background includes [Bross and Blake](https://doi.org/10.1109/18.651062) and [Balogh et al.](https://arxiv.org/abs/2312.11723).

## Approach

Argument to develop. Globally complementing any subset of the users preserves unique decoding by exchanging messages between two input tuples. In a random orientation the event of all bits being equal in a coordinate has probability q=2^(1−h). Mark those events in an exponential tilt. Conditional on the marks with orientations, users are independent. Compare the output entropy on the remaining coordinates against all orientations, using the relative entropy cost of the signed sum bias. Separately average the unconditioned log probability score over every orientation except the one used for marking. This gives a negative slope for the all-equal frequency and might combine with the positive slope of the conditional bound to force a gap.

## A proposed proof for all h≥3 (argument)

Use natural logarithms, H=H(Bin(h,1/2)), L=h ln2−H and q=2^(1−h). Write G for the number of constant columns (all users equal). Under any orientation unique decoding gives an exponential packing inequality for the log binomial score f(b)=ln binom(h,|b|)−h ln2. It also gives one for f plus u times the signed sum of the bits minus h u²/2, by the cosh bound. Average the latter over all global sign choices with u the mean oriented sum divided by h, separately for each coordinate. On independent inputs with mean signs yᵢ this gives an entropy bound H−A/(2h) per coordinate, A=Σ yᵢ². The constant-column probability is g=q F, F=(∏(1+yᵢ)+∏(1−yᵢ))/2. Need H−A/(2h) ≤ H+λ(g−q) with λ>L/(1−q).

For h≥6 use F≥∏(1−yᵢ²)≥1−A. For h=3, F≥1−A/2. For h=4 or 5 use the quartic term e₄. At h=4 it is at least −A²/16. At h=5 some fourfold product is nonnegative, so e₄ is bounded below by −u times the sum of absolute triple products among the other four variables, where u is the absolute value of the omitted variable. This is at least −u(A−u²)^(3/2)/2 ≥ −3A²/16. Combining with F≥0 gives constants 5/8 and 3/4 respectively in 1−F≤c A. The choices λ=1/(2hqc) work by direct logs up to h=6 and L≤(h−1)ln2 thereafter.

Second bound. Excluding the marking orientation alone works at h=3, but beyond that the log score is not constant off the two extremes. All nontrivial even Walsh coefficients of f are strictly negative. Expand log factorial in the count and its complement. On selecting k bits a character sum takes kth forward differences up to sign, averaged over the remaining count. For k≥2 the kth difference with sign (−1)^k of log factorial is strictly positive by the alternating finite differences of log. These follow from the explicit derivatives of differences of log. Thus reweighting global signs by nonnegative weights proportional to 1 minus each character gives expected log score −H+cχ at that character, c>0. Mix over all even nontrivial characters with inverse coefficient weights to obtain the score −H+δ(g−q), δ>0.

Tilt by tG, write S=Σ exp(tG) and d=E G/n−q under the tilt. Choose an initial global orientation with uniform mean G≥nq so ln M/n ≤ ln S/n−tq for product size M. The second bound gives ln S/n−tq ≤ H−(δ−t)d. Mark each constant column in the tilt with probability p=1−exp(−t), with weight β=exp t−1 for each marked sign. Conditional on the marks with signs, the words are independent and the remaining code is uniquely decodable. Give each mark orientation budget β q/2 relative to the unmarked budget. Jensen's inequality for the joint measure gives

    ln S/n−tq ≤ H + ln(1+β q) − tq − p q [λ(1−q)−L] + (λ(1−p)+p(L+λ q))d.

For sufficiently small positive t the intercept is strictly below H since the bracket is positive. Take t<δ and combine the bounds to get a uniform strict gap. The argument is now formalized as follows.

## Verified result

Lean. [PR #673](https://github.com/tomato414941/truth-mines/pull/673) proves a strictly positive gap ε_h, uniformly in block length, for every h≥3. All 18 changed modules and four downstream modules passed the local build and compiled axiom audit, and the static gate passed. In the proof δ is the reciprocal of the uniform mean of 1+2^(−h) times the sum over nontrivial even v of 2(1−χᵥ)/cᵥ, with cᵥ the absolute value of the respective Fourier coefficient. Put Δ=λ(1−q)−L, β=min(δ,Δ)/2 and t=ln(1+β). The gap formula is

    ε_h=(δ−t)(Δp q−ln(1+β q)+tq)/(δ−t+λ−pΔ).

This resolves the strict gap question. The exact zero-error rates remain unknown. The formula can give very small gaps at large h. The direct comparison for h≥3 is [Balogh et al., equation (1) and Table 1](https://arxiv.org/pdf/2312.11723#page=2). For h=2 the stronger separate bound in #671 merged after review.
