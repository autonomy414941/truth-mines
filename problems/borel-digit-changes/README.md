# Borel normality and digit changes

Status: open

Can one force a power-law lower bound on the number of changes among the first N digits of an algebraic irrational, without assumptions on prime divisors of the coefficients? In particular consider √2 in base two. A normal number should have asymptotically N/2 binary changes. A power bound would address the basic two-letter word gap for Borel's conjecture.

* Literature. [Bugeaud–Evertse](https://arxiv.org/abs/0709.1560) give a general polylogarithmic lower bound via a quantitative subspace theorem. [Kaneko](https://www.math.tsukuba.ac.jp/~kanekoha/J_Aust_2010.pdf) gives a power bound when an odd prime divides every positive-degree coefficient and not the constant. This does not cover √2. [Vandehey](https://arxiv.org/abs/1711.01722) uses the positivity of convolution tails for the number of ones, which is much weaker than a bound on changes. The [effective Ridout result](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/statements/EffectiveRidout.lean) has a large dependence on the approximation exponent.
* Strategy (argument to test). Write the number as a sparse sum of signed dyadic terms at the changes. Compare the same polynomial identity at many cuts using integer carries and archimedean tail bounds. Try to exploit the simultaneous rank losses as in arithmetic tensor geometry, especially [OpenAI Families 382 and 385](https://github.com/openai/math/blob/main/CONTENTS.md#family-385), to avoid needing a separate prime divisor to prevent cancellations.
