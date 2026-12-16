# Odd perfect numbers and the radical

Status: open

Can an odd perfect number exist? Seek an obstruction via adelic height inequalities on the graph of prime powers feeding the divisor-sum identity. A strong intermediate target is the asymptotically sharp radical bound rad(N) ≤ N^(1/2+o(1)) for perfect N.

## Starting point

* Literature. [Taylor](https://hexagonmath.org/2612.01892v1) reports rad(N)^122 ≤ C N^73, and [Xin](https://doi.org/10.5281/zenodo.25191347) reports rad(N) ≤ 2^10 N^(13/22) for odd perfect numbers, both with Lean proofs. The multiplicity question concerns counts of primes, not logarithmic sizes.
* Plan (unverified). For a hypothetical large Euler prime with exponent one, charge local incoming valuations to common Archimedean heights. Compare them on many overlapping cuts, and seek extra restrictions from simultaneous small denominators of the multiplicative identities. A small numerical exponent change alone would not meet the goal.

## Current route to a largest-prime bound

* Literature. [Acquaah–Konyagin, as recorded in Bibby–Vyncke–Zelinsky (2021), (1)](https://math.colgate.edu/~integers/v115/v115.pdf) gives q³<3N for every prime divisor q of an odd perfect number. The second- and third-largest prime bounds do not improve this for the Euler prime.
* Argument under verification. I obtain a candidate **logarithmic saving**, q³(log N)^δ ≪ N for an absolute δ>0. A near-extremal q forces two small integer cofactors. Compare a cyclic family of local congruences simultaneously using a height bound by a box of residues, and compare the two orders of approximation at each prime by an exponent pigeonhole argument. Then count pure suppliers in groups by the order of the associated roots of unity. See the log for details. This is a different target from the radical exponent, addressing the single large prime obstruction directly. Formalization in progress.

## Stronger target from counting prime lengths

* Lean. The common-height bounds, two-precision comparison, individual concentration lemma, and the dyadic grouping of pure rows by order are checked in isolation. For large R this gives an≤4D, n≥R/(5b) outside the exceptional rows, and at most twice the maximum a in any fixed such length n+1. The crude version that splits at R=2^(1024b) is also checked through the resulting dichotomy on D.
* Argument, in progress. Replace that split by a polynomial threshold in b. The product of prime lengths l=n+1 in (X,2X] divides the central binomial coefficient, so these rows together contribute O(D/log X). Only O(log b) such intervals cover R/(5b)≤n<R, and n≥R is handled by the product dividing r−1. Thus R≫b^C forces most supply into exceptional rows too. This should give the stronger q³ exp(c(log N)^δ) ≪ N, equivalent to log N bounded by a polynomial in 1+log(8N/q³).

## Checked headline

* Lean. The full integer theorem now compiles from oddness and σ(N)=2N, with no imported conjectures. For any prime divisor q and k≥0 with (512k)^31 ≤ floor(log₂ N), we have q³ 2^k ≤ 8192 N. This beats every fixed logarithmic saving asymptotically. The constant makes it ineffective at ordinary sizes. Verification and a fresh literature check for review are next.
* Lean. In the proof, R≤(40b)^6 gives D≪b^25. For the other range the large-base estimate is sharpened to 4an≤9D, and the factor-sixteen grouping gives 15 sum a≤16 max a. Prime lengths in intervals then leave 1/25 of the supply for exceptional rows. Their contributions force D≪b^5 and hence R≪b^12. No classification of Nagell–Ljunggren solutions is used.
