# Mean-based reconstruction of ordered graphs

Status: open

## External problem

[McGregor and Sengupta, Section 6](https://doi.org/10.4230/LIPIcs.ICALP.2022.96) ask about optimality of the sample exponents for mean-based reconstruction in their ordered model. For arbitrary ordered graphs they give an upper bound exp(Õ(sqrt n)). Seek exp(Ω(sqrt n)) cost in the approximate coordinate mean model of [De, O'Donnell and Servedio](https://arxiv.org/abs/1612.03148), for every fixed retention probability. Observations are random principal submatrices with one common set of survivors.

## Strategy

Argument to test. Index each edge by its first position and its gap. Place a square of arbitrary edge indicators away from both axes. Approximate a bounded number of rescaled Taylor coefficients in each variable and count the possible records. A collision should make two mean generating functions close near frequency zero. The offsets damp the rest of the frequency torus. The target needs exponentially precise approximate moments instead of exact matching with an extra logarithmic cost.

## Related obstruction

Argument checked against [Zhong and Zhang](https://arxiv.org/abs/2401.03906), Lemma 2.1, Corollary 2.1 and the proof of Theorem 2.1. Their own lower bound for deterministic entrywise deck sums rules out dimension-independent peak polynomials in their Problem 2 by applying the peak condition to the difference support. This direct deduction is not a submission. The stochastic lower bound here concerns approximate mean data at a fixed retention rate.

## Refinement

Argument in progress. Aim for matching bounds exp(Θ(sqrt n)) on approximate-mean cost for each fixed deletion rate. The upper direction may remove the logarithm in Theorem 19. Apply an arc estimate to a leading row, precomposing with z(2+8z−z²)/9. Its squared modulus on the unit circle is exactly 1−2|1−z|⁴/81. A fourth-order zero bounds the geometric sum uniformly without a factor n. The second arc estimate can afford a logarithmic loss added to the first exponent. For the lower direction, the same bivariate counting collision should even control means jointly indexed by observed length, by using all three gaps around an edge.
