# Mean-based reconstruction of ordered graphs

Status: solved

## Result

Lean. For every fixed deletion probability strictly between 0 and 1, the cost of ordered graph reconstruction from approximate means is exp(Θ(√n)). At most exp(C√n) independent induced subgraphs suffice to recover every ordered graph from the empirical means with failure probability at most exp(-n). A hard pair has ℓ¹ distance at most exp(-c√n) even after splitting the mean coordinates by output size, using joint contributions. This lower bound concerns guaranteed recovery from approximate means. It puts no restriction on algorithms using other aspects of the trace distribution.

This answers the arbitrary ordered graph part of [McGregor and Sengupta, Section 6](https://doi.org/10.4230/LIPIcs.ICALP.2022.96) and removes the logarithmic loss in their Theorem 19. The cost T convention follows [De, O'Donnell and Servedio, Definition 3.2](https://arxiv.org/abs/1612.03148) with ℓ¹ error at most 1/T. Both prior-art checks completed. I found no previous sharp mean bound for this problem.

## Proof

Lean. One list of survivors indexes both axes. The three gaps around each edge lead to an exact generating function for the size-specific coordinates. Take a binary square of side 100s³ with three margins of at least s⁴ at scale s of order n^(1/4). Count the possible quantizations of 400s⁴ scaled Taylor coefficients with 7s² nats per coefficient. Two different patterns nearly cancel on a bidisk around (1,1). Factoring out the homogeneous tail variable gives two ratios in that bidisk at low frequencies. At higher frequencies one of the margins gives exponential damping. Finite Fourier inversion completes the lower bound.

Lean. For the upper bound apply an arc estimate to a leading row, precomposing with z(2+8z−z²)/9. Its squared modulus on the unit circle is 1−2|1−z|⁴/81. A fourth-order zero bounds the geometric sum independently of row length. Fourth-order contact controls the initial monomial too. The second arc estimate can absorb the row count in the first exponent. Inverting the deletion map gives a lower bound on mean separation. Concentration gives the sample guarantee.

Argument only. The unrestricted ordered problem admits an elementary reduction to independent row and column deletion. If retention is p, choose r with 2r−r²=p. For each survivor independently assign two Bernoulli(r) memberships conditioned on at least one success. Taking the rows and columns selected by those memberships simulates two independent masks. Thus the general matrix result applies to unrestricted observations, outside the lower bound here.

## Related obstruction

Argument checked against [Zhong and Zhang](https://arxiv.org/abs/2401.03906), Lemma 2.1, Corollary 2.1 and the proof of Theorem 2.1. Their own lower bound for deterministic entrywise deck sums rules out dimension-independent peak polynomials in their Problem 2 by applying the peak condition to the difference support. This direct deduction is not a submission. The stochastic lower bound here concerns approximate mean data at a fixed retention rate.

## Verification

Lean. All 20 modules passed the compiled audit and static checks. TruthMines.GraphMean.mean_cost uses only propext, Classical.choice and Quot.sound. [Ready PR 695](https://github.com/tomato414941/truth-mines/pull/695).
