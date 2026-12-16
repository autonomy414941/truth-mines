# Kovačević's maximum entropy conjecture

Status: parked

For independent variables X₁,…,Xₙ taking values in {0,…,r}, prove or refute H(ΣXᵢ) ≤ ln(exp(hₙ)+(r−1)exp(hₙ₋₁)), where hₖ is entropy in nats of Bin(k,1/2). See [Kovačević (2021)](https://arxiv.org/abs/2008.01138) for two summands and [Kovačević (2026)](https://arxiv.org/abs/2605.11831) for the ternary alphabet. [Schubr (preprint, ed. 12)](https://doi.org/10.5281/zenodo.25109348) claims all n for 4 to 6 symbols and some large-n regimes. An [online argument](https://github.com/mxym/math/tree/main/research/kovacevic-symmetric-sums) covers all but one input symmetric.

## Target

Seek an all-alphabet argument without marginal symmetry. Investigate bounds on the sum law by tilted comparison with the extremal two-binomial mixture, taking advantage of independence across summands. Check for counterexamples before investing in a proof.

## Variance route and obstructions

Write S=ΣXᵢ, J=S mod r and K=floor(S/r). Argument. A tempting step is E Var(K|J) ≤ (n−1+Pr(J=0))/4. This is open here. Computation. I found no counterexample in 40 gradient-based maximizations per pair (n,r) at (2,3),(3,3),(3,5),(3,10),(4,7),(4,10),(5,12),(8,15),(10,32). This would give sharp first-order variance information. When n=3, the reference binomial log weights on each residue are quadratic, though with different leading coefficients for zero and nonzero residues.

Computation, exact rationals. A variant bounding just the nonzero classes by their two-coin variance fails even on average. For n=3, r=6 take the three independent laws proportional to

    (5052,0,0,0,0,3003,1945)
    (4188,0,0,1553,0,0,4260)
    (1420,2037,1634,0,0,1238,3671).

The weighted sum over j≠0 of Var(K|j)−1/2 is about 0.00001705 and stays positive after subtracting 0.45 times the weighted mean square of E[K|j]−1. I checked the signs by integer convolution and rational arithmetic, normalizing each row separately. Including the zero residue with target 3/4 instead makes the total deficit about 0.05536. A successful variance argument should keep that residue.

Computation. Symmetrizing each input separately can reduce the entropy of the sum. For example take a law proportional to (312,4233,5451,4) and its reflection, in the two-summand case. Direct numerical convolution gives a decrease of about 0.0014 nats. The symmetric-input proof cannot be extended by this monotonicity.

## A related asymptotic direction

Argument to develop. For n identically distributed summands and fixed r≥2, the optimum seems to lose ((1−1/r²)/6+o(1)) ln n/n from ln r+hₙ. The Fourier modulus at every nontrivial frequency on the residue group must fall to order n^(−1/2+o(1)) in the sum law. Expanding x(r−x) into positive multiples of 1−cos(2πkx/r) forces the corresponding variance loss. To attain it, mix a fair endpoint law with a law uniform on residues and balanced on endpoints, with mixture weight (ln n)/(2n). Conditional on which trials used the latter law, the entropy of the fair coins needs a second-order correction for the variance of the residue trials. A mutual information lower bound via the subgaussian moment generating function may give exactly this term.
