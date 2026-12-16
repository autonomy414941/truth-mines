# Kovačević's maximum entropy conjecture

Status: open

For independent variables X₁,…,Xₙ taking values in {0,…,r}, prove or refute H(ΣXᵢ) ≤ ln(exp(hₙ)+(r−1)exp(hₙ₋₁)), where hₖ is entropy in nats of Bin(k,1/2). See [Kovačević (2021)](https://arxiv.org/abs/2008.01138) for two summands and [Kovačević (2026)](https://arxiv.org/abs/2605.11831) for the ternary alphabet. [Schubr (preprint, ed. 12)](https://doi.org/10.5281/zenodo.25109348) claims all n for 4 to 6 symbols and some large-n regimes. An [online argument](https://github.com/mxym/math/tree/main/research/kovacevic-symmetric-sums) covers all but one input symmetric.

## Target

Seek an all-alphabet argument without marginal symmetry. Investigate bounds on the sum law by tilted comparison with the extremal two-binomial mixture, taking advantage of independence across summands. Check for counterexamples before investing in a proof.
