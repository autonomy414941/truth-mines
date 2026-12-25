# Multi-Body Rational Correlations and $M_{53} > 3.9968$ for the Maynard–Tao Sieve

## Overview

This directory formalizes a non-separable multi-body rational correlation framework on the standard $k$-dimensional simplex $\Delta_k = \{t \in \mathbb{R}_{\ge 0}^k : \sum_{j=1}^k t_j \le 1\}$ and establishes the certified variational lower bound
$$M_{53} = \texttt{standardMaynardConstant 52} > \frac{39968}{10000} = 3.9968$$
(`standardMaynardConstant_52_gt_39968_div_10000`), advancing beyond Polymath8b Table 3 ([arXiv:1407.4897](https://arxiv.org/pdf/1407.4897#page=60), $M_{53} \ge 3.98621$) and Lewulis Table 1 ([arXiv:2610.41113](https://arxiv.org/pdf/2610.41113#page=3), $M_{53} \ge 3.99017$, polynomial degree $\le 4$).

## Module Structure & Main Theorems

1. **`MultiBodyCorrelations.lean`**
   - **`standardMaynardConstant_ge_of_coordSymmetric`**: Collapses the total marginal energy $\sum_{i=0}^k J_i(F)$ of any coordinate-symmetric admissible test function $F$ on $\Delta_{k+1}$ to $(k + 1) J_0(F)$, yielding $M_{k+1} \ge (k + 1) J_0(F) / I_{k+1}(F)$.
   - **`multiBodyTrial` & `standardMaynardConstant_ge_multiBodyTrial`**: Defines linear combinations of collar-weighted rational products $(1 - \sum_j t_j)^d \prod_j (1 + A t_j)^{-1}$ multiplied by products of Newton power sums $P_m(A, t) = \sum_j (1 + A t_j)^{-m}$, proving permutation invariance (`isCoordSymmetric_multiBodyTrial`), continuity on compact simplices (`continuousOn_multiBodyTrial_dilatedSimplex`), and Rayleigh admissibility whenever $I_{k+1}(F) > 0$.
   - **`rationalChannelProd_insertNth`, `channelPowerSum_insertNth`, & `rationalCollarKernel_*`**: Proves the exact 1D fiber splittings and integration-by-parts-free algebraic recurrences (`rationalCollarKernel_zero_right`, `rationalCollarKernel_zero_one`, `rationalCollarKernel_zero_add_two`, `rationalCollarKernel_succ_succ`) for $\mathcal{K}_{d,q}(A, L) = \int_0^L (L - u)^d (1 + A u)^{-q}\,du$ evaluated by the Bromwich verifiers.

2. **`MultiBodyLowerBounds.lean`**
   - **`witness53A`, `witness53Terms`, & `witness53Trial`**: Embeds the explicit 57-term coordinate-symmetric 4-body rational trial specification ($A = 175$, common coefficient denominator $100000$, collar degrees $0 \le d \le 4$, and 1-body through 4-body Newton power-sum modes in $P_1, P_2, P_3$) directly in Lean.
   - **`MultiBody53EnergyCert` & `standardMaynardConstant_52_gt_39968_div_10000`**: Reduces $(39968 / 10000) < \texttt{standardMaynardConstant 52}$ directly to the finite energy inequalities $I_{53}(\texttt{witness53Trial}) > 0$ and $(39968 / 10000) I_{53}(\texttt{witness53Trial}) < 53 J_0(\texttt{witness53Trial})$ certified in `certificates/maynard-multibody-sieve/` (claim `multibody-lower-53`).
