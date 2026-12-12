# Gauss's Circle Problem and Dirichlet's Divisor Problem: Cubic-Cone Rigidity, Small-Cap Dominance, and Recurrence Parity Bridges

Pure-kernel Lean 4 formalization of structural barriers, exponent-pair dominance theorems,
quotient-summation and dyadic-inversion identities, and a new two-sided Tribonacci
Cayley–Hamilton reduction connecting **Gauss's Circle Problem** ($N_C(X) = \pi X + \Delta_C(X)$)
and **Dirichlet's Divisor Problem** ($N_H(X) = X \log X + (2\gamma - 1) X + \Delta_H(X)$).

## Main Contributions

1. **All-Depth & All-Degree Cubic-Cone Multi-Scale Rigidity (`CubicConeMultiscaleAndSaddleBarriers.lean`)**:
   - Directly answers the multiscale iteration and higher-degree rational test-space $V_d$
     questions of X. Hu (*Power Improvements: Maxima of Sine Sums, the Circle and Divisor Problems,
     and Point-to-Point Geodesic Counting on Translation Surfaces*, `arXiv:2612.02554v1`, §8 Step 6
     & §10):
     - For **every** multiscale depth $R \ge 1$ and **every** vanishing degree $\mathrm{deg} \ge 1$,
       any cubic-cone freezing schedule $a_0 = 0,\; a_{j+1} \le \min(1/6 + \frac{2}{3} a_j, 1/3)$
       and far–near strip recursion with $e_{R+1} \le 1/3$ obeys the closed-form ceiling
       $$e_1 \le \frac{6\,\mathrm{deg}^2 + 8\,\mathrm{deg} + 3}{9(\mathrm{deg}+1)^2} < \frac{2}{3}$$
       (`all_depth_all_degree_cubic_freeze_rigidity`).
     - At Hu's cubic cone ($\mathrm{deg} = 3$), **$e_1 \le 9/16$ for all $R \ge 1$**
       (`cubic_cone_all_depth_saving_le_nine_sixteenths`), already achieved at $R = 3$
       ($(0, 1/6, 5/18, 1/3)$), strictly lower at $R = 1$ ($11/24$) and $R = 2$ ($17/32$), and
       gaining identically zero for all $R \ge 4$ (`cubic_cone_depth_progression_sharp`,
       `cubicConeArbitraryDepthExceedsNineSixteenths_false`).
   - Proves global Farey-length optimization at $(D, d) = (0, a)$ (`huEighthBranchExponent_kink_and_D_bounds`)
     and the closed-form minimax saddle $\theta^*(e_1) = \frac{19 - e_1}{61 - 3 e_1}$ at
     $p^*(e_1) = \frac{40}{61 - 3 e_1}$ (`global_minimax_saddle_and_all_degree_floor`), yielding
     $\theta^*(9/16) = 295/949$ at $p^* = 640/949$ ($a(p^*) = 75/6643$) and a universal lower floor
     **$\theta^*(e_1) > 55/177 > 1/4$** across all $(R, \mathrm{deg})$.

2. **Small-Cap Decoupling Exponent Pairs & Sharp $d = 4$ Dominance Threshold (`SmallCapExponentPairsAndDominance.lean`)**:
   - Formalizes valid exponent-pair convexity, van der Corput $A$/$B$ preservation, $B$-process
     involutivity (`expPairB_involutive`), moment-curve corner interpolation (`wangLine_at_left_corner`,
     `wangLine_at_right_corner`), and X. Wang's strict two-coordinate dominance over Heath-Brown's
     Weyl-differencing pairs $(k_d, \ell_d) < (p_{d+1}, q_{d+1})$ for all $d \ge 4$
     (`arXiv:2611.41762v1`, Corollary 1.2; `wangSmallCapPair_strict_dominates_heathBrown`), together
     with the sharp $d = 3$ second-coordinate reversal (`wangSmallCapFormulaDominatesAtDegreeThree_false`)
     and extreme-vertex certification of $(k_*, \ell_*) = (89/2395, 4061/4790)$
     (`wangStarPair_extreme_vertex_certification`).

3. **Canonical Lattice Remainders, Symmetric Hyperbola Identity, and Non-Weakening Dyadic Inversion (`LatticeRemaindersAndHyperbola.lean`)**:
   - Defines `gaussCircleCount`, `gaussCircleError`, `dirichletDivisorSum`, `divisorMainTerm`
     (via `Real.eulerMascheroniConstant`), and `dirichletDivisorError`, proving floor invariance
     (`gaussCircleCount_eq_intFloor`), `dirichletDivisorSum_eq_hyperbolaFloorSum`, and Dirichlet's
     exact $\sqrt{N}$-hyperbola identity (`dirichlet_symmetric_hyperbola_identity`).
   - Proves B. Cloitre's quotient-summation identity (`cloitre_quotient_summation_identity`),
     odd-quotient hyperbola decomposition (`cloitre_odd_quotient_hyperbola_identity`), exact
     cancellation of $X \log X$ and $(2\gamma - 1)X$ leaving $\frac{3 \log 2}{4} X$
     (`cloitre_even_main_term_cancellation`, `cloitre_lucas_odd_main_term_cancellation`), and both
     downward circle and upward divisor dyadic inversion bounds (`arXiv:2607.20960v1`,
     Proposition 6.1; `circle_dyadic_difference_inversion_bound`,
     `divisor_upward_dyadic_inversion_bound`).

4. **Generalized Fibonacci–Lucas Congruences & Two-Sided Tribonacci Cayley–Hamilton Law (`FibonacciLucasParityEquivalence.lean`)**:
   - Proves Cloitre's generalized Fibonacci and Lucas congruences modulo $F_k^{(c)}$ and $L_k^{(c)}$
     for all $c \in \mathbb{Z}$ (`genFib_even_multiple_congruence`, `genFib_odd_multiple_congruence`,
     `genLucas_even_multiple_congruence`, `genLucas_odd_multiple_congruence`) and the exact
     periodic-profile bridges to $\sum_{q \le N} \chi_4(q) \lfloor N / q \rfloor$ and linear
     combinations of $\Delta_H(X / 2^j)$ (`arXiv:2607.20960v1`, Theorems 1.1 & 7.1).
   - **Advances Cloitre's §7 open problem** on Tribonacci ratio sums $\mathcal{T}(n) = \sum_{k=1}^n \{T_n / T_k\}$
     by establishing the universal two-sided step-$d$ Cayley–Hamilton identity
     $$T(k + d) = P_d\, T(k) - S_d\, T(k - d) + T(k - 2 d) \qquad (\forall k \in \mathbb{Z},\; d \in \mathbb{N})$$
     (`tribonacci_two_sided_step_identity`), its exact mod-$T_k$ reduction
     (`tribonacci_mod_divisor_reduction`), and the critical concentration threshold
     $\frac{n - k}{2} + \max\!\left(2k - n, \frac{n - 2k}{2}\right) < k \iff \frac{2}{5} n < k$
     (`tribonacci_phase_transition_two_fifths`).

## Primary References

- Xiyu Hu, *Power Improvements: Maxima of Sine Sums, the Circle and Divisor Problems, and Point-to-Point Geodesic Counting on Translation Surfaces*, `arXiv:2612.02554v1` (December 2026), https://arxiv.org/abs/2612.02554.
- Xiangyu Wang, *Small cap decoupling, exponential sums and lattice points*, `arXiv:2611.41762v1` (November 2026), https://arxiv.org/abs/2611.41762.
- Xi Cen, Zhipeng Gao, Yujie Zhang, and Zihao Zhang, *New bounds for the circle and divisor problems via decoupling*, `arXiv:2610.21730v1` (October 2026), https://arxiv.org/abs/2610.21730.
- Benoît Cloitre, *Fibonacci, Dirichlet, and Gauss in a single sum*, `arXiv:2607.20960v1` (July 2026), https://arxiv.org/abs/2607.20960.
