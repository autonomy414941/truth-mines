# Katz–Tao Arithmetic Kakeya Conjecture (`TruthMines.ArithmeticKakeyaConjecture`)

Pure-kernel Lean 4 formalization of the **Katz–Tao Arithmetic Kakeya Conjecture**, unconditional finite-slope sum-difference projection bounds, rational-complexity and digit-splitting lower-bound barriers, and a constructive non-weakening reduction to full $(d+1)$-dimensional discrete Kakeya volume bounds over $\mathbb{Q}$.

## Main Theorems

All headline results are registered in `#frontier` via `TruthMines/ArithmeticKakeyaConjecture/Questions.lean`:

- `admitsSlopeExponent_two_slopes`: any two distinct rational slopes $\{t_1, t_2\}$ satisfy $\kappa(\{t_1, t_2\}) \le 2$ (`two_slope_product_bound`).
- `admitsSlopeExponent_three_slopes` & `katz_tao_three_slope_card_bound`: for every arithmetic Kakeya graph $G \subset \mathbb{Q}^2$,
  $$|G|^6 \le |\pi_2(G)|^4 \cdot |\pi_0(G)|^4 \cdot |\pi_1(G)|^3,$$
  establishing $\kappa(\{0, 1, 2\}) \le 11/6$.
- `admitsSlopeExponent_four_slopes` & `katz_tao_four_slope_card_bound`: for every arithmetic Kakeya graph $G \subset \mathbb{Q}^2$,
  $$|G|^4 \le |\pi_6(G)|^2 \cdot |\pi_2(G)| \cdot |\pi_3(G)|^2 \cdot |\pi_0(G)|^2,$$
  establishing $\kappa(\{0, 2, 3, 6\}) \le 7/4$ and, by affine reflection $t \mapsto 6 - t$, $\kappa(\{0, 3, 4, 6\}) \le 7/4$.
- `finite_slope_digit_splitting_barrier` & `no_finite_slope_exponent_one`: for every finite slope set $T \subset \mathbb{Q}$ with $|T| \ge 2$, $\kappa(T) \ge |T| / (|T| - 1)$, and no finite $T$ achieves exponent $1$.
- `slopeProj_coprime_injOn_square` & `slopeProj_injective_of_not_mem_ratio_set`: Tao's coprime-grid injectivity ($\pi_{a/b}$ is injective on $\{0, \dots, \max(|a|, b) - 1\}^2$) and difference-quotient rational complexity separation criteria.
- `katz_tao_implies_full_discrete_kakeya_dim`: assuming `KatzTaoArithmeticKakeyaConjecture`, for every dimension $d \in \mathbb{N}$ and $\delta > 0$, discrete $(d+1)$-dimensional Kakeya line families covering $N^d$ directions across $N$ $T$-separated slices satisfy $|E| \ge c \cdot N^{d + 1 - \delta}$.

## Module Inventory

- `Defs.lean`: Core definitions (`slopeProj`, `inftyProj`, `IsArithmeticKakeyaGraph`, `AdmitsSlopeExponent`, `KatzTaoArithmeticKakeyaConjecture`), two-slope bound, monotonicity, and affine invariance (`admitsSlopeExponent_affine`).
- `ThreeAndFourSlopeBounds.lean`: Elementary Cauchy–Schwarz and 3-factor Hölder fiber inequalities (`card_fiber_pairs_ge`, `card_fiber_two_step_ge`) plus the Katz–Tao 6-vertex/7-edge proof of $\kappa(\{0, 1, 2\}) \le 11/6$ and 4-vertex/4-edge proof of $\kappa(\{0, 3, 4, 6\}) \le 7/4$.
- `RationalComplexityBarriers.lean`: Base-$B$ digit-splitting lower bound $\kappa(T) \ge |T|/(|T|-1)$, singleton impossibility, coprime square injectivity, and difference-quotient separation.
- `HighDimKakeyaReduction.lean`: Vandermonde polynomial root-avoidance linear embedding (`linear_embedding_injective_on_finset`), dimension-free slice bottleneck (`high_dim_kakeya_direction_slice_bound`), and full discrete $(d+1)$-dimensional Kakeya volume reduction.
- `Questions.lean`: Settled theorems and open frontier questions registered with `@[open_question]`.

## References

- N. H. Katz and T. Tao, *Bounds on arithmetic projections, and applications to the Kakeya conjecture*, *Math. Res. Lett.* **6** (1999), 625–630.
- T. Tao, *Sum-difference exponents for boundedly many slopes, and rational complexity* (`arXiv:2511.15135`).
- X. Hu, *Lower bounds for value sets over prime fields: incidences, expansion, and arithmetic projections* (`arXiv:2609.05652`, Proposition 2.8).
- Epoch AI, *Arithmetic Kakeya Conjecture notes* (`https://epoch.ai/files/open-problems/arithmetic-kakeya.pdf`).

## Verification

```bash
lake build TruthMines.ArithmeticKakeyaConjecture.Questions
python3 tools/verify_lean.py --compiled --jobs 2 --timeout 900 --json TruthMines/ArithmeticKakeyaConjecture/*.lean
python3 -E -B tools/check_submission.py --diff main --check-frontier
```
