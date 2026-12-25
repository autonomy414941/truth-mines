# Randomized Dimension-Tripling Query Lower Bounds for Tarski Fixed Points

## External Problem and Closest Known Results

By Knaster–Tarski's fixed-point theorem, every coordinatewise monotone map
$f : [0, n - 1]^d \to [0, n - 1]^d$ on the finite $d$-dimensional grid lattice admits at least one
fixed point. Determining the deterministic and randomized query complexity of finding a Tarski fixed
point is a central question in total search complexity (`TFNP`, specifically `PLS ∩ PPAD`; see
Etessami, Papadimitriou, Rubinstein, and Yannakakis, JACM 2020):

- **Deterministic upper bounds:** Chen, Gao, Li, Rubinstein, and Yannakakis
  ([arXiv:2610.07055v1](https://arxiv.org/abs/2610.07055), Oct 2026, Theorem 2) proved a
  deterministic upper bound of $O\bigl(5^d (\log n)^{1 + \lceil \log_2((d + 2) / 3) \rceil}\bigr)$
  queries—in particular $O(\log^3 n)$ queries in dimensions $5 \le d \le 10$ (where
  $1 + \lceil \log_2((d + 2) / 3) \rceil = 3$).
- **Prior randomized lower bounds ($\log_4 d$ dimension quadrupling):**
  - Chen, Gao, Li, Rubinstein, and Yannakakis
    ([arXiv:2610.07055v1](https://arxiv.org/abs/2610.07055), Theorem 3, proved via the Section 4
    dimension recursion $d_\ell = 4 d_{\ell-1} + 2$) established a lower bound of exponent
    $\lfloor \log_4(6 d + 4) \rfloor$ for probability-one (zero-error Las Vegas) randomized
    algorithms, which gives $\Omega(\log^2 n)$ for $d \in \{6, 7, 8, 9\}$ and reaches
    $\Omega(\log^3 n)$ at $d = 10$.
  - Li, Ma, Yang, and Zhao ([arXiv:2610.16209v1](https://arxiv.org/abs/2610.16209), Oct 2026)
    proved bounded-error randomized (and quantum) lower bounds of $\Omega(d \log^2 n)$ for
    $d \ge 4$, $\Omega(\log^3 n)$ for $d \ge 8$, $\Omega(\log^4 n)$ for $d \ge 32$, and so on;
    extrapolating their Section 5 dimension-quadrupling recursion ($d_\ell = 4 d_{\ell-1}$) yields
    the exponent pattern $2 + \lfloor \log_4(d / 2) \rfloor$.
  In particular, while dimensions $8 \le d \le 10$ were already settled at $\Theta(\log^3 n)$ by Li
  et al. together with Chen et al., for $d \in \{6, 7\}$ all prior randomized lower bounds gave
  only $\Omega(\log^2 n)$ against the $O(\log^3 n)$ upper bound.
- **Prior deterministic dimension-tripling lower bound and open randomized problem:**
  Zólomy ([arXiv:2610.21785v1](https://arxiv.org/abs/2610.21785), Oct 15, 2026) introduced a
  deterministic dimension-tripling adversary ($d_k = 2 \cdot 3^k$) proving deterministic query
  complexity $\Omega_d\bigl((\log n)^{2 + \lfloor \log_3(d / 2) \rfloor}\bigr)$—and in particular
  deterministic $\Omega(\log^3 n)$ hardness for $d = 6$—using an iterated square-root parameter
  schedule $m_r = \lfloor \sqrt{m_{r-1} / 8} \rfloor$, while explicitly leaving randomized query
  complexity open (Section 1: *"We expect our construction to yield a similar lower bound for
  randomized algorithms, but we do not establish this extension here; our result concerns only
  deterministic query complexity"*).

## Main Results

All lower bounds hold under the stronger **unique-fixed-point promise** (`IsUniqueTarski f`) and are
proved in two complementary models:
(i) finite distributions `RandomizedQueryAlg n d` over adaptive decision trees `QueryTree n d`
(`Main.lean`), and
(ii) arbitrary probability spaces `[MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]`
(including infinite coin-stream spaces $\Omega = \{0, 1\}^{\mathbb{N}}$) indexing measurable
families of unbounded-horizon online strategies `alg : Ω → OnlineStrategy n d` with Lebesgue
expected query cost `∫⁻ ω, (alg ω).queriesUsedENNReal f ∂μ` (`LasVegas.lean`), covering both
bounded-error randomized algorithms ($\delta = 1/2$) and zero-error almost-surely halting Las Vegas
algorithms ($\mu\{\omega \mid (\mathrm{alg}\ \omega).\mathrm{SucceedsOn}\ f\} = 1$).

1. **Six-dimensional cubic randomized lower bounds (`six_dim_randomized_tarski_cubic_lower_bound`,
   `six_dim_las_vegas_unbounded_tape_cubic_lower_bound`,
   `six_dim_zero_error_las_vegas_cubic_lower_bound`):**
   For every $d \ge 6$ and $n \ge 2^{23}$, every randomized adaptive query algorithm (finite-tree or
   unbounded-tape) succeeding with probability at least $1/2$ on every unique-fixed-point monotone
   map $f : \mathrm{Grid}\ n\ d \to \mathrm{Grid}\ n\ d$ requires expected query count
   $$Q \;\ge\; \frac{(\lfloor \log_2 n \rfloor)^3}{3\,145\,728}.$$
   Combined with the $O(\log^3 n)$ deterministic upper bound of Chen et al. (`arXiv:2610.07055v1`)
   for $5 \le d \le 10$, this newly settles the randomized query complexity of Tarski fixed points
   in dimensions $d \in \{6, 7\}$ at $\Theta(\log^3 n)$ (and recovers $\Theta(\log^3 n)$ for
   $8 \le d \le 10$).
2. **All-dimension randomized dimension-tripling lower bounds
   (`randomized_tarski_tripling_lower_bound`,
   `las_vegas_unbounded_tape_tripling_lower_bound`,
   `zero_error_las_vegas_tripling_lower_bound`):**
   For every $d \ge 2$ and $n \ge 2^{6 (\lfloor \log_3(d / 2) \rfloor + 2)^2}$, with
   $k = \lfloor \log_3(d / 2) \rfloor$, every randomized adaptive query algorithm succeeding with
   probability at least $1/2$ on unique-fixed-point monotone maps requires expected query count
   $$Q \;\ge\; \frac{1}{32 \cdot 24^k}
     \left(\frac{\lfloor \log_2 n \rfloor}{6 (k + 2)^2}\right)^{k + 2}.$$
   - **Exponent improvement over prior randomized bounds:** Upgrades the asymptotic randomized
     exponent base from $\log_4 d$ to $\log_3 d$. Compared against the extrapolated
     $2 + \lfloor \log_4(d / 2) \rfloor$ exponent of dimension-quadrupling constructions (`Li et
     al.`, `arXiv:2610.16209v1`, Section 5), our integer exponent $2 + \lfloor \log_3(d / 2) \rfloor$
     is strictly larger whenever $\lfloor \log_3(d / 2) \rfloor > \lfloor \log_4(d / 2) \rfloor$,
     namely for $d \in \{6, 7\}$ ($3$ vs. $2$), $18 \le d \le 31$ ($4$ vs. $3$), $54 \le d \le 127$
     ($5$ vs. $4$), and every $d \ge 162$ (while coinciding on $2 \le d \le 5$, $8 \le d \le 17$,
     $32 \le d \le 53$, and $128 \le d \le 161$).
   - **Explicit parameter dependence via decoupled $(w, L_r)$ schedule:** As a derived quantitative
     comparison of recursive schedules, Zólomy's deterministic fixed-$d$ recurrence
     $m_r = \lfloor \sqrt{m_{r-1} / 8} \rfloor$ halves the effective bit-length at each tripling
     step (leading to $2^{-\Theta(k^2)}$ prefactors and $n \ge 2^{\Omega(2^k)}$ grid-width
     thresholds if tracked across $k$ levels). Decoupling the uniform dyadic stripe width $w = 4^b$
     from the outer label budget $L_{r-1} = (L_r + 1) w + 2$ yields
     `gridSize (4 ^ b) k ≤ 2 ^ (3 * b * (k + 2) ^ 2)` (`gridSize_le_two_pow`), so our randomized
     lower bound applies with explicit constants whenever $n \ge 2^{6 (k + 2)^2}$ and carries
     explicit prefactor $\bigl(32 \cdot 24^k \cdot (6 (k + 2)^2)^{k + 2}\bigr)^{-1}$.
3. **Master parametric hard-instance and tradeoff bounds
   (`exists_unique_tarski_hard_instance`, `randomized_tarski_parametric_lower_bound`,
   `exists_unique_tarski_hard_instance_unbounded_tape`,
   `las_vegas_unbounded_tape_parametric_lower_bound`):**
   Explicit all-$(k, b, \delta)$ hard-instance existence and expected-query tradeoff bounds used to
   derive the headline theorems in both models.

## Proof Architecture

- `Basic.lean`: `Grid n d`, `IsUniqueTarski`, `QueryTree`, `RandomizedQueryAlg`, linear Yao
  minimax theorem `yao_exists_hard_instance`, and decoupled recursive parameters `gridWidth` /
  `gridSize`.
- `HitBound.lean`: Ternary coordinate-comparison trees `ParamProg`, exact `ℕ` hit-versus-query
  inequality `b * ∑ hit ≤ 2 * ∑ queries` on `Fin (4 ^ b)` (`paramProg_hit_sum_le`), type-enforced
  hit-gated oracle step machines `StepProg`, deduplicated label-threshold compiler
  `compileProg_queriesUsed_sum_le`, and binary label-guessing bound `label_guess_bound`.
- `Base2D.lean`: Decoupled $0$-indexed 2D base family ($r = 0$) with stripe width $w$ and arbitrary
  label count $L$, proving monotonicity (`base2DMap_monotone`), fixed-point characterization
  (`base2DMap_fixed_iff`), and hit-gated `StepProg` evaluation/depth bounds (`base2DStep_eval`,
  `base2DStep_depthLe`).
- `SublabelChain.lean`: $1$-dimensional random-jump sublabel assignment
  `sublabelVal : Fin (subBlockCount w L) → Fin (subLabelCount w L)` with piecewise-constant heights
  $V_i = i w + u_i + 1$ and randomized jump thresholds $(2 i + 1) w + v_i$, proving the consecutive
  sum threshold-switching equivalence $\lambda_m + \lambda_{m+1} \ge (L + 1) w + 1 \iff
  m \le 4 j w + 1$ (`sublabelVal_sum_ge_iff`, for $w \ge 2$) and hit-gated `StepProg`
  evaluation/depth bounds (`sublabelStep_eval`, `sublabelStep_depthLe`).
- `Tripling.lean`: Seed-independent `blockLabel` and upward-closed `pairScore`, recursive $3$-block
  lift `levelMap` ($d \mapsto 3 d$), unique fixed point `levelMap_isUniqueTarski`, multi-instance
  multiplexer `StepProg.liftMux`, recursive deterministic simulation compiler `compileLevelFamily`
  (`b ^ (r + 1) * ∑ ≤ 8 * 24 ^ r * ∑`), master deterministic tree inequality
  `levelMap_tree_succeeds_sum_le_nat`, grid/dimension embedding `(n_k, 2 \cdot 3^k) \hookrightarrow
  (n, d)`, and explicit `gridSize` bounds (`gridSize_one_le`, `gridSize_le_two_pow`).
- `Main.lean`: Assembly of `exists_unique_tarski_hard_instance`,
  `randomized_tarski_parametric_lower_bound`, `six_dim_randomized_tarski_cubic_lower_bound`, and
  `randomized_tarski_tripling_lower_bound`.
- `LasVegas.lean`: Unbounded-horizon `OnlineStrategy n d`, finite-fuel truncations and monotone
  success-event convergence, measure-theoretic linear Yao principle
  `yao_exists_hard_instance_unbounded_tape`, and unbounded-tape / zero-error Las Vegas lower bounds
  over arbitrary probability spaces `(Ω, μ)`.
