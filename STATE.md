# Krzyż $n = 8$ Exact Bound (`wip/krzyz-eighth-exact`)

## Goal
Prove `TruthMines.KrzyzUniformBound.KrzyzEighthCoefficientConjecture` in Lean 4 (v4.35.0):
for every holomorphic non-vanishing $f : \mathbb{D} \to \mathbb{D}$,
`‖iteratedDeriv 8 f 0 / (Nat.factorial 8 : ℂ)‖ ≤ 2 / Real.exp 1`.

## Key Mathematical & Architectural Simplifications Discovered
1. **No Small-Mass ($t < 8/7$) or 2D Bidisk Certificates Needed**:
   - By `CaratheodoryToeplitz.lean` on `main`, every $f \in \mathcal{B}_*$ is dominated at index $8$ by an $\le 8$-atom singular inner function; finite-dimensional compactness on $[0, 8]^8 \times \mathbb{T}^8$ yields a global extremizer directly without Montel/Hurwitz/weak-* measure theory.
   - If the extremizer has $N = 8$ distinct atoms, simple-root Lei–Zhang entropy (Xie `arXiv:2611.00397v1` Lemma 3.1, Corollary 3.2, Lemma B.1) gives $|a_8| \le 2/e$.
   - If $1 \le N \le 7$, stationary phase (Xie Lemmas 2.2, 2.3) gives $\lambda_j \ge 1/8$ and $t \ge 8/N$.
   - Setting dyadic $T_{\max} = 7/2 = 3.5$ immediately eliminates $N = 1$ ($t \ge 8$) and $N = 2$ ($t \ge 4$).
   - For $t \ge 7/2 = 3.5$: 1D polynomial completion (Xie Section 5.2 eq. (19), identical 1D Parseval lemma as `B_2`) gives `< 0.7339 < 147/200` on $[3.5, 7.05]$ (`scalar_table.txt`), and $B_0(7.05) = 0.73444697 < 147/200$ + monotonicity (Lemma 5.2) covers $[7.05, \infty)$.
2. **Decoupled Real/Imaginary Degree-4 Laurent SOS**:
   - Using $4\sum_r (\operatorname{Re} Z_{+,r}(\alpha))^2 + 4\sum_r (\operatorname{Im} Z_{-,r}(\alpha))^2 \ge 0$ decouples the $2m \times 2m$ Hermitian block into two $m \times m$ real PSD matrices $(P_+, P_-)$ ($m = \binom{N+3}{4}$) with zero relaxation loss and $4\times$ smaller factors.

## Certified Numerical & Certificate Status (`/tmp/krzyz_n8/`, $\beta = 147/200 = 0.735$, $T_{\max} = 3.5$)
Bugs fixed in earlier prototypes:
- Fixed reversed bit-elimination order in `bound_q` (`0..N-1` + 3-order minimum).
- Fixed `b2_table.txt` headerless reader (loaded all 389 cells `[0.12, 4.0]`, tail `B_2(4.0) = 0.95108249`).
- Replaced Netlib BLAS calls with AVX2 SIMD row-major `syrk` + 4-row register-blocked `gemm`, linked directly against system Fortran `liblbfgsb.so.0` (`setulb_`), and added rank-capped fast pass + two-pass lazy slab vertex evaluation (`subdiv_turbo.cpp`).

Saved quantized ($2^{-24}$ `int32_t`) SOS factor certificates and dyadic bisection trees:
- **`N = 3`**: **DONE** — `splits=219`, `sos_certs=341`, `empty=17`, `tail=44`, `interp=159`, `max_ub=0.619290` (`0.31s`). Saved: `tree_N3.txt`, `sos_N3.bin`.
- **`N = 4`**: **DONE** — `splits=1066`, `sos_certs=2457`, `empty=11`, `tail=175`, `interp=881`, `max_ub=0.718748` (`7.68s`). Saved: `tree_N4.txt`, `sos_N4.bin`.
- **`N = 5`**: **DONE** — `splits=4105`, `sos_certs=14148`, `empty=1`, `tail=666`, `interp=3439`, `max_ub=0.734897` (`239.73s`). Saved: `tree_N5.txt`, `sos_N5.bin`.
- **`N = 6`**: **RUNNING** in background (`PID 1341064`: `OMP_NUM_THREADS=8 /tmp/krzyz_n8/subdiv_turbo 6 6`, at `splits=559, cache=5923, sos=3249, interp=306(p1=36), t=103.90s`; writes `tree_N6.txt` & `sos_N6.bin` on completion).
- **`N = 7`**: Ready to launch via `OMP_NUM_THREADS=8 /tmp/krzyz_n8/subdiv_turbo 7 7` as soon as `N = 6` completes (`test_turbo` verified `N7_hard = 0.71499 < 0.735` in `907ms`, `N7_conc = 0.73038 < 0.735`).

## Formalization & Certificate Strategy Decision
- Because $N \in \{5, 6, 7\}$ involves tens of thousands of $m \times r$ ($m \le 210$) integer matrix factors (`> 10^8` integer MACs for $N = 6, 7$), direct Lean 4 kernel reduction of all $N \in \{6, 7\}$ matrices would exceed Lean kernel timeouts, whereas $N = 3, 4$ + 1D tables (`B_2`, `B_scalar`) are small enough for direct Lean kernel verification or a unified independent exact-rational verifier (`experiments/krzyz-eighth-exact/`) paired with full Lean 4 formalization of the analytic reduction (`N = 8` Lei–Zhang entropy, KKT $\lambda_j \ge 1/8$ & $t \ge 8/N$, Laurent SOS soundness Lemma 4.1, 1D completion Lemma 5.1/5.2, and box interpolation Lemma 6.1) in `TruthMines/KrzyzEighthExact/`.
- Note: check `check-lean-claim` and `tools/check_submission.py --diff main` requirements in `tools/` before choosing between chunked Lean kernel shards (`decide +kernel` over compiled `Array Int` / polynomial identity) vs. external certificate archive, because `#frontier` (`TruthMines/Frontier.lean`) marks `TruthMines.KrzyzUniformBound.KrzyzEighthCoefficientConjecture` as `settled` only when a Lean theorem of that exact type compiles under standard axioms `[propext, Classical.choice, Quot.sound]`!

## Next Steps
1. Check `PID 1341064` (`N = 6`) completion (`tree_N6.txt`, `sos_N6.bin`), then launch `subdiv_turbo 7 7` in background.
2. While `N = 7` runs, inspect `tools/check_submission.py` & `TruthMines/HypercubeC6Turan/` / `AlpernRendezvous/` shard patterns to see if compiled `decide +kernel` shards in Lean 4 can verify the integer certificates directly inside the Lean 4 kernel (yielding an unconditional 3-axiom Lean theorem settling `#frontier`!), and implement the analytic modules in `TruthMines/KrzyzEighthExact/`.


## Checkpoint: SimpleRootEntropy.lean Complete & N=6 Certified
- **`TruthMines/KrzyzEighthExact/SimpleRootEntropy.lean`** (2,845 lines, 42 theorems, 0 warnings, standard 3 axioms `[propext, Classical.choice, Quot.sound]`, verified via `check-lean-claim --compiled`):
  - Complete formal proof of `simple_root_entropy_eight_le_two_div_e`, `jensen_part_ge`, `remainder_part_eight_ge`, `qFun_ne_zero_closedBall`, `norm_rFun_le_norm_closedBall`, `trunc_l2_mul_contraction`, `sNorm8_mul_contraction`, `taylorCoeff_bFun_sq_general`, and `bFun_norm_sq_integral_eq_taylorCoeff`.
- **SOS Certificates (`/tmp/krzyz_n8/`)**:
  - `N = 3, 4, 5, 6` complete (`N = 6`: `39,572` splits, `147,496` SOS certificates, `max_ub = 0.73499999 < 0.735`).
  - `N = 7` streaming solver (`PID 1491493`, `/tmp/krzyz_n8/subdiv_n7 7 7`) actively running and streaming to `/tmp/krzyz_n8/sos_N7.bin`.


## Checkpoint: ExtremizerExistence.lean Complete & Verified
- **`TruthMines/KrzyzEighthExact/ExtremizerExistence.lean`** (1,505 lines, 20 theorems, 0 warnings, standard 3 axioms `[propext, Classical.choice, Quot.sound]`, verified via `check-lean-claim --compiled`):
  - Elementary rational bounds `163 / 60 ≤ e ≤ 45360 / 16687`, `7357 / 10000 < 2 / e`, and `√(bL2Sq 0 8 8) < 2 / e`.
  - Extremal function `extremalEight` attaining `taylorCoeff extremalEight 8 = 2 / e`.
  - Compactness on `[0, 8]^8 × 𝕋^8`, domination of all bounded nonvanishing holomorphic functions via `exists_holomorphic_neg_log` and `exists_atomic_dominating_coeff`, coalescence into `AtomicConfig` (`1 ≤ N ≤ 8`), and KKT first-variation positivity and complementary slackness (`exists_extremal_atomicConfig_or_proved`).
