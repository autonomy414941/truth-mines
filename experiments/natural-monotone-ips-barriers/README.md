# Natural Proofs GGM Hybrid, Monotone Slice Circuit, and Functional-IPS Barrier Verifier

Exact finite-model and symbolic-polynomial companion verifier for:
- `TruthMines/PvsNPBarriers/NaturalProofsBarrier.lean`
- `TruthMines/PvsNPBarriers/MonotoneSliceBarrier.lean`
- `TruthMines/PvsNPBarriers/FunctionalIpsBarrier.lean`
- `TruthMines/PvsNPBarriers/NaturalMonotoneIpsQuestions.lean`

## Verified Checks

1. **`verify_ggm_hybrid_and_algebraic_hitting`**:
   - Verifies exact $(2^s)^{2^n}$ uniform Boolean truth-table fiber projection of depth-$n$ leaf seed tables on $(s + 1)$-bit seeds.
   - Simulates the $(2^n - 1)$-internal-node Goldreich-Goldwasser-Micali (GGM) tree hybrid telescope and confirms that every property $C$ useful against `ggmPrf G n` admits a single-call syntactic tree hybrid context (`<= 2^n - 2` PRG calls) with single-step PRG advantage `>= |C| / ((2^n - 1) * 2^(2^n))`, plus a negative control showing `2^n - 2` fails.
   - Verifies the Forbes-Shpilka-Volk equivalence between algebraic natural proofs and hitting-set evasion over finite fields.
2. **`verify_berkowitz_slice_dag_and_razborov_approximator`**:
   - Compiles non-monotone general Boolean DAGs (including `PARITY_4`) into purely monotone wire-sharing DAGs computing `sliceFun k f` via dynamic-programming threshold and punctured pseudo-complement sub-DAGs across all slices `0 <= k <= n`.
   - Verifies Razborov's bounded-width monotone DNF boundary double-counting inequality `(k - w) * (|P| - FN_P(A)) <= (n - k + 1) * FP_{N_{k-1}}(A)` and normalized error floor `Pr_P[FN] + (1 / alpha) * Pr_{N_{k-1}}[FP] >= 1 - w / k` for `w < k <= n`, plus a width-`k` negative control.
3. **`verify_functional_ips_sparsity_and_cnf_collapse`**:
   - Verifies the exact `2^n`-monomial closed-form multilinear inverse of Symmetric Subset-Sum `sum_i x_i - beta` alongside the degree-`n` univariate syntactic `IPS_LIN` refutation `P(sum_i x_i) * (sum_i x_i - beta) + sum_i h_i(x) * (x_i^2 - x_i) == 1`.
   - Verifies Hakoniemi-Limaye-Tzameret's universal prefix-product Functional-`IPS_LIN'` collapse `sum_{j < m} (prod_{r < j} (1 - f_r(x))) * f_j(x) == 1` on `{0, 1}^n` for unsatisfiable propositional CNFs across `Z`, `GF(2)`, and `GF(3)`.

## Commands

```bash
python3 -B -m unittest discover -s experiments/natural-monotone-ips-barriers -v
python3 -B -O -m unittest discover -s experiments/natural-monotone-ips-barriers -v
```
