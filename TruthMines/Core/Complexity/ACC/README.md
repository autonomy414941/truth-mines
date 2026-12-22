# Constant-depth circuits with modular gates (`AC⁰[m]`)

Lean namespace `TruthMines.Core.Complexity.ACC`. Import [Majority](Majority.lean) for the lower bound, or [Circuit](Circuit.lean) alone for the model.

- [Circuit](Circuit.lean) defines the circuit model: a topologically ordered gate DAG on `n` Boolean inputs with `NOT` gates and unbounded fan-in `AND`, `OR` and `MOD_m^A` gates. A `MOD_m^A` gate accepts when the number of true input wires, reduced modulo `m`, lies in the accepting set `A ⊆ ℤ/m`, so both usual conventions for `MOD_m` are covered. Size counts all gates, and `andOrCount` counts the `AND` and `OR` gates only. Depth counts the `AND`/`OR`/`MOD` gates on a longest input-to-output path; negations are free. The modulus `m` is arbitrary, so the same model serves `AC⁰` (no `MOD` gates used), `AC⁰[p]` and composite moduli such as `AC⁰[6]`.
- [NormalForm](NormalForm.lean) proves that every Boolean function has a circuit of depth at most two in this model (disjunctive normal form).
- [Approximation](Approximation.lean) proves Razborov's approximation theorem for a prime modulus `p`: every circuit has a probabilistic polynomial over `ZMod p`, in the sense of the existing [`ProbPoly`](../../Probability/ProbabilisticPolynomials.lean), of degree at most `((p − 1) ℓ) ^ depth` and worst-case per-input error at most `andOrCount / 2 ^ ℓ`. `NOT` and `MOD_p^A` gates are represented exactly, so only `AND` and `OR` gates are charged.
- [Majority](Majority.lean) proves Smolensky's degree bound `(1/2 − ε) · 2ⁿ ≤ (degree + 1) · C(n, ⌊n/2⌋)` for probabilistic polynomials computing majority over `ZMod p`, using the existing Hamming-ball interpolation `ballPoly`, and deduces the circuit lower bound. The estimate `C(n, ⌊n/2⌋)² · (n + 1) ≤ 4ⁿ` it needs is in [CentralBinomialBound](../../Combinatorics/CentralBinomialBound.lean).

## Main theorem

`Circuit.majority_exponential_andOrCount`: for a prime `p` and `ℓ ≥ 1`, a circuit of depth at most `d` that computes majority on `n ≥ 64 · ((p − 1) ℓ) ^ (2d)` inputs has at least `2 ^ ℓ / 4` gates of type `AND` or `OR`, however many `NOT` and `MOD_p^A` gates it has. `Circuit.majority_exponential_size` is the same bound for the total number of gates. Taking `ℓ` as large as allowed gives `2 ^ Ω(n ^ (1 / (2d)))` for fixed `p` and `d`.

The statement is conditional on its range: an admissible `ℓ` exists only when `n ≥ 64 · (p − 1) ^ (2d)`, and for smaller `n` the theorem says nothing. Circuits to which it applies exist for every `n`, since `Circuit.exists_eval_eq` gives a depth-two circuit for every Boolean function; `majority_depth_two_circuits` records both facts together for depth two.

`majority` is the strict threshold (more than half of the inputs are true). The non-strict threshold differs from it by negating every input and the output.

## Scope

This is the classical theorem of Razborov (*Math. Notes* 41 (1987), 333–338; `p = 2`) and Smolensky (*STOC* 1987, 77–82; all primes). It is not a new result.

Only prime moduli are treated. The method is known to extend to prime-power moduli; that extension is not formalized here. It does not extend to moduli with several distinct prime factors, and for them the exponent `1 / (2d)` is false in general: Chapman and Williams ("Smaller ACC⁰ Circuits for Symmetric Functions", [arXiv:2107.04706](https://arxiv.org/abs/2107.04706), Theorem 1.2) compute every symmetric function by depth-`d` circuits of `MOD_m` gates of size `exp(Õ(n ^ (1 / (r + d − 3))))` when `m` is a product of `r ≥ 2` distinct primes, which is asymptotically smaller than `2 ^ (n ^ (1 / (2d)))` once `r > d + 3`. What remains open is the qualitative question: whether majority has polynomial-size constant-depth circuits with `MOD_6` gates (membership in `AC⁰[6]`). Nothing here bears on it.
