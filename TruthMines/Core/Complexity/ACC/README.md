# Constant-depth circuits with modular gates (`AC⁰[m]`)

Lean namespace `TruthMines.Core.Complexity.ACC`. Import [Majority](Majority.lean) for the lower bound, or [Circuit](Circuit.lean) alone for the model.

- [Circuit](Circuit.lean) defines the circuit model: a topologically ordered gate DAG on `n` Boolean inputs with `NOT` gates and unbounded fan-in `AND`, `OR` and `MOD_m^A` gates. A `MOD_m^A` gate accepts when the number of true input wires, reduced modulo `m`, lies in the accepting set `A ⊆ ℤ/m`, so both usual conventions for `MOD_m` are covered. Size counts all gates. Depth counts the `AND`/`OR`/`MOD` gates on a longest input-to-output path; negations are free. The modulus `m` is arbitrary, so the same model serves `AC⁰` (no `MOD` gates used), `AC⁰[p]` and composite moduli such as `AC⁰[6]`.
- [NormalForm](NormalForm.lean) proves that every Boolean function has a circuit of depth at most two in this model (disjunctive normal form).
- [Approximation](Approximation.lean) proves Razborov's approximation theorem for a prime modulus `p`: every circuit has a probabilistic polynomial over `ZMod p`, in the sense of the existing [`ProbPoly`](../../Probability/ProbabilisticPolynomials.lean), of degree at most `((p − 1) ℓ) ^ depth` and worst-case per-input error at most `size / 2 ^ ℓ`.
- [Majority](Majority.lean) proves Smolensky's degree bound `(1/2 − ε) · 2ⁿ ≤ (degree + 1) · C(n, ⌊n/2⌋)` for probabilistic polynomials computing majority over `ZMod p`, using the existing Hamming-ball interpolation `ballPoly`, and deduces the circuit lower bound.

## Main theorem

`Circuit.majority_exponential_size`: for a prime `p`, a circuit of depth at most `d` that computes majority on `n ≥ 64 · ((p − 1) ℓ) ^ (2d)` inputs has at least `2 ^ ℓ / 4` gates (`ℓ ≥ 1`). Taking `ℓ` as large as allowed gives size `2 ^ Ω(n ^ (1 / (2d)))` for fixed `p` and `d`.

This is the classical theorem of Razborov (*Math. Notes* 41 (1987), 333–338; `p = 2`) and Smolensky (*STOC* 1987, 77–82; all primes). It is not a new result. The bound for composite moduli, in particular whether majority is in `AC⁰[6]`, is open and is not addressed here.
