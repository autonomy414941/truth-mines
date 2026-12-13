# Verifier for `TruthMines/FullBasisFormulaDegree`

Standalone exact-arithmetic verification suite auditing:

1. Exhaustive classification of all `16` binary Boolean gates into `6` degenerate gates, `2` `XOR`-type spine gates (`XOR`, `XNOR`), and `8` `AND`-type spine gates, together with the `{0, 1}²` alternating-sum obstruction showing no linear combination of `(g_x(0), g_x(1))` can indicate `{0, 1, id, neg}`.
2. Leaf-nonincreasing pruning (`B2Formula.prune`) and spine multiplicative–additive factorization `(P₀, Δ, Φ)` (`w_and + w_xor = segLeaves`) evaluating to exact `{0, 1}` one-hot indicators over both `ℤ` and `𝔽₂` across random mixed `B₂`-formulas and 1-hole spines.
3. All `180` exact integer contraction-chain levels and endpoint inequalities parsed directly from `TruthMines/FullBasisFormulaDegree/CertData.lean`, together with direct exact binomial Hamming-tail checks (`≤ 1/3`) for small sizes `2 ≤ s ≤ 64` and exact rational inequality / seam checks (`2^20 ≤ (115/100)^100`, `2^50 ≤ (145/100)^100`, `(2^50)^(1/400) = 2^(1/8)`) covering the intermediate regime `64 < s < 2^50`.
4. Exact Boolean Walsh–Fourier depth-3 (`SUM ∘ MOD₂ ∘ AND`) expansion, Parseval / `ℓ₁` spectral bound (`≤ 2^(K/2)`), additive `𝔽₂`-degree preservation, and low-degree `𝔽₂`-polynomial Walsh correlation bounds.

## Usage

```bash
python3 -E -B -O experiments/full-basis-formula-degree/verify_full_basis_formula_degree.py
python3 -E -B -m unittest discover -s experiments/full-basis-formula-degree -p 'test_*.py' -v
```
