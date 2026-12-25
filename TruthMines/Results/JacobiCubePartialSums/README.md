# Real zeros of the partial sums of Jacobi's cube identity

This directory formalizes the real-zero classification for the partial sums of Jacobi's cube identity in Lean 4.
It covers A. Vishnyakova's polynomials

$$p_n(z)=\sum_{k=0}^n(-1)^k(2k+1)z^{k(k+1)},$$

the partial sums of Jacobi's identity $\prod_{m\ge1}(1-q^m)^3=\sum_{k\ge0}(-1)^k(2k+1)q^{k(k+1)/2}$ in the variable $z=q^{1/2}$.
Here `p_n` is a real polynomial (`jacobiCubePartialSum n : ℝ[X]`), and its real zeros are `Polynomial.roots`, counted with multiplicity.

## Results

- **Even case** (`jacobiCubePartialSum_roots_of_even`, `eval_pos_of_even`). For even `n`, `p_n(z) > 0` for every real `z`, so `p_n` has no real zeros.
- **Odd case** (`jacobiCubePartialSum_roots_of_odd`). For odd `n`, there is `0 < ζ_n < 1` with `(p_n).roots = {ζ_n, -ζ_n}`, so both zeros are simple. Also `p_n` is strictly decreasing on `[0, 1]`. The AIM workshop report (2011) called this case still open.
- **The zeros** (`zero_sq_pow_le`, `zero_one_sq`, `zero_lt_zero_add_two`, `eventually_lt_zero`, `exists_positive_zeros`). The positive zeros satisfy `(2n+1) ζ_n^{2n} ≤ 2n - 1`, which is the bound `q_n^n ≤ (2n-1)/(2n+1)` of the source with `q_n = ζ_n^2`. They also satisfy `ζ_1^2 = 1/3`, `ζ_n < ζ_{n+2}` and `ζ_{2j+1} → 1`.

`Statement.lean` declares all ten headline claims under `Claim.*` (including `Claim.vishnyakovaJacobiCubeConjecture` for AimPL Conjecture 8.1 and `Claim.jacobiCubePartialSumPositiveZeros`), and `Solution.lean` proves the matching public theorems.

The proof follows Section 2 of the source. One step differs: the source uses Jacobi's product to get the signs of the full series, `P(z) > 0` and `z P'(z) < 0` on `(0, 1)`. Mathlib does not have the product, so the formalization uses the functional equation of the odd Hurwitz theta kernel instead (`HurwitzZeta.oddKernel_functional_equation`). At the shift `1/4` this gives

$$s^3e^{-\pi s^2/16}P(e^{-\pi s^2/4})=8e^{-\pi/s^2}P(e^{-4\pi/s^2})\qquad(s>0).$$

On `(0, 1/2]` alternating-series bounds give both signs directly. The identity and its derivative in `s` carry the signs to the rest of `(0, 1)`.

## Files

1. `Defs.lean`: `p_n`, the full series `P` and its termwise derivative, and the evaluation formulas for `p_n` and `z p_n'(z)`.
2. `Alternating.lean`: alternating sums of increasing or decreasing positive terms, and the dichotomy used for terms whose ratios decrease strictly.
3. `ThetaPositivity.lean`: the theta identity above, termwise differentiation of `P`, and the signs of `P` and `z P'` on `(0, 1)`.
4. `Main.lean`: the even and odd cases, simplicity of the zeros, and the properties of `ζ_n`.
5. `Statement.lean` / `Solution.lean`: the public `Claim.*` declarations and their matching solution theorems.

## Not formalized

- Jacobi's product identity itself. The formalization does not need it.
- Section 3 of the source, the second proof of the zero count from the nonnegativity of the normalized truncations of Jacobi's identity (Guo–Zeng, Mao, He–Ji–Zang).

## Verification

From the repository root:

```bash
lake build TruthMines.Results.JacobiCubePartialSums.Solution
python3 tools/verify_lean.py --compiled --json TruthMines/Results/JacobiCubePartialSums/*.lean
```

The proofs use no `sorry` and no `native_decide`. They depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
