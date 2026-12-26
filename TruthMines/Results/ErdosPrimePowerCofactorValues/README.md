# Explicit Density Bounds for Erdős's Prime-Power Cofactor Sum

Pure-kernel Lean 4 formalization (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) establishing an unconditional nontrivial upper density bound and an explicit positive lower density bound for the value set of Erdős's prime-power cofactor sum
$$w_1(n) \;=\; \sum_{p^{\alpha_p} \parallel n} \frac{n}{p^{\alpha_p}} \quad (n \ge 1,\; w_1(1) = 0), \qquad V(x) \;=\; \bigl|\{w_1(n) : 1 \le n \le x\}\bigr|$$
(Erdős, *Congress. Numer.* XXVII (1980), 3–21; Guy, *Unsolved Problems in Number Theory*, Problem B41; OEIS `A028236`, `A066504`; John M. Campbell, `arXiv:2611.07617v1`, Nov 5, 2026).

This package also serves as the direct downstream consumer of three reusable pure-Mathlib Apache-2.0 sieve and effective prime-counting modules adapted into `TruthMines/Core/NumberTheory/` (`TruthMines/Core/NOTICE`):
- `TruthMines/Core/NumberTheory/Sieve/DivisorHarmonicBounds.lean` (adapted from `AlexKontorovich/PrimeNumberTheoremAnd`, commit `471f10c816`)
- `TruthMines/Core/NumberTheory/ExplicitPrimeBounds/ChebyshevEffective.lean` (adapted from `google-deepmind/formal-papers` / `PaperLib`, commit `6fbdced1be`)
- `TruthMines/Core/NumberTheory/Sieve/SelbergLinearForms.lean` (adapted from `google-deepmind/formal-papers` / `PaperLib`, commit `6fbdced1be`, extended with parametric single-form and two-linear-form Selberg $\Lambda^2$ bounds `linearFormsPrimeCount_one_le_of_cutoff` and `twoLinearFormsPrimeCount_le`)

## Main Results

1. **Unconditional Nontrivial Asymptotic Upper Density (`exists_valueCount_le_seventeen_thirtieths`, `limsup_valueCount_div_le`)**:
   Every even positive integer $n \ge 2$ satisfies $w_1(n) \equiv 1 \pmod 2$ (`odd_primePowerCofactorSum_of_even`), so every even value in $\{w_1(n) : 1 \le n \le x\}$ arises from an odd input $n \le x$ (`exists_odd_mem_of_even_mem_valueSet`). Combining this parity-rigidity property with minimum-sum bounds on distinct odd and distinct even values and parity-split first-moment bounds on $\sum_{n \le N} w_1(n)$ proves that for all $x \ge 2 \times 10^8$,
   $$V(x) \;\le\; \frac{17}{30}\, x, \qquad \limsup_{x \to \infty} \frac{V(x)}{x} \;\le\; \frac{17}{30} \;<\; 1.$$

2. **Explicit Unconditional Positive Lower Density (`exists_valueCount_ge_one_trillionth`, `liminf_valueCount_div_ge`)**:
   Restricting Campbell's three-tier factored candidates $a = e \cdot t \cdot r$ ($X_Y = Y^K$, $K = 20{,}521{,}000{,}000$) to squarefree $e \in (Y, Y^{11}]$ with $e \equiv 2 \pmod 4$, primes $t \in (Y^{12}, Y^{26244}]$, primes $r \in (Y^{119000}, Y^{260253000}]$, and outer primes $p \in (X_Y / (64 a), X_Y / a]$ eliminates squareful resultant degeneracies ($H(c, d) = c^2 w_1(d) - d^2 w_1(c) \ne 0$ for all $c \ne d \in \mathcal{C}_Y$) and yields, via `twoLinearFormsPrimeCount_le` at cutoff $z = Y^{10^{10}}$ and a global $(3/2, 3)$ Hölder decomposition of the off-diagonal collision moment,
   $$\exists x_0 \ge 1,\;\forall x \ge x_0,\quad V(x) \;\ge\; \frac{1}{10^{12}}\, x, \qquad \liminf_{x \to \infty} \frac{V(x)}{x} \;\ge\; 10^{-12}.$$

### Comparison with Published Literature

- **Erdős (1980) and Campbell (`arXiv:2611.07617v1`, Nov 5, 2026)**:
  Erdős (*Congress. Numer.* XXVII (1980), 3–21; Guy Problem B41) asked whether $V(x) = o(x)$. Campbell solved Erdős's original question negatively by proving qualitatively that $\liminf_{x \to \infty} V(x)/x > 0$ (Theorem 1). In Section 4 (*Conclusion*), Campbell noted only the immediate bound $\liminf_{x \to \infty} V(x)/x \le 1$, encouraged explicit bounds and estimates for $\liminf_{x \to \infty} V(x)/x$—remarking without proof details (*"Omitting details, our construction above, as in our proof of Theorem 1, can be used to show that $\liminf_{x\to\infty} \frac{V(x)}{x} > 3 \times 10^{-20}$"*)—and posed the follow-up open question *"Does the limit $\lim_{x\to\infty} \frac{V(x)}{x}$ exist?"*. Our formalization proves the unconditional nontrivial upper density bound $\limsup_{x \to \infty} V(x)/x \le \frac{17}{30} < 1$ and provides a machine-checked explicit lower density bound $\liminf_{x \to \infty} V(x)/x \ge 10^{-12}$.

## Module Architecture

| File | Main Definitions & Theorems | Role |
| :--- | :--- | :--- |
| [`Basic.lean`](Basic.lean) | `primePowerCofactorSum`, `valueSet`, `valueCount`, `coprime_self_primePowerCofactorSum`, `odd_primePowerCofactorSum_of_even`, `exists_odd_mem_of_even_mem_valueSet` | Twisted-Leibniz multiplicativity and exact even-input parity rigidity |
| [`UpperBound.lean`](UpperBound.lean) | `first_moment_all_le`, `first_moment_odd_le`, `exists_valueCount_le_seventeen_thirtieths`, `limsup_valueCount_div_le` | Parity-split first-moment bound on distinct odd/even values proving $\limsup_{x \to \infty} V(x)/x \le 17/30$ |
| [`SieveWeights.lean`](SieveWeights.lean) | `tailPrimeFactors`, `tailWeight1`, `tailWeightHalf`, `tailTotientSq`, `sq_two_mul_div_totient_le`, `cube_tailTotientSq_le_tailWeight1`, `sum_divisors_mul_sqrt_div_sq_totient_le`, `sum_evenModFour_gcd_tailWeight1_le`, `sum_evenModFour_gcd_tailWeightHalf_le` | $7$-rough multiplicative sieve weights, divisor-totient moments, and $\equiv 2 \pmod 4$ GCD Euler-product bounds |
| [`SieveMoments.lean`](SieveMoments.lean) | `outer_primes_card_ge`, `sum_primes_inv_Ioc_ge`, `sum_primes_inv_Ioc_le`, `sum_primes_inv_mod_Ioc_le`, `sum_primes_tailWeight1_quad_le`, `sum_primes_tailWeightHalf_quad_le`, `cubic_holder_le` | Triadic/dyadic prime-reciprocal bounds, Selberg AP reciprocal bound, quadratic $\mathcal{B}^{(7)}$-averaging, and $(3/2, 3)$ Hölder inequality |
| [`CollisionMoments.lean`](CollisionMoments.lean) | `candE`, `candT`, `candR`, `candC`, `candA`, `sum_candA_inv_ge`, `collisionPairWeight`, `resultantH_ne_zero_of_ne`, `sum_sameC_collision_weight_le`, `sum_diffC_collision_weight_le` | Squarefree three-tier candidate family, resultant elimination, and Case A ($c = d$) / Case B ($c \ne d$) off-diagonal moment bounds |
| [`ExplicitLowerBound.lean`](ExplicitLowerBound.lean) | `pairCollisionCount_le`, `valueCount_scaleX_ge`, `exists_valueCount_ge_one_trillionth`, `liminf_valueCount_div_ge` | Two-linear-form Selberg $\Lambda^2$ pair-collision bound, Cauchy–Schwarz assembly at $X_Y = Y^K$, and extension to all real $x \ge x_0$ |
| [`Statement.lean`](Statement.lean) | `primePowerCofactorSum`, `valueSet`, `valueCount`, `Claim.erdosPrimePowerCofactorExplicitDensitySandwich` | Specification and closed claim statement |
| [`Solution.lean`](Solution.lean) | `erdosPrimePowerCofactorExplicitDensitySandwich` | Exact 1-to-1 claim proof entry point |

## Verification

```bash
LEAN_NUM_THREADS=4 lake build TruthMines.Results.ErdosPrimePowerCofactorValues.{Statement,Basic,UpperBound,SieveWeights,SieveMoments,CollisionMoments,ExplicitLowerBound,Solution}
python3 -E -B tools/verify_lean.py --compiled --require-compiled \
  $(find TruthMines/Core/NumberTheory/ExplicitPrimeBounds TruthMines/Core/NumberTheory/Sieve TruthMines/Results/ErdosPrimePowerCofactorValues -name '*.lean' | sort)
python3 -E -B tools/check_submission.py --diff upstream/main --run-verifiers
python3 -E -B tools/check_records.py
```

## References

- P. Erdős, *"Problems and results in number theory and graph theory"*, in *Proceedings of the Ninth Manitoba Conference on Numerical Mathematics and Computing* (Univ. Manitoba, Winnipeg, Man., 1979), *Congress. Numer.* **XXVII** (1980), 3–21.
- R. K. Guy, *Unsolved Problems in Number Theory*, 2nd ed., Springer-Verlag, 1994, p. 64 (3rd ed., Springer, 2004, Problem B41).
- J. M. Campbell, *"On a problem due to Erdős concerning $w_1(n)$"*, preprint (Nov 5, 2026), `arXiv:2611.07617v1`.
