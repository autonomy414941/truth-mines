---
status: active
summary: Pure-kernel 3-adic resolution over Z_3 (PadicInt 3) of the p = 3 size-11 ideal Prouhet-Tarry-Escott problem left open in Giraudin (Nov 2026, Remark 10.3), proving universal (3 : Z_3)^6 | c divisibility across all size-11 ideal PTE pairs in Z_3 and constructing an explicit 11-element symmetric Z_3 ideal solution with exact valuation v_3(c) = 6.
---

# Ideal Prouhet–Tarry–Escott problem at size 11

The ideal Prouhet–Tarry–Escott (PTE) problem asks for two disjoint multisets $X, Y$ of size $n$ sharing all power sums $\sum_{x \in X} x^k = \sum_{y \in Y} y^k$ for $1 \le k \le n - 1$, equivalently $\prod_{i=1}^n (T - x_i) - \prod_{i=1}^n (T - y_i) = c \neq 0$. Over $\mathbb{Z}$, ideal solutions are known for $1 \le n \le 10$ and $n = 12$, leaving $n = 11$ as the smallest open integer size; see [Coppersmith, Mossinghoff, Scheinerman, and VanderKam (2024)](https://arxiv.org/abs/2304.11254) and [Mossinghoff (December 2026), §2 and §6 Question 3](https://arxiv.org/abs/2612.08505).

## Literature checked on 2026-12-12

- [Filaseta and Markovich (2017), p. 4](https://people.math.sc.edu/filaseta/papers/PTEProblemPaper2016Submitted.pdf) ask whether a $p$-adic ideal solution of size $n = 11$ exists in $\mathbb{Z}_p$ for every prime $p$.
- [Giraudin (November 2026), Theorem 9.7, Theorem 10.1, and Remark 10.3, pp. 14–15](https://hexagonmath.org/pdf/2611.00057v1#page=15) proves $\min\{v_2(C)\} = 11$ for symmetric size-$11$ ideal solutions over $\mathbb{Z}_2$ by embedding the two quadratic solutions of Coppersmith et al. ($\mathbb{Q}(\sqrt{26601})$ and $\mathbb{Q}(\sqrt{400569})$) into $\mathbb{Z}_2$, and notes in Remark 10.3 that the same quadratic-splitting argument produces size-$11$ ideal solutions in $\mathbb{Z}_p$ for the $21$ primes below $120$ that split in one of the two fields (including $2, 5, 7$), **explicitly saying nothing for $p = 3$** (and $29, 47, 53, 67, 79, 97, 101, 107$), which are inert or ramified in both quadratic fields (`26601` and `400569` are both divisible by $9$).
- Over $\mathbb{Z}$, `TruthMines.ProuhetTarryEscottDivisibility.size_eleven_divisibility` establishes $2^{11} \cdot 3^6 \cdot 5^3 \cdot 7^2 \mid C_{11}$ for integer lists; thus $p = 3$ was the **only** prime factor of the universal size-$11$ integer divisor $2^{11} \cdot 3^6 \cdot 5^3 \cdot 7^2$ for which $\mathbb{Z}_p$-solvability and exact $p$-adic minimum valuation remained open.

## Pure-kernel advance in `TruthMines.ProuhetTarryEscott11`

- **Universal $(3 : \mathbb{Z}_3)^6 \mid c$ lower bound over $\mathbb{Z}_3$ (`TriadicLowerBound.lean`)**:
  `padic3_pow_6_dvd_of_isIdealPtePolyPair11` proves that for **every** size-$11$ ideal PTE pair $(x, y)$ over $\mathbb{Z}_3$ (`IsIdealPtePolyPair x y c` with $x, y : \operatorname{Fin} 11 \to \mathbb{Z}_3$, with **no** symmetry assumption), $(3 : \mathbb{Z}_3)^6 \mid c$, lifting the mixed forward-difference method of `TruthMines.ProuhetTarryEscottDivisibility` to mod-$3^{80}$ approximations via `PadicInt.appr` and division-free Vieta–Newton identities (`Defs.lean`).
- **Genuine $\mathbb{Z}_3$ symmetric size-$11$ ideal solution and exact $v_3 = 6$ optimality (`TriadicSharpnessSolution.lean`)**:
  Applying Mathlib's `hensels_lemma` on $\mathbb{Z}_3$ to $P_3(X) = X^{11} + 38594 X^9 - 5088 X^7 + 57056 X^5 + 2920 X^3 + 35793 X - 64881$ ($2 c_0 = -178 \cdot 3^6$), `triadicSharpnessRoots` constructs $11$ actual roots $r_0, \dots, r_{10} \in \mathbb{Z}_3$ that are pairwise distinct (`triadicSharpnessRoots_pairwise_distinct`) and disjoint from their negatives (`triadicSharpnessRoots_ne_neg`), proves full degree-$11$ factorization `monicTuplePoly triadicSharpnessRoots = P₃` over $\mathbb{Z}_3$ (`monicTuplePoly_triadicSharpnessRoots`), establishes `IsIdealPtePolyPair triadicSharpnessRoots (-triadicSharpnessRoots) (-178 * 3^6)` (`triadicSharpnessRoots_isIdealPtePolyPair`) with exact valuation $6$ (`triadicSharpness_constant_padic_valuation`), and concludes `(∀ x y : Fin 11 → ℤ_[3], ∀ c, IsIdealPtePolyPair x y c → 3^e ∣ c) ↔ e ≤ 6` (`triadic_size11_ideal_pte_power_dvd_iff`).

## Open hypotheses

- **Integer solvability at $n = 11$**: Determine whether `IdealIntegerPte11Conjecture` or `SymmetricIdealIntegerPte11Conjecture` holds over $\mathbb{Z}$.
