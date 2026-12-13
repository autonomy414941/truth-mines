# Ideal Prouhet–Tarry–Escott Problem at Size 11 (`ℤ_[3]` Resolution & Exact `v₃ = 6` Sharpness)

Pure-kernel Lean 4 formalization (`0 sorry`, `0 native_decide`, standard axioms
`[propext, Classical.choice, Quot.sound]` only) resolving the `p = 3` (`3`-adic) existence and
minimum-valuation sharpness problem for size-11 ideal Prouhet–Tarry–Escott (PTE) solutions over
`ℤ_[3]` (`PadicInt 3`):

- **Michael Filaseta and Maria Markovich** (2017, p. 4) asked whether a `p`-adic ideal PTE solution
  exists at size `n = 11` for every prime `p`.
- **Don Coppersmith, Michael J. Mossinghoff, Danny Scheinerman, and Jeffrey M. VanderKam**
  (*Math. Comp.* **93**, 2024, `arXiv:2304.11254`) constructed two quadratic-irrational symmetric
  size-11 solutions over $\mathbb{Q}(\sqrt{26601})$ and $\mathbb{Q}(\sqrt{400569})$ (see also
  **Michael J. Mossinghoff**, `arXiv:2612.08505`, December 2026, §2 and §6 Question 3).
- **H. Giraudin** (`https://hexagonmath.org/pdf/2611.00057v1#page=15`, November 2026, Theorem 10.1
  and Remark 10.3) proved $\min\{v_2(C)\} = 11$ over $\mathbb{Z}_2$ and showed that the two
  quadratic solutions embed into $\mathbb{Z}_p$ whenever $p$ splits in $\mathbb{Q}(\sqrt{26601})$ or
  $\mathbb{Q}(\sqrt{400569})$ (covering $p = 2, 5, 7$ among primes dividing
  $2^{11} \cdot 3^6 \cdot 5^3 \cdot 7^2$), while **explicitly leaving $p = 3$ open** in Remark 10.3
  (along with $29, 47, 53, 67, 79, 97, 101, 107$ below $120$, all inert or ramified in both
  quadratic fields).

The [uniform results](../ProuhetTarryEscottDivisibility/README.md) now give
local existence at every prime and size without a symmetry assumption.
The explicit symmetric 3-adic witness here remains useful for the sharper
size-eleven question.

## Module Architecture & Main Results

1. **`Defs.lean`** — *Ring-Polymorphic Ideal PTE Definitions and Division-Free Vieta–Newton
   Identities*:
   - Defines or re-exports from [Core](../Core/IdealPte.lean) `tuplePowerSum`, `HasEqualPowerSumsUpTo`, `HasVanishingOddMomentsUpTo`,
     `monicTuplePoly`, `IsIdealPtePolyPair`, `HasPointwisePolyDiff`, `IsIdealIntegerPte11`, and
     `IsSymmetricIdealIntegerPte11`.
   - Proves division-free Vieta–Newton identities over any `CommRing R`
     (`isIdealPtePolyPair_hasEqualPowerSumsUpTo`, `isIdealPtePolyPair11_next_powerSum`,
     `isIdealPtePolyPair11_hasVanishingOddMomentsUpTo4`).

2. **`TriadicLowerBound.lean`** — *Universal `(3 : ℤ_[3]) ^ 6` Lower Bound over `ℤ_[3]`*:
   - Proves `padic3_pow_6_dvd_of_isIdealPtePolyPair11`: for **every** size-11 ideal PTE pair
     `(x, y)` over `ℤ_[3]` (`IsIdealPtePolyPair x y c`, with **no** symmetry assumption),
     `(3 : ℤ_[3]) ^ 6 ∣ c`. Apply [the general p-adic bound](../ProuhetTarryEscottDivisibility/SmallPrimes.lean)
     with $3^2 \le 10$ and use $v_3(10!)=4$.

3. **`TriadicSharpnessSolution.lean`** — *Genuine `ℤ_[3]` Symmetric Size-11 Ideal Solution of
   Valuation `6`*:
   - Applies Mathlib's `hensels_lemma` on `ℤ_[3]` to
     $P_3(X) = X^{11} + 38594 X^9 - 5088 X^7 + 57056 X^5 + 2920 X^3 + 35793 X - 64881$
     ($2 c_0 = -178 \cdot 3^6$) to construct `triadicSharpnessRoots : Fin 11 → ℤ_[3]`.
   - Proves full degree-11 factorization `monicTuplePoly triadicSharpnessRoots = P₃` over `ℤ_[3]`,
     pairwise distinctness (`triadicSharpnessRoots_pairwise_distinct`), disjointness from opposites
     (`triadicSharpnessRoots_ne_neg`), `triadicSharpnessRoots_isIdealPtePolyPair`, vanishing odd
     moments `1, 3, 5, 7, 9`, matching power sums `1..10`, and exact exponent optimality
     `triadic_size11_ideal_pte_power_dvd_iff`:
     $$\left(\forall x, y : \operatorname{Fin} 11 \to \mathbb{Z}_3,\; \forall c,\;
       \operatorname{IsIdealPtePolyPair}(x, y, c) \implies 3^e \mid c\right) \iff e \le 6.$$

4. **`Questions.lean`** — *Frontier Registration (`#frontier`)*:
   - Registers the settled theorem `TriadicIdealPte11SharpnessTheorem` and the open integer
     existence conjectures `IdealIntegerPte11Conjecture` and
     `SymmetricIdealIntegerPte11Conjecture`.

## Verification

```bash
LEAN_NUM_THREADS=4 lake build TruthMines.ProuhetTarryEscott11
python3 tools/verify_lean.py --compiled --allow-no-theorems TruthMines/ProuhetTarryEscott11.lean TruthMines/ProuhetTarryEscott11/*.lean
python3 tools/check_submission.py --diff upstream/main --skip-frontier
```
