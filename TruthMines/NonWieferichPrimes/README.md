# Non-Wieferich Primes and Silverman's `abc` Theorem

Pure-kernel Lean 4 (`v4.35.0`, Mathlib-only) formalization of Wieferich and non-Wieferich primes in
arbitrary bases $a \ge 2$, culminating in **Silverman's 1988 Theorem** conditional on the
Masser–Oesterlé `abc` conjecture.

## Modules

- `Basic.lean`:
  - `IsWieferichPrime a p` ($p$ prime and $a^{p-1} \equiv 1 \pmod{p^2}$).
  - Pure-kernel verifications `wieferich_two_1093`, `wieferich_two_3511`, and non-Wieferich
    witnesses `not_wieferich_two_3`, `not_wieferich_two_5`, `not_wieferich_two_7`.
  - Unitary squarefree part `uPart m` and unconditional radical bound
    `natRadical_sq_le_uPart_mul`: $\operatorname{rad}(m)^2 \le u(m) \cdot m$.
  - **Silverman's Valuation Criterion** (`not_wieferich_of_dvd_not_sq_dvd`): if $a \ge 2$,
    $p \mid a^n - 1$, and $p^2 \nmid a^n - 1$, then $p$ is non-Wieferich in base $a$.
- `SilvermanTheorem.lean`:
  - `NatAbcHypothesis` (matching `OAI.NumberTheory.ABC.ClassicalABC.abc.variants.lt_constant_mul`)
    and `abcConjecture_implies_natAbc` bridging Truth Mines' `AbcConjecture` over $\mathbb{Z}$.
  - Exponential lower bound `uPart_pow_sub_one_lower_bound`: $u(a^n - 1) \gg_a a^{n/3}$.
  - `non_wieferich_primes_infinite_of_abc` / `non_wieferich_primes_infinite_of_abcConjecture`:
    infinitude of non-Wieferich primes in every base $a \ge 2$.
  - `non_wieferich_count_lower_bound_of_abc` / `non_wieferich_count_lower_bound_of_abcConjecture`:
    quantitative lower bound $\pi_{\mathrm{NW}, a}(x) \ge \frac{1}{6 \log a} \log x - O_a(1)$ for all
    $x \ge a$, proved via elementary order-of-element double counting without PNT.
- `Questions.lean`:
  - `@[open_question]` registrations for the settled conditional Silverman theorems and the open
    unconditional Wieferich / non-Wieferich infinitude problems.

## References

- J. H. Silverman, *Wieferich's criterion and the abc-conjecture*, J. Number Theory **30** (1988),
  226–237.
