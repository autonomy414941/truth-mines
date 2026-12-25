# Superlinear stopping-time lower bounds and `> d^{3/2}` separation for the polynomial Collatz map over `F_p[x]`

For any prime $p$, Behajaina and Paran (*Finite Fields and Their Applications* 91 (2023) 102265;
*Discrete Mathematics* 348 (2025) 114273, `arXiv:2312.00390`) defined the polynomial Collatz map
$T : \mathbb{F}_p[x] \to \mathbb{F}_p[x]$ by

$$
  T(f)\ =\ \begin{cases}
    f / x & \text{if } f(0) = 0, \\
    (x + 1) f - f(0) & \text{if } f(0) \neq 0,
  \end{cases}
$$

extending the $\mathbb{F}_2[x]$ analogue of Hicks, Mullen, Yucas, and Zavislak (*Amer. Math.
Monthly* 115(7):615–622, 2008). Every $f \in \mathbb{F}_p[x]$ is eventually $T$-periodic, and its
**stopping time** is the minimal $k \ge 0$ such that $T^k(f)$ is $T$-periodic, bounded above by
$p(d^2 + d) - d$ for degree-$d$ polynomials. Over $\mathbb{F}_2[x]$, Alon, Behajaina, and Paran
(*Finite Fields and Their Applications* 99 (2024) 102473, `arXiv:2401.03210`) improved this upper
bound to $(2d)^{3/2} + d = O(d^{3/2})$ (with an $\Omega(d \log d)$ lower bound subsequently given
by Gao, Zenodo `10.5281/zenodo.24985837`), and posed **Question 4.3**:

> *Let $p$ be a prime. What is the asymptotic growth in $d$ of the maximal stopping time of
> polynomials in $\mathbb{F}_p[x]$ of degree $d$?*

For odd primes $p \ge 3$, no superlinear lower bound on the maximal stopping time had previously
been established. We prove an explicit power-law superlinear lower bound $\Omega_p(d^{1 + \log_p 2})$
for **every odd prime $p \ge 3$**, together with the exact closed-form stopping time $6^s - 2$ for
the witness family over $\mathbb{F}_3[x]$ ($d_s = 2 \cdot 3^{s-1} - 1$), proving that maximal
stopping times over $\mathbb{F}_3[x]$ grow as $\Omega(d^{\log_3 6}) \approx \Omega(d^{1.63093})$
and strictly exceed $C d^{3/2}$ for every constant $C$ and all sufficiently large degrees $d$.

## Main results

All definitions and theorems are over `(ZMod p)[X]` (`[Fact (Nat.Prime p)]`) in namespace
`TruthMines.Results.PolynomialCollatz`.

* `TruthMines.Results.PolynomialCollatz.isPreperiodic` and
  `TruthMines.Results.PolynomialCollatz.hasStoppingTime_stoppingTime` in [Defs.lean](Defs.lean).
  Every polynomial $f \in \mathbb{F}_p[x]$ is eventually $T$-periodic under `collatzStep`, and
  `stoppingTime f` is the unique minimal $k \ge 0$ such that `collatzStep^[k] f` is `IsPeriodic`.

* `TruthMines.Results.PolynomialCollatz.stoppingTime_witnessPoly_ge`,
  `TruthMines.Results.PolynomialCollatz.stoppingTime_witnessPolyOfDeg_ge`, and
  `TruthMines.Results.PolynomialCollatz.eventually_stoppingTime_gt_linear` in
  [StoppingBounds.lean](StoppingBounds.lean).
  For every odd prime $p \ge 3$ and every $s \ge 1$, the monic polynomial

  $$
    f_{p, s}(x)\ =\ \sum_{i=0}^{p^{s-1} - 1} x^i + x^{2 p^{s-1} - 1}\ \in\ \mathbb{F}_p[x]
  $$

  of degree $2 p^{s-1} - 1$ satisfies $\operatorname{stoppingTime}(f_{p, s}) \ge (2p)^s - 2$.
  Padding by $x^{d - d_s}$ produces for every degree $d \ge 1$ an explicit monic degree-$d$
  polynomial `witnessPolyOfDeg p d` establishing superlinear maximal stopping times for all odd
  primes $p \ge 3$.

* `TruthMines.Results.PolynomialCollatz.stoppingTime_witnessPoly_three_eq` in
  [StoppingBounds.lean](StoppingBounds.lean).
  Over $\mathbb{F}_3[x]$, for every $s \ge 1$, $T^{6^s - 3}(f_{3, s}) = x^2$,
  $T^{6^s - 2}(f_{3, s}) = x$ (entering the period-2 cycle $x \leftrightarrow 1$), and
  $\operatorname{stoppingTime}(f_{3, s}) = 6^s - 2$.

* `TruthMines.Results.PolynomialCollatz.eventually_three_stoppingTime_sq_gt_cube` and
  `TruthMines.Results.PolynomialCollatz.eventually_three_stoppingTime_gt_three_halves` in
  [StoppingBounds.lean](StoppingBounds.lean).
  For every $C \in \mathbb{R}$, there exists $D_0 \in \mathbb{N}$ such that every degree $d \ge D_0$
  admits a monic polynomial $g \in \mathbb{F}_3[x]$ of degree $d$ with
  $\operatorname{stoppingTime}(g) > C d^{3/2}$, refuting any $O(d^{3/2})$ analogue of the
  Alon–Behajaina–Paran $\mathbb{F}_2[x]$ theorem in characteristic $3$.

## Proof outline

* [Defs.lean](Defs.lean).
  Formalizes `collatzStep`, `IsPeriodic`, `IsPreperiodic`, `HasStoppingTime`, `stoppingTime`,
  monotonicity of the parity-adjusted degree potential `degPotential`, non-periodicity of $X^2$,
  and the shift identity `stoppingTime (X^r * f) = r + stoppingTime f`.
* [Reversal.lean](Reversal.lean).
  Generalizes the Alon–Behajaina–Paran coefficient-reversal conjugacy (`revAtDeg` and `s3Step`)
  from $\mathbb{F}_2[x]$ to $\mathbb{F}_p[x]$ for arbitrary prime $p$, proving exact step-count
  tracking and `hasStoppingTime_revAtDeg_of_s3Step_eq_one`.
* [MacroOrbit.lean](MacroOrbit.lean).
  Reduces $Q = p^k$ iterations of `s3Step` on the block states
  $H_Q(m, c) = 1 + X^Q(c + \sum_{j \le m} X^j)$ via Frobenius $(1 + X)^Q = 1 + X^Q$ to a finite
  height-carry automaton `(m, c) ↦ (macroPhi Q c m, c + 1)`, establishes the two-scale Lucas
  identity `weightVal_two_scale`, and proves unconditional termination at $1$.
* [CantorOrbit.lean](CantorOrbit.lean).
  Proves via Fermat's Little Theorem $2^{p-1} \equiv 1 \pmod{p}$ that the $2^k$ base-$p$ Cantor
  integers $\{0, p - 1\}^k$ and intermediate barriers `cantorMid` force at least $p \cdot 2^k - 1$
  macro-steps for every odd prime $p \ge 3$, and exhibits explicit ternary drop witnesses proving
  the exact count $3 \cdot 2^k - 1$ at $p = 3$.
* [StoppingBounds.lean](StoppingBounds.lean).
  Connects `witnessPoly` and `witnessPolyOfDeg` to the Cantor macro-orbit bounds and derives the
  superlinear and $> d^{3/2}$ asymptotic separations.

## Consolidation Note

Migrated from `TruthMines/PolynomialCollatz/` to `TruthMines/Results/PolynomialCollatz/` (`Statement.lean` + `Solution.lean` + internal proof modules). All 8 headline theorems listed above are declared as `Claim.*` in `Statement.lean` and proved in `Solution.lean`.
