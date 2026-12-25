# Transfer Krull positive semirings

This directory constructs and verifies a counterexample disproving Question 6.6 (`ques:mixed`) of Aaditya Bilakanti, Felix Gotti, Amrit Kandasamy, and Harold Polo, "On the bi-Krull property in positive semirings" (`arXiv:2611.38692v1`, November 2026). The construction produces a positive semiring `S` inside `[0, ∞)` distinct from `ℕ` whose additive monoid `(S, +)` is a free commutative monoid (hence has a divisor theory and is Krull) and whose nonzero multiplicative monoid `S^• = (S \ {0}, ·)` is reduced and half-factorial (hence transfer Krull).

## Source problem

A positive semiring is a subsemiring `S` of `ℝ` contained in `[0, ∞)` (in particular `0, 1 ∈ S`). Following Section 2 and Section 6 of `arXiv:2611.38692v1`, all monoids in the definitions below are commutative and cancellative (`[CommMonoid M] [IsCancelMul M]`):

- A cancellative commutative monoid `M` is Krull (`IsKrullMonoid M`) if it admits a divisor homomorphism `φ : M →* Multiplicative (P →₀ ℕ)` into a free commutative monoid, meaning coordinatewise `φ a ≤ φ b` implies `a ∣ b` in `M`. It has a divisor theory (`HasDivisorTheory M`) if every vector in `P →₀ ℕ` is also the coordinatewise infimum of a finite nonempty subset of `φ(M)`.
- A homomorphism `θ : M →* N` between cancellative commutative monoids is a transfer homomorphism (`IsTransferHom θ`) if `N = θ(M) * Nˣ`, `θ⁻¹(Nˣ) = Mˣ`, and every factorization `θ(u) = b * c` in `N` lifts to `u = v * w` in `M` with `θ(v)` associate to `b` and `θ(w)` associate to `c`. A cancellative commutative monoid `M` is transfer Krull (`IsTransferKrull M`) if it admits a transfer homomorphism into a cancellative commutative Krull monoid.
- A monoid `M` is reduced (`IsReducedMonoid M`) if `1` is its only unit. A cancellative commutative monoid `M` is atomic (`IsAtomicMonoid M`) if every nonunit is a finite product of irreducibles, and half-factorial (`IsHalfFactorial M`) if it is atomic and all factorizations of the same element into irreducibles have equal length.

The Main Theorem of `arXiv:2611.38692v1` proves that if both `(S, +)` and `S^•` are Krull, then `S = ℕ`. Section 6.1 shows that replacing additive Krull by additive transfer Krull fails via the Laurent semiring `S_t`. Section 6.2 rules out polynomial semirings `ℕ[t]` for transcendental `t > 0` using Kainrath's polynomial and closes with Question 6.6 (`ques:mixed`), asking whether a positive semiring `S` with `(S, +)` Krull and `S^•` transfer Krull must satisfy `S = ℕ`.

## Counterexample construction

The counterexample (`counterexampleSemiring`) is built by a graded Laurent splitting tower.

1. Define an iterated Laurent polynomial ring tower `TowerRing 0 = ℤ` and `TowerRing (n + 1) = LaurentPolynomial (TowerRing n)`, with canonical inclusions `towerStep n = LaurentPolynomial.C` and `towerLift`. Each `TowerRing n` is a countable unique factorization domain, and every prime of `TowerRing n` stays prime in `TowerRing (n + 1)`. The total prime-factor multiplicity `omega n : TowerRing n → ℕ` therefore stabilizes along the tower.
2. Inductively choose positive real numbers `y_n > 0` transcendental over the countable ring image `towerEmb n (TowerRing n)` (using uncountability of `ℝ`), yielding compatible injective ring homomorphisms `towerEmb n : TowerRing n →+* ℝ`.
3. Enumerate `Σ m, TowerRing m` and build ascending sets `basisSet n ⊆ TowerRing n` and additive submonoids `semiSet n = AddSubmonoid.closure (basisSet n)` starting from `basisSet 0 = {1}`. Whenever step `n` visits a nonzero element `f ∈ semiSet n` with `2 ≤ omega n f`, choose positive nonunits `g, h ∈ TowerRing n` with `f = g * h`, set `coeffFactor g h d = g^d` (`d ≥ 0`) and `h^(-d)` (`d < 0`), and define `basisSet (n + 1) = { T^d * C (coeffFactor g h d * b) | d : ℤ, b ∈ basisSet n }`.
4. Five inductive invariants hold at every stage: `1 ∈ basisSet n` with all basis elements mapping into `(0, ∞)`, `ℤ`-linear independence of `basisSet n`, multiplicative closure of `semiSet n` (via `coeffFactor g h d * coeffFactor g h e = coeffFactor g h (d + e) * f^k`), monotonicity `towerStep n '' basisSet n ⊆ basisSet (n + 1)`, and trivial intersection with ambient units (`u ∈ semiSet n → IsUnit u → u = 1`).
5. Pushing forward to `ℝ` yields a positive subsemiring `counterexampleSemiring` whose additive monoid is free on `counterexampleBasis` (hence has a divisor theory and is Krull) and whose multiplicative monoid admits a surjective length homomorphism `semiringOmega` to `Multiplicative ℕ` with kernel `{1}` in which every element of length at least two splits (hence reduced, half-factorial, and transfer Krull). Because `4 = 2 * 2` has `omega 0 4 = 2`, its splitting step chooses a positive nonunit factorization `4 = g * h` and places `y_n * g` in `counterexampleSemiring \ ℕ`.

## Main results

Every theorem below depends only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no custom axioms, and no `native_decide`.

- `mixed_addKrull_mulTransferKrull_eq_nat_false` (in `MainTheorems.lean`) and `mixedAdditiveKrullMultiplicativeTransferKrull_disproved` (in `Questions.lean`): refutes Question 6.6 (`ques:mixed`) of `arXiv:2611.38692v1`.
- `exists_addFree_mulHalfFactorial_positiveSemiring_ne_nat` (in `MainTheorems.lean`) and `addFreeMulHalfFactorialPositiveSemiringExists_proved` (in `Questions.lean`): proves the stronger statement that there exists a positive semiring `S ≠ ℕ` with `(S, +)` free commutative (and admitting a divisor theory) and `S^•` reduced and half-factorial.
- `exists_addKrull_mulTransferKrull_positiveSemiring_ne_nat` (in `MainTheorems.lean`): explicitly exhibits `counterexampleSemiring` with `IsPositiveSemiring`, `S ≠ ℕ`, `IsKrullMonoid (Multiplicative S)`, and `IsTransferKrull (NonzeroMonoid S)`.

## File inventory

- `Defs.lean`: defines `IsPositiveSemiring`, `NonzeroMonoid`, `IsDivisorHom`, `IsDivisorTheory`, `HasDivisorTheory`, `IsKrullMonoid`, `IsTransferHom`, `IsTransferKrull`, `IsReducedMonoid`, `IsAtomicMonoid`, and `IsHalfFactorial`. Proves the bridge theorems `hasDivisorTheory_of_mulEquiv_free`, `isKrullMonoid_multiplicative_nat`, and `isHalfFactorial_and_isTransferKrull_of_length_hom`.
- `LaurentTower.lean`: proves `laurentPolynomial_isUnit_iff`, `laurentPolynomial_prime_C`, and `laurentPolynomial_uniqueFactorizationMonoid`, builds the iterated UFD tower `TowerRing` with injective positive real embeddings `towerEmb`, defines the tower-invariant prime-factor length `omega`, and proves positive nonunit splitting (`exists_pos_nonunit_factorization`).
- `SplittingConstruction.lean`: builds the graded Laurent splitting tower `(basisSet n, semiSet n)`, proves all five inductive invariants, defines `counterexampleSemiring` and `counterexampleBasis`, constructs the additive free-monoid isomorphism `counterexampleAddEquiv`, and builds `semiringOmega` to prove reducedness, half-factoriality, and the transfer Krull property.
- `Statement.lean`: transparent definitions (`IsPositiveSemiring`, `NonzeroMonoid`, `IsDivisorHom`, `IsDivisorTheory`, `HasDivisorTheory`, `IsKrullMonoid`, `IsTransferHom`, `IsTransferKrull`, `IsReducedMonoid`, `IsAtomicMonoid`, `IsHalfFactorial`) and the 3 closed `Claim.*` propositions.
- `Solution.lean`: public theorems proving all 3 `Claim.*` propositions in 1-to-1 bijection.

## Open follow-up questions (prose record; omitted from `Statement.lean` during consolidation)

- `AlgebraicMixedAdditiveKrullMultiplicativeTransferKrull`: does Question 6.6 hold when every element of `S` is algebraic over `ℚ`?
- `AlgebraicAdditiveTransferKrullMultiplicativeKrull`: Section 6.1 open question of `arXiv:2611.38692v1` asking whether every algebraic element of a positive semiring with transfer Krull additive monoid and Krull multiplicative monoid must lie in `ℕ`.

## Verification commands

Run these commands from the repository root:

```bash
lake build TruthMines
python3 -B tools/verify_lean.py --json TruthMines/Results/TransferKrullPositiveSemirings/*.lean
python3 -B -m mining
python3 -B tools/check_records.py
python3 -B -m unittest discover -s experiments/transfer-krull-positive-semirings -p "test_*.py"
```
