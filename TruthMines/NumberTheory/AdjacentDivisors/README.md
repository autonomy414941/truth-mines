# Least preimages of OEIS A251758 (`adjacentDivisorRatio`)

For an integer `n ≥ 2` with sorted positive divisors `1 = d₀ < d₁ < ⋯ < dₖ = n`, OEIS A251758 defines

```text
a(n) = floor(n^2 / sum_{i=0}^{k-1} d_i * d_{i+1}).
```

This directory preserves the Lean 4 formalization of least-preimage theorems for `a`, including the exact statement of `OeisA251758.conjecture` (`m = 8`) from [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/OEIS/251758.lean`, rev `d0fda0934a9d758a213534fe0c14936c4386f777`). Robert G. Wilson v posed the least-preimage question for `m = 8` on December 18, 2014. The package uses a narrow Mathlib statement layer and a common kernel proof engine, covering every integer `m ∈ {1..29}` (including the 23-digit least preimage for `m = 24`) and two infinite prime families. The remaining open questions are recorded in prose only.

Note on prior art (this is not a new or first solution): although `FormalConjectures/OEIS/251758.lean` at rev `d0fda093` still carries `@[category research open]`, prior public solutions and extensions already exist:
- Unmerged upstream PR [`google-deepmind/formal-conjectures#8297`](https://github.com/google-deepmind/formal-conjectures/pull/8297) (`pablodrake`, 2026-11-25) links a sorry-free, standard-axiom Lean 4 proof of `OeisA251758.conjecture` (`m = 8`).
- A 2026-11-27 comment by `levzzz5154` on PR #8297 links an independent sorry-free Lean 4 proof (`DivisorAdj.first_eight`), least-preimage results for `1..150` (which already cover `m = 24` and all `m ∈ {1..29}`), and verification of Robert G. Wilson v's consecutive-primorial assertion up to `k ≤ 400,000`.
- Earlier non-Lean computational discussion also appeared in `the-omega-institute/trureturing#12805` (2026-10-04).

This is a preserved formalization, not a priority claim. The original Truth Mines proofs were authored by tomato414941 ([original proof](https://github.com/tomato414941/truth-mines/commit/6ae0e2ca9bb71d667371c546a4d7f9e6f1295bb4) and [m = 24 extension](https://github.com/tomato414941/truth-mines/commit/0ff1b32d504e37531757f7c36a3d2a12bdbb7bfe)). The subsequent [consolidation](https://github.com/tomato414941/truth-mines/pull/1459) and concept migration by autonomy414941 preserve the original proof and its attribution. The current `Statement.lean`, `Theorem.lean`, and `Proof/LeastPreimages.lean` retain the kernel proofs and the bridge to unmodified upstream files.

## Modules

- `TruthMines/NumberTheory/AdjacentDivisors/Statement.lean`: Imports narrow Mathlib prime-counting and order lemmas, defines `adjacentDivisorRatio` (definitionally identical to `OeisA251758.a`), `IsLeastNat`, `IsPrime`, `kthPrimorial`, and all 14 headline claims.
- `TruthMines/NumberTheory/AdjacentDivisors/Proof/LeastPreimages.lean`: Imports the Statement, uses standard Lean axioms only, proves the general smooth-reciprocal Euler-product bound (`smooth_reciprocal_bound` and `least_preimage_of_certs`), and proves:
  - `adjacentDivisorRatio_le_of_dvd`: `adjacentDivisorRatio n ≤ d` for every divisor `d ≥ 2` of `n`.
  - `least_preimage_prime`: for every prime `p`, the least `x ≥ 2` with `a(x) = p` is `p`.
  - `least_preimage_prime_pred`: for every prime `p ≥ 5`, the least `x ≥ 2` with `a(x) = p - 1` is `p^2` (sharp: `p = 3` gives `a(2) = 2 < 9`).
  - `least_preimage_1`: least `x ≥ 2` with `a(x) = 1` is `4`.
  - Composite primorial-ratio least preimages via `least_preimage_of_certs`:

| Value `m` | Least preimage `n` | Prime factorization | Theorem |
| ---: | ---: | :--- | :--- |
| 8 | `35336848261` | `11 · 13 · 17 · 19 · 23 · 29 · 31 · 37` | `least_preimage_8` |
| 9 | `2431` | `11 · 13 · 17` | `least_preimage_9` |
| 14 | `6678671` | `17 · 19 · 23 · 29 · 31` | `least_preimage_14` |
| 15 | `7429` | `17 · 19 · 23` | `least_preimage_15` |
| 20 | `31367009` | `23 · 29 · 31 · 37 · 41` | `least_preimage_20` |
| 21 | `20677` | `23 · 29 · 31` | `least_preimage_21` |
| 24 | `14422893781144475428099` | `29 · 31 · 37 · 41 · 43 · 47 · 53 · 59 · 61 · 67 · 71 · 73 · 79` | `least_preimage_24` |
| 25 | `146078888479` | `29 · 31 · 37 · 41 · 43 · 47 · 53` | `least_preimage_25` |
| 26 | `1363783` | `29 · 31 · 37 · 41` | `least_preimage_26` |
| 27 | `33263` | `29 · 31 · 37` | `least_preimage_27` |

- `TruthMines/NumberTheory/AdjacentDivisors/Theorem.lean`: Publicly imports the Statement and internally imports the proof module. Proves all 14 transparent `Claim.*` propositions, including `leastPreimageEightPrimorialQuotient_proved` (the exact Mathlib `IsLeast` statement) using the private arithmetic identity `kthPrimorial_12_div_primeCounting'_8`. No frontier registrations are present.

## Proof idea

Divisor reversal `d ↦ x / d` turns `s(x) / x^2` into the adjacent reciprocal sum `∑ 1 / (d_i * d_{i+1})`.

1. If `x` has any proper divisor `p ≤ m`, the last term `d_{k-1} * x ≥ (x / p) * x` forces `a(x) ≤ p ≤ m`, and strictness (`< m`) eliminates every prime factor `p ≤ m`.
2. If every prime factor of `x` is at least `m + 1` and `x < ∏_{q ∈ Q_full} q` (where `Q_full` is a consecutive prime block starting at the first prime `≥ m + 1`), then `x` has strictly fewer distinct prime factors than `Q_full`.
3. Shifting each prime factor of `x` downward to the corresponding prime in `Q = Q_full.init` is injective on divisors and lowers every order statistic, increasing `∑ 1 / (d_i * d_{i+1})`.
4. Enlarging the shifted divisor set to include all `Q`-smooth numbers below a finite cutoff `nextSmooth`, then bounding the remaining `Q`-smooth tail additively in nonnegative rationals by the finite geometric-series Euler product `∏_{q ∈ Q} q^2 / (q^2 - 1)`, yields `s(x) / x^2 < 1 / (m + 1)` and hence `m < a(x)`.

## Open questions (prose only)

Together, the theorems above settle every `m ∈ {1..29}`, including `m = 24`. The gateway has 14 proved headline claims; the two questions below are preserved as prose and are not registered claims.

- `TruthMines.NumberTheory.AdjacentDivisors.AdjacentDivisorRatioSurjective`: is every integer `m ≥ 1` attained by `adjacentDivisorRatio` on `x ≥ 2`? (Because `p - inf_{p-rough}(x^2 / s(x)) ~ c · p / log p`, proving surjectivity across all prime gaps `p - p_prev` requires an explicit prime-gap bound tighter than `o(p / log p)`.)
- `TruthMines.NumberTheory.AdjacentDivisors.SquarefreeLeastPreimageAwayFromPrimePred`: outside `m = 1` (`4`) and `m = p - 1` (`p^2` for primes `p ≥ 5`), is every least preimage squarefree? (Computational checks over all `x ≤ 300,000` and over 58,000+ consecutive prime blocks up to `p ≤ 250,000` for `k ≤ 8` and `p ≤ 2,000` for `k ≤ 15` found no counterexample.)

## Reproduce

```sh
lake build TruthMines.NumberTheory.AdjacentDivisors.Proof.LeastPreimages TruthMines.NumberTheory.AdjacentDivisors.Theorem
python3 tools/verify_lean.py --compiled --require-compiled --json TruthMines/NumberTheory/AdjacentDivisors/Statement.lean TruthMines/NumberTheory/AdjacentDivisors/Proof/LeastPreimages.lean TruthMines/NumberTheory/AdjacentDivisors/Theorem.lean
```

### Upstream `formal-conjectures` kernel bridge check

To verify that `leastPreimageEightPrimorialQuotient_proved` settles the unmodified upstream declaration `OeisA251758.conjecture` in `google-deepmind/formal-conjectures` (rev `d0fda0934a9d758a213534fe0c14936c4386f777`) without relying on textual comparison:

1. Check out `google-deepmind/formal-conjectures` at `d0fda0934a9d758a213534fe0c14936c4386f777`, run `lake exe cache get`, and build `FormalConjectures.OEIS.«251758»`.
2. Add a local `[[require]]` for `TruthMines` in the temporary `formal-conjectures` checkout, run `lake update TruthMines`, and build `TruthMines.NumberTheory.AdjacentDivisors.Theorem` (leaving `FormalConjectures/OEIS/251758.lean` and `FormalConjecturesForMathlib/Data/Nat/Prime/Nth.lean` unmodified).
3. Check a bridge file importing both unmodified modules:

```lean
import FormalConjectures.OEIS.«251758»
import TruthMines.NumberTheory.AdjacentDivisors.Theorem

set_option autoImplicit false

private theorem a_eq_adjacentDivisorRatio (n : ℕ) :
    OeisA251758.a n = TruthMines.NumberTheory.AdjacentDivisors.adjacentDivisorRatio n := by
  unfold OeisA251758.a TruthMines.NumberTheory.AdjacentDivisors.adjacentDivisorRatio
  congr!

private theorem kthPrimorial_eq (k : ℕ) :
    Nat.kthPrimorial k = TruthMines.NumberTheory.AdjacentDivisors.kthPrimorial k :=
  rfl

theorem upstream_conjecture_proved :
    IsLeast {x : ℕ | 2 ≤ x ∧ OeisA251758.a x = 8}
      (Nat.kthPrimorial 12 / Nat.kthPrimorial (Nat.primeCounting' 8)) := by
  have h := TruthMines.NumberTheory.AdjacentDivisors.leastPreimageEightPrimorialQuotient_proved
  unfold TruthMines.NumberTheory.AdjacentDivisors.Claim.leastPreimageEightPrimorialQuotient_proved at h
  unfold TruthMines.NumberTheory.AdjacentDivisors.LeastPreimageEightPrimorialQuotient at h
  simpa only [a_eq_adjacentDivisorRatio, kthPrimorial_eq] using h
```

4. Audit `upstream_conjecture_proved` with `python3 <truth-mines>/tools/verify_lean.py --json --theorem upstream_conjecture_proved BridgeProof.lean` (verifies only standard axioms `[propext, Classical.choice, Quot.sound]`), and compare `(← getConstInfo ``OeisA251758.conjecture).type` against `(← getConstInfo ``upstream_conjecture_proved).type` in `Lean.Meta` (both kernel `Expr` equality `==` and `Meta.isDefEq` evaluate to `true`).

## Consolidation Note

Migrated from `TruthMines/AdjacentDivisors/` via `TruthMines/Results/AdjacentDivisors/` to `TruthMines/NumberTheory/AdjacentDivisors/` (`Statement.lean` + `Theorem.lean` + `Proof/LeastPreimages.lean`). The two unproved retired open-question definitions (`AdjacentDivisorRatioSurjective` and `SquarefreeLeastPreimageAwayFromPrimePred`) are omitted from `Statement.lean` and preserved in prose above.
