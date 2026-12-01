# Composite `k`-ary Legendre pairs and Theorem 5

A machine-checked Lean 4 resolution of the composite-`k` bordering question raised on page 8 of Ilias S. Kotsireas, Huaning Liu, and Arne Winterhof, *"$k$-ary Legendre pairs"* (`arXiv:2611.31067v1`, November 2026), for two main infinite families of alphabets:

- **All prime powers (`k = p ^ e` and `k = 2 ^ a`)**:
  - `odd_prime_pow_theoremFive_and_butsonHadamard` generalizes Theorem 1, Theorem 4 (sequence sums), and Corollary 6 from odd primes `p` to every odd prime power `p ^ e` (`e ≥ 1`), proving `p ∣ ℓ + 1`, automatic satisfaction of Theorem 5 (Part I) after `k`-ary scaling, and existence of a Butson Hadamard matrix `H(2 p^e, 2ℓ + 2)`.
  - `two_pow_butsonHadamard` proves that even length forces `a ≥ 2` and every `(2 ^ a)`-ary Legendre pair (`a ≥ 1`) yields `H(2^a, 2ℓ + 2)`.
- **All `k = 2 ^ a * m` with `m` odd and `-1 ∈ ⟨2⟩ (mod m)`**:
  - `negOneInTwoSubgroup_odd_theoremFive_and_butsonHadamard` and `negOneInTwoSubgroup_even_theoremFive_and_butsonHadamard` prove that Theorem 5 holds automatically after `k`-ary scaling (and swapping components when `4 ∣ k`), yielding `H(2k, 2ℓ + 2)` for odd `k` and `H(k, 2ℓ + 2)` for even `k`.
- **Complete coverage below `14` and algebraic boundary witnesses**:
  - `butsonHadamard_of_lt_fourteen` covers every alphabet `2 ≤ k < 14`, including all composite alphabets `k ∈ {4, 6, 8, 9, 10, 12}` (over `[2, 60]`, the companion script `experiments/kary-legendre-pairs/verify_structure.py` checks that these criteria cover 45 of 59 values, leaving 14 boundary alphabets starting at `14` and `15`).
  - `norm_two_barrier_witnesses` exhibits elements of squared modulus `2` in `ℤ[ζ_14]` and `ℤ[ζ_15]` (showing that the odd / twice-odd Frobenius nonexistence theorem does not apply there; `ℤ[ζ_14] = ℤ[ζ_7]` already contains `β_7`, while `k = 7` is settled by the odd prime-power reduction) and nonstandard norm-`2` elements in `ℤ[ζ_28]` and `ℤ[ζ_60]` (rings satisfying `4 ∣ k` and containing `i`) that do not lie in `(1 + i) ⟨w⟩` for any root of unity `w` of any positive order.

## Definitions and paper alignment

The core definitions in `TruthMines/KaryLegendrePairs/Defs.lean` follow Sections 1 to 3 of `arXiv:2611.31067v1`:

- `primRoot m`: canonical primitive `m`-th root of unity `exp(2πi / m)`.
- `IsKary k A`: every entry of `A : ZMod ℓ → ℂ` satisfies `A j ^ k = 1`.
- `paf A s`: periodic autocorrelation `∑ j : ZMod ℓ, A j * star (A (j + s))`.
- `seqSum A`: sequence sum `∑ j : ZMod ℓ, A j`.
- `IsKaryLegendrePair k A B`: both sequences are `k`-ary and `paf A s + paf B s = -2` for all `s ≠ 0`.
- `IsButsonHadamard m n H`: an `n × n` matrix with `m`-th root-of-unity entries satisfying `H * Hᴴ = n • 1`.
- `borderOddZ`, `borderOddW`, `borderEvenX`, `borderEvenY`: the bordering coordinates (7) and (8) of Theorem 5.

## Modules

- `TruthMines/KaryLegendrePairs/Defs.lean`: Core definitions, scaling and swap symmetries, Lemma 2 (`IsKaryLegendrePair.sum_normSq_eq_two`), and border coordinate identities (9) and (10).
- `TruthMines/KaryLegendrePairs/ButsonConstruction.lean`: Circulant matrix algebra (`circulant`), Theorem 5 (`exists_butsonHadamard_of_border`, `exists_butsonHadamard_odd_of_border`, `exists_butsonHadamard_even_of_border`), and the exact algebraic characterization of the border conditions under `k`-ary scaling:
  - `exists_scale_borderOdd_of_roots` and `exists_scale_borderEven_of_roots`: whenever `(|α|², |β|²) = (1, 1)`, a `k`-ary scaling satisfies Theorem 5.
  - `not_borderOdd_of_zero_left` and `not_borderEven_of_zero_left_of_not_dvd_four`: for any `β : ℂ`, when `α = 0` and `4 ∤ k`, no `k`-ary scaling satisfies Theorem 5.
  - `exists_scale_borderEven_of_zero_one_add_I` and `borderEven_of_zero_left_iff`: for any `β : ℂ`, when `α = 0` and `4 ∣ k`, a `k`-ary scaling satisfies Theorem 5 (Part II) if and only if `β ∈ (1 + i) ⟨ζ_k⟩`.
- `TruthMines/KaryLegendrePairs/CyclotomicBalance.lean`: The cyclotomic ring `cycloRing k := Algebra.adjoin ℤ {primRoot k}`, Galois preservation of `IsKaryLegendrePair` (`IsKaryLegendrePair.map_algHom`), conjugate balance equality (`galois_normSq_le_two`, proving `‖σ α‖² + ‖σ β‖² = 2`), Lemma 3 (`normSq_seqSum_cases`, forcing `(|α|², |β|²) ∈ {(0, 2), (1, 1), (2, 0)}`), and Kronecker's theorem in `ℤ[ζ_k]` (`kronecker_cycloRing`).
- `TruthMines/KaryLegendrePairs/NormTwoObstruction.lean`:
  - `NegOneInTwoSubgroup m`: `∃ r, (2 : ZMod m) ^ r = -1`.
  - `two_dvd_of_two_dvd_normSq_odd`, `no_norm_two_of_odd_negOneInTwoSubgroup`, and `no_norm_two_of_two_mul_odd_negOneInTwoSubgroup`: elementary Frobenius mod-2 proof that `ℤ[ζ_m]` and `ℤ[ζ_{2m}]` contain no element of squared modulus `2` when `m` is odd and `-1 ∈ ⟨2⟩ (mod m)`.
  - `norm_two_eq_one_add_I_mul_root_of_dvd_four`: `(1 - ζ_{2^a})`-descent and induction showing that every norm-2 element of `ℤ[ζ_{2^a m}]` (`a ≥ 2`, `m` odd, `-1 ∈ ⟨2⟩ (mod m)`) lies in `(1 + i) ⟨ζ_{2^a m}⟩`.
  - `odd_prime_pow_length_congr`, `odd_prime_pow_seqSum_neg_root`, and `two_pow_seqSum_cases`: reduction homomorphisms modulo `1 - ζ_{p^e}` and `1 - ζ_{2^a}` generalizing Theorems 1 and 4 to all prime powers.
  - `exists_nonstandard_norm_two_of_seven_dvd` and `exists_nonstandard_norm_two_of_fifteen_dvd`: explicit cyclotomic witnesses `β_7 = ζ_7 + ζ_7^2 + ζ_7^4` and `β_{15} = 1 + ζ_3^2 + ζ_5^2 + ζ_5^3` of squared modulus `2` that do not equal `(1 + i) w` for any root of unity `w` of any positive order.
- `TruthMines/KaryLegendrePairs/MainTheorems.lean`: Top-level theorems `odd_prime_pow_theoremFive_and_butsonHadamard`, `two_pow_butsonHadamard`, `negOneInTwoSubgroup_odd_theoremFive_and_butsonHadamard`, `negOneInTwoSubgroup_even_theoremFive_and_butsonHadamard`, `butsonHadamard_of_lt_fourteen`, and `norm_two_barrier_witnesses`.
- `TruthMines/KaryLegendrePairs/Questions.lean`: Frontier declarations registered for `#frontier`:
  - Settled: `OddPrimePowLegendreButson`, `NegOneInTwoSubgroupLegendreButson`.
  - Open: `FourteenAryZeroSumLegendrePairExists`, `CompositeKaryTheoremFiveAlwaysHolds`, `TernaryLegendrePairAllAdmissibleLengths`.

## Proof architecture

The paper leaves open whether the border coordinates of Theorem 5 are automatically roots of unity for general composite `k`. The proof separates the question into two algebraic regimes via Lemma 3 (`normSq_seqSum_cases`):

1. **Balanced sums `(|α|², |β|²) = (1, 1)`**: Kronecker's theorem in `ℤ[ζ_k]` forces `α` and `β` to be roots of unity (`2k`-th for odd `k`, `k`-th for even `k`). A direct `k`-ary scaling then normalizes `α` and `β` so that Theorem 5 holds for every `k ≥ 2`.
2. **Unbalanced sums `(|α|², |β|²) ∈ {(0, 2), (2, 0)}`**: Bordering succeeds under `k`-ary scaling if and only if `4 ∣ k` and the norm-2 sum lies in `(1 + i) ⟨ζ_k⟩`.
   - For odd prime powers `k = p ^ e`, evaluating at `ζ ↦ 1` in `ZMod p` (valid since `Φ_{p^e}(1) = p`) forces `|α|² ≡ |β|² ≡ 1 (mod p)` and `p ∣ ℓ + 1`, ruling out `(0, 2)` and `(2, 0)` even when `-1 ∉ ⟨2⟩ (mod p)` (such as `k = 7, 49`).
   - For `k = 2 ^ a * m` with `m` odd and `-1 ∈ ⟨2⟩ (mod m)`, the Frobenius automorphism `x ↦ x^(2^r)` on `(ZMod 2)[X] / (Φ_m)` agrees with complex conjugation `ζ_m ↦ ζ_m⁻¹`. Because `Φ_m` is separable over `𝔽_2` for odd `m`, `β * star β ≡ 0 (mod 2)` forces `2 ∣ β` in `ℤ[ζ_m]`, which contradicts `β * star β = 2`. This eliminates `(0, 2)` when `a ∈ {0, 1}`. When `a ≥ 2`, descending modulo `π = 1 - ζ_{2^a}` in the `ℤ[ζ_m]`-basis `{1, ζ_{2^a}, ..., ζ_{2^a}^{2^{a-1} - 1}}` and inducting on `a` forces `(1 + i) ∣ β`, hence `β ∈ (1 + i) ⟨ζ_k⟩`.

## Scope and prior-art check

- **What is settled**: Automatic satisfaction of Theorem 5 and existence of the resulting Butson Hadamard matrix for all odd prime powers `k = p ^ e`, all powers of two `k = 2 ^ a`, and all composite `k = 2 ^ a * m` with `m` odd and `-1 ∈ ⟨2⟩ (mod m)`, covering every `2 ≤ k < 14` (and 45 of 59 values in `[2, 60]`, verified in `experiments/kary-legendre-pairs/verify_structure.py`). Explicit witnesses in `ℤ[ζ_14]`, `ℤ[ζ_15]`, `ℤ[ζ_28]`, and `ℤ[ζ_60]` show where the Frobenius nonexistence and `(1 + i) ⟨ζ_k⟩` classification arguments cease to apply.
- **What remains open**: Whether any `k`-ary Legendre pair achieves `(|α|², |β|²) = (0, 2)` at the remaining boundary alphabets `k ∈ {14, 15, 21, 28, 30, 35, ...}` where `-1 ∉ ⟨2⟩ (mod k_odd)` and `k` is not a prime power (smallest open case registered as `FourteenAryZeroSumLegendrePairExists`, universal statement as `CompositeKaryTheoremFiveAlwaysHolds`). Conjecture 10 of `arXiv:2611.31067v1` (existence of ternary Legendre pairs for every `ℓ ≡ 2 (mod 3)`) is also recorded as open (`TernaryLegendrePairAllAdmissibleLengths`).
- **Prior-art check (`2026-12-01` UTC)**: Recorded in `experiments/kary-legendre-pairs/prior-work.md` via `tools/check_prior_art.py` across all eight venues (`upstream_prs_issues`, `github_issues`, `github_repositories`, `github_code`, `palomar`, `lefttosolve`, `arxiv`, `openalex`, all `ok`). Matched external items:
  - Ternary (`k = 3`) concrete lengths (`ℓ = 35, 38, 41, 44`): `laughingbear/ternary-legendre-pairs`, `michaelhamor/ternary-legendre-pair-38`, `Mike-Cannon/ternary-legendre-pairs`, `KenWuqianghao/kenwu-lab`, and `the-omega-institute/trureturing#34556`.
  - Raw definitions or problem catalog entries: `rainwangphy/aftd-platform` (`IsKArySequence.lean`, `IsKAryLegendrePair.lean`) and `cole-dexter/research` (`targets_nonoeis.json`, unclaimed entry for `arxiv-2611.31067`).
  - `lefttosolve2/open-math-agents` PRs: `#43992` (closed; formalizes Conjecture 10 for ternary Legendre pairs), `#129444` (open; `arxiv-2611.31067.R1` ternary reduction), and `#113189` (open; title and body report `"Verified reduction arxiv-2611.31067.R1"`; its file diff returned HTTP 422/502 via the GitHub PR API and was not directly read).
  - No external proof or Lean 4 formalization of the composite-`k` Theorem 5 structure theorems appeared in the checked sources.

## Reproduce

```sh
lake build TruthMines
python3 -B tools/check_records.py
python3 experiments/kary-legendre-pairs/verify_structure.py
python3 -m unittest experiments/kary-legendre-pairs/test_verify_structure.py -v
python3 tools/verify_lean.py --json TruthMines/KaryLegendrePairs/Defs.lean
python3 tools/verify_lean.py --json TruthMines/KaryLegendrePairs/ButsonConstruction.lean
python3 tools/verify_lean.py --json TruthMines/KaryLegendrePairs/CyclotomicBalance.lean
python3 tools/verify_lean.py --json TruthMines/KaryLegendrePairs/NormTwoObstruction.lean
python3 tools/verify_lean.py --json \
  --theorem TruthMines.KaryLegendrePairs.odd_prime_pow_theoremFive_and_butsonHadamard \
  --theorem TruthMines.KaryLegendrePairs.two_pow_butsonHadamard \
  --theorem TruthMines.KaryLegendrePairs.negOneInTwoSubgroup_odd_theoremFive_and_butsonHadamard \
  --theorem TruthMines.KaryLegendrePairs.negOneInTwoSubgroup_even_theoremFive_and_butsonHadamard \
  --theorem TruthMines.KaryLegendrePairs.butsonHadamard_of_lt_fourteen \
  --theorem TruthMines.KaryLegendrePairs.norm_two_barrier_witnesses \
  TruthMines/KaryLegendrePairs/MainTheorems.lean
python3 tools/verify_lean.py --json \
  --theorem TruthMines.KaryLegendrePairs.oddPrimePowLegendreButson_proved \
  --theorem TruthMines.KaryLegendrePairs.negOneInTwoSubgroupLegendreButson_proved \
  TruthMines/KaryLegendrePairs/Questions.lean
printf "import TruthMines\n#frontier\n" | lake env lean --stdin
```
