# Three-Variable Rado Boundedness (`minColours a ≤ 16`)

A machine-checked Lean 4 proof that every homogeneous three-variable linear equation
`a₀ x₀ + a₁ x₁ + a₂ x₂ = 0` (`a : Fin 3 → ℤ`) whose coefficients fail Rado's columns condition
admits a **16-colouring** of the positive integers without monochromatic solutions:

```lean
theorem minColours_le_sixteen (a : Fin 3 → ℤ) (ha : ¬ RadoCondition a) :
    minColours a ≤ 16
```

This sharpens the 2006 bound `minColours a ≤ 24` of Jacob Fox and Daniel J. Kleitman
(*On Rado's boundedness conjecture*, J. Combin. Theory Ser. A 113 (2006), 84–100, Theorem 2)
by **8 colours**. Combined with the literature lower bound `minColours ![1, 2, -5] ≥ 4` (Guy,
*Unsolved Problems in Number Theory*, 1994, E14, cited in Fox–Kleitman 2006, p. 2, not formalized
here), this narrows the known range for the sharp homogeneous three-variable threshold
(`max minColours a`, Ben Green's Open Problem 21 / `Green21.green_21.variants.fox_kleitman_sharp`)
from `[4, 24]` to `[4, 16]`, with no small-case enumeration or brute-force search. (Fox–Kleitman's
Problem 1 concerns the general threshold `k(1, 3) ∈ [4, 36]` including inhomogeneous equations,
whose upper bound `36` from their Theorem 3(1) is unchanged.)

## Definitions and Upstream Alignment

`TruthMines.RadoBoundedness.RadoCondition` and `TruthMines.RadoBoundedness.minColours` match
`Green21.RadoCondition` and `Green21.minColours` from `FormalConjectures/GreensOpenProblems/21.lean`
(up to the explicit `(x i : ℤ)` coercion):

- `RadoCondition a`: `∃ I : Finset (Fin k), I.Nonempty ∧ ∑ i ∈ I, a i = 0`.
- `minColours a`: `sInf {r | ∃ col : ℕ → Fin r, ∀ x : Fin k → ℕ, (∀ i, 0 < x i) → (∀ i j, col (x i) = col (x j)) → ∑ i, a i * (x i : ℤ) ≠ 0}`.

The companion theorem `avoidsColoring_sixteen` directly exhibits the witnessing `16`-colouring
`col : ℕ → Fin 16`, and `minColours_le_twentyFour` immediately deduces `minColours a ≤ 24`
(matching the statement of `Green21.green_21.variants.fox_kleitman`, which is currently `sorry` in
upstream `FormalConjectures/GreensOpenProblems/21.lean`).

## Modules

(Internal 3-variable helper lemmas unpack `a : Fin 3 → ℤ` as `(a₁, a₂, a₃)` matching `(a 0, a 1, a 2)`.)

- `TruthMines/RadoBoundedness/Defs.lean`: Core definitions (`RadoCondition`, `AvoidsColoring`,
  `minColours`, `AvoidsThree`, `NonRadoThree`) and invariance lemmas under negation, nonzero
  scaling, and coordinate permutations.
- `TruthMines/RadoBoundedness/PadicColoring.lean`:
  - `cayley_three_coloring`: proper 3-colouring of the Cayley graph of a non-identity element in any
    finite group.
  - `diff_graph_four_coloring`: greedy 4-colouring of `ℕ` avoiding three positive differences.
  - `avoidsThree_of_distinct_vp` (Fox–Kleitman Lemma 4): 4-colouring when the three `p`-adic
    valuations of `a, b, c` are distinct.
  - `avoidsThree_of_two_equal_vp` (3-fold circular strengthening of Fox–Kleitman Lemma 5):
    `M`-colouring (`M ≥ 6`) whenever `0 = v_p(c) < d = v_p(a) = v_p(b)` and
    `3 * v_p(a + b) ≤ (M - 3) * d`.
  - `avoidsThree_of_one_pos_vp` (3-fold circular strengthening of Fox–Kleitman Lemma 6):
    `M`-colouring (`M ≥ 6`) whenever `0 = v_p(a) = v_p(b) ≤ v_p(a + b) < C = v_p(c)` and
    `(M - 3) * v_p(a + b) ≤ (M - 6) * C`.
  - `three_inequalities_of_not_avoids_sixteen`: prime-by-prime aggregation at `M = 16`, proving that
    any coprime non-Rado triple with `¬ AvoidsThree a₁ a₂ a₃ 16` satisfies three exact integer
    product inequalities linking `|aᵢ|`, `|aᵢ + aⱼ|`, and `|a₁ + a₂ + a₃|`.
- `TruthMines/RadoBoundedness/ArchimedeanColoring.lean`: Multi-scale logarithmic `16`-colourings
  `col(n) = ⌊log_R n⌋ mod 16` covering three wide coefficient-ratio regimes:
  - `avoidsThree_arch_one_pos_two_neg`: `a₁ x₁ = a₂ x₂ + a₃ x₃` (`0 < a₁ < a₂ ≤ a₃`) whenever
    `a₂ / a₁ ≥ 11 / 10`.
  - `avoidsThree_arch_two_pos_large_neg`: `a₁ x₁ + a₂ x₂ = c x₃` (`0 < a₁ ≤ a₂`) whenever
    `c / (a₁ + a₂) ≥ 7 / 5`.
  - `avoidsThree_arch_alternating_signs`: `a₁ x₁ + a₃ x₃ = a₂ x₂` (`0 < a₁ < a₂ < a₃`) whenever
    `a₂ / a₁ ≥ 7 / 4` and `a₃ / a₂ ≥ 7 / 5`.
- `TruthMines/RadoBoundedness/MainBound.lean`: Normalization to coprime sorted triples with
  `0 < a₁`, pure `ℕ` algebraic contradictions against the three `p`-adic product inequalities in all
  five remaining regimes, and the top-level theorems `avoidsColoring_sixteen`,
  `minColours_le_sixteen`, and `minColours_le_twentyFour`.
- `TruthMines/RadoBoundedness/FourColours/`: four colours suffice when every coefficient has
  absolute value at most 8 (see [Four colours for small coefficients](#four-colours-for-small-coefficients)).
- `TruthMines/RadoBoundedness/Questions.lean`: Frontier declarations registered for `#frontier`:
  - Settled: `RadoThreeVariableBoundSixteen` (`minColours a ≤ 16`),
    `RadoThreeVariableFourColoursCoeffEight` (`minColours a ≤ 4` for coefficients up to 8).
  - Open: `RadoThreeVariableFourRegularExists` (`∃ a, ¬ RadoCondition a ∧ 5 ≤ minColours a`),
    `RadoThreeVariableBoundFifteen` (`∀ a, ¬ RadoCondition a → minColours a ≤ 15`).

## Proof Architecture

The improvement from `24` to `16` comes from two structural tightenings over Fox–Kleitman (2006):

- **3-fold circular `p`-adic colourings (`PadicColoring.lean`)**: Instead of taking a direct
  product of a valuation colouring with a 3-colouring of `(ℤ / p^{e+1} ℤ)ˣ` (which multiplies the
  palette by 3), we pack the `Fin 3` Cayley colour additively into a circular block colouring
  `n ↦ ((3 * v_p(n)) / A + C₁(u_p(n))) mod M`. This raises the valuation tolerance from
  `L ≤ (⌊M/3⌋ - 1) d` to `3 L ≤ (M - 3) d` (Lemma 5) and from `L ≤ (⌊M/3⌋ - 2) C / (⌊M/3⌋ - 1)`
  to `(M - 3) L ≤ (M - 6) C` (Lemma 6). At `M = 16`, failure at every prime `p` forces
  `13 v_p(a) < 3 v_p(a + b)` in the two-equal-valuation regime and
  `10 v_p(c) < 13 v_p(a + b)` (hence also `10 v_p(c) ≤ 13 v_p(a + b + c)`) in the
  one-positive-valuation regime. Multiplying across all primes yields three exact integer product
  inequalities with exponents `(10, 10, 20)`, `(2, 2, 1)`, and `(0, 13, 13)` on
  `(|a₁|, |a₂|, |a₃|)`.
- **Multi-scale logarithmic 16-colourings (`ArchimedeanColoring.lean`)**: Choosing the logarithmic
  base `R > 1` adaptively (including overlapping covering families `R ∈ [R₁, R₂]` with step `+16`
  in the exponent) eliminates all triples outside narrow bounded-ratio bands in the three
  non-subadditive mixed-sign configurations.
- **Zero-exception integer contradictions (`MainBound.lean`)**: In the sub-additive two-positive
  regime (`a₁ + a₂ > |a₃|`), the entire range is closed directly by the low-degree prime-product
  inequality and AM–GM (`4 |a₂ + a₃| |a₁ + a₂ + a₃| ≤ a₁²` and
  `4 |a₁ + a₃| |a₁ + a₂ + a₃| ≤ a₂²`). Every remaining bounded-ratio band contradicts one of the
  other two prime-product inequalities by exact integer arithmetic.

## Four Colours for Small Coefficients

No non-regular equation with coefficients up to 8 is 4-regular:

```lean
theorem avoidsColoring_four_of_coeff_le_eight (a : Fin 3 → ℤ) (hb : ∀ i, a i ≠ 0 ∧ |a i| ≤ 8)
    (ha : ¬ RadoCondition a) : AvoidsColoring a 4

theorem minColours_le_four_of_coeff_le_eight (a : Fin 3 → ℤ) (hb : ∀ i, a i ≠ 0 ∧ |a i| ≤ 8)
    (ha : ¬ RadoCondition a) : minColours a ≤ 4
```

The colourings come from the search in
[experiments/rado-three-variable-lower](../../experiments/rado-three-variable-lower/README.md).
The modules under `TruthMines/RadoBoundedness/FourColours/`:

- `Basic.lean`: `FourGood a b c`, four colours for `a x + b y = c z`, and bookkeeping lemmas.
- `PadicClass.lean`: colourings by the class `(v_p(n) mod m, (n / p ^ v_p(n)) mod p ^ k)` with a
  colour table. `padicCheck` is a `Bool`-valued test on the table, and
  `padicColour_not_monochromatic` proves that a table passing the test has no monochromatic
  positive solution. The test is evaluated by Lean's kernel (`decide +kernel`).
- `LogClass.lean`: the four equations `3x + 6y = z`, `7x + 8y = z`, `x + 2y = 6z` and
  `x + 8y = 3z`, coloured by `Nat.log R n mod M` with `R ∈ {2, 3, 7}`.
- `Certificates.lean`: one theorem `fourGood_a_b_c` for each of the 187 equations with
  `1 ≤ a ≤ b ≤ 8`, `1 ≤ c ≤ 8`, `gcd(a, b, c) = 1` that are not regular. The file is written by
  `experiments/rado-three-variable-lower/gen_lean.py`.
- `Main.lean`: the reduction of an arbitrary coefficient triple to that list (sign, order, common
  factor) and the two theorems above.

## Scope and Prior-Art Check

- **What is settled**: The uniform upper bound `minColours a ≤ 16` over `ℕ_{>0}` for all non-Rado
  3-variable homogeneous equations (`RadoThreeVariableBoundSixteen`), together with the immediate
  corollary `minColours_le_twentyFour` (`minColours a ≤ 24`, proving the statement of
  `Green21.green_21.variants.fox_kleitman`, which is currently `sorry` upstream). Note that Fox
  and Kleitman's Theorem 2 proved 24-colourability of the positive integers (and even the nonzero
  rationals), whereas the logarithmic colourings in `ArchimedeanColoring.lean` colour `ℕ_{>0}`,
  matching `Green21.minColours`. For coefficients of absolute value at most 8, four colours
  suffice (`RadoThreeVariableFourColoursCoeffEight`), so no such equation is 4-regular.
- **What remains open**: Determining the exact sharp homogeneous bound in `[4, 16]` asked in
  `Green21.green_21.variants.fox_kleitman_sharp`, including whether any non-Rado homogeneous
  3-variable equation is 4-regular (`minColours a ≥ 5`) and whether `minColours a ≤ 15` holds
  universally. The lower bound `4` is cited from Fox–Kleitman (2006, p. 2, citing Guy 1994, E14)
  and is not formalized in Lean here. Fox–Kleitman's Problem 1 concerns the general threshold
  `k(1, 3) ∈ [4, 36]` including inhomogeneous equations, whose upper bound `36` is unchanged.
- **Prior-art check (`2026-12-01` UTC)**: Checked via `tools/check_prior_art.py` for
  `Green21.green_21.variants.fox_kleitman_sharp` and
  `"Rado boundedness conjecture three variables Fox Kleitman"` (`upstream_prs_issues`,
  `github_issues`, `github_repositories`, `github_code`, `palomar`, `lefttosolve`, `arxiv` all `ok`;
  `openalex` returned transient HTTP 503/429), supplemented by direct inspection of Fox–Kleitman
  (2006) and web literature searches. Only raw problem-list mirrors of Ben Green's Open Problem 21
  (all still citing the 2006 bound `24`) appeared; no public proof or Lean 4 formalization improving
  `24` was found. Because OpenAlex was rate-limited, re-verify bibliographic indices before external
  publication; zero hits in public indices never rules out unpublished or unindexed work.

## Reproduce

```sh
lake build TruthMines
python3 -B tools/check_records.py
python3 tools/verify_lean.py --json TruthMines/RadoBoundedness/Defs.lean
python3 tools/verify_lean.py --json TruthMines/RadoBoundedness/PadicColoring.lean
python3 tools/verify_lean.py --json TruthMines/RadoBoundedness/ArchimedeanColoring.lean
python3 tools/verify_lean.py --json \
  --theorem TruthMines.RadoBoundedness.avoidsColoring_sixteen \
  --theorem TruthMines.RadoBoundedness.minColours_le_sixteen \
  --theorem TruthMines.RadoBoundedness.minColours_le_twentyFour \
  TruthMines/RadoBoundedness/MainBound.lean
python3 tools/verify_lean.py --json \
  --theorem TruthMines.RadoBoundedness.radoThreeVariableBoundSixteen_proved \
  --theorem TruthMines.RadoBoundedness.radoThreeVariableFourColoursCoeffEight_proved \
  TruthMines/RadoBoundedness/Questions.lean
python3 tools/verify_lean.py --json \
  --theorem TruthMines.RadoBoundedness.avoidsColoring_four_of_coeff_le_eight \
  --theorem TruthMines.RadoBoundedness.minColours_le_four_of_coeff_le_eight \
  TruthMines/RadoBoundedness/FourColours/Main.lean
printf "import TruthMines\n#frontier\n" | lake env lean --stdin
```
