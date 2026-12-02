# Three-Variable Rado Boundedness (`minColours a ≤ 12`)

A machine-checked Lean 4 proof that every homogeneous three-variable linear equation
`a₀ x₀ + a₁ x₁ + a₂ x₂ = 0` (`a : Fin 3 → ℤ`) whose coefficients fail Rado's columns condition
admits a **12-colouring** of the positive integers without monochromatic solutions:

```lean
theorem minColours_le_twelve (a : Fin 3 → ℤ) (ha : ¬ RadoCondition a) :
    minColours a ≤ 12
```

This **halves** the 2006 bound `minColours a ≤ 24` of Jacob Fox and Daniel J. Kleitman
(*On Rado's boundedness conjecture*, J. Combin. Theory Ser. A 113 (2006), 84–100, Theorem 2) and
improves the earlier 16-colour bound (`minColours_le_sixteen`, now deduced as a one-line corollary)
by 4 colours. Combined with the literature lower bound `minColours ![1, 2, -5] ≥ 4` (Guy,
*Unsolved Problems in Number Theory*, 1994, E14, cited in Fox–Kleitman 2006, Section 1, not
formalized here), this narrows the known range for the sharp homogeneous three-variable threshold
(`max minColours a`, Ben Green's Open Problem 21 / `Green21.green_21.variants.fox_kleitman_sharp`)
from `[4, 24]` (previously `[4, 16]`) to **`[4, 12]`**, with no small-case enumeration or
brute-force search. (Fox–Kleitman's Problem 1 concerns the general threshold `k(1, 3) ∈ [4, 36]`
including inhomogeneous equations, whose upper bound `36` from their Theorem 3(1) is unchanged.)
A computation with checked certificates, outside Lean, raises the lower end to 5: the equation
`3x + 6y = 11z` is 4-regular
([experiments/rado-three-variable-lower](../../experiments/rado-three-variable-lower/README.md)),
so the range is `[5, 12]`.

Moreover (as an unformalized heuristic remark within the linear prime-by-prime large-valuation
framework), `M = 12` is the exact degree-balance cutoff for prime-product inequalities of the form
`∏ |aᵢ|^{αᵢ} ≤ |a₁ + a₂|^{β₁₂} |a₁ + a₃|^{β₁₃} |a₂ + a₃|^{β₂₃} |a₁ + a₂ + a₃|^{γ}` (with
non-negative exponents, not all `αᵢ = 0`) deduced prime-by-prime from the failure of the 3-fold
circular Lemmas 5 and 6: summing the six valuation-pattern constraints at palette size `M` forces
`3 · deg(RHS) ≥ (12 / (M - 3) + (M - 3) / (M - 6)) · deg(LHS)`. At `M = 12`,
`12/9 + 9/6 = 17/6 < 3`, so homogeneous and super-homogeneous (`deg(RHS) ≤ deg(LHS)`)
prime-product inequalities still exist (reaching `18 > 17` in `Q_sym`); at `M = 11`,
`12/8 + 8/5 = 31/10 > 3`, so no such inequality with `deg(RHS) ≤ deg(LHS)` exists from these
3-fold circular `p`-adic lemmas alone.

## Definitions and Upstream Alignment

`TruthMines.RadoBoundedness.RadoCondition` and `TruthMines.RadoBoundedness.minColours` match
`Green21.RadoCondition` and `Green21.minColours` from `FormalConjectures/GreensOpenProblems/21.lean`
(up to the explicit `(x i : ℤ)` coercion):

- `RadoCondition a`: `∃ I : Finset (Fin k), I.Nonempty ∧ ∑ i ∈ I, a i = 0`.
- `minColours a`: `sInf {r | ∃ col : ℕ → Fin r, ∀ x : Fin k → ℕ, (∀ i, 0 < x i) → (∀ i j, col (x i) = col (x j)) → ∑ i, a i * (x i : ℤ) ≠ 0}`.

The companion theorem `avoidsColoring_twelve` directly exhibits the witnessing `12`-colouring
`col : ℕ → Fin 12`, while `minColours_le_fifteen`, `avoidsColoring_sixteen`,
`minColours_le_sixteen`, and `minColours_le_twentyFour` follow immediately as corollaries
(`minColours_le_twentyFour` matches the statement of `Green21.green_21.variants.fox_kleitman`,
which is currently `sorry` in upstream `FormalConjectures/GreensOpenProblems/21.lean`).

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
  - `three_inequalities_of_not_avoids_twelve`: prime-by-prime aggregation at `M = 12`, proving that
    any coprime non-Rado triple with `¬ AvoidsThree a₁ a₂ a₃ 12` satisfies three exact integer
    product inequalities (`Q_sym`, `Q_S12`, `Q_hi23`) linking `|aᵢ|`, `|aᵢ + aⱼ|`, and `|a₁ + a₂ + a₃|`.
- `TruthMines/RadoBoundedness/ArchimedeanColoring.lean`: Two-base product logarithmic
  12-colourings `prodLogCol M₁ M₂ R₁ R₂` (`(M₁, M₂) ∈ {(3, 4), (4, 3)}`) and single-base
  logarithmic 12-colourings `logCol 12 R` (`k = 0` and two-sided `k = 1`, with no infinite covering
  loops):
  - `avoidsThree_prod34_one_pos_two_neg`, `avoidsThree_prod43_one_pos_two_neg`:
    `a₁ x₁ = a₂ x₂ + a₃ x₃` (`0 < a₁ < a₂ ≤ a₃`).
  - `avoidsThree_prod34_alternating`, `avoidsThree_prod43_alternating`,
    `avoidsThree_prod34_alternating_swap`, and `avoidsThree_arch12_alternating_box`:
    `a₁ x₁ + a₃ x₃ = a₂ x₂` (`0 < a₁ < a₂ < a₃`), covering the quadrant `a₂ / a₁ ≥ 31 / 20`,
    `a₃ / a₂ ≥ 3 / 2` by combining `avoidsThree_prod43_alternating`,
    `avoidsThree_prod34_alternating_swap`, and `logCol 12` at the fixed base `R = 34 / 25`.
  - `avoidsThree_prod34_two_pos_one_neg` and `avoidsThree_arch12_two_pos_large_neg`:
    `a₁ x₁ + a₂ x₂ = c x₃` (`0 < a₁ ≤ a₂`), covering all `c / (a₁ + a₂) ≥ 5 / 4` using the
    `(3 × 4)` product colouring together with `k = 0` and two-sided `k = 1` `logCol 12` on the two
    intervals `D ∈ [5/4, 13/10]` and `D ∈ [13/10, 7/5]`.
- `TruthMines/RadoBoundedness/MainBound.lean`: Normalization to coprime sorted triples with
  `0 < a₁`, exact algebraic contradictions against `Q_sym`, `Q_S12`, and `Q_hi23` across all five
  sign/size configurations (all positive, subadditive two-positive, one-positive two-negative,
  superadditive two-positive, and alternating signs), and the top-level theorems
  `avoidsColoring_twelve`, `minColours_le_twelve`, `minColours_le_fifteen`,
  `avoidsColoring_sixteen`, `minColours_le_sixteen`, and `minColours_le_twentyFour`.
- `TruthMines/RadoBoundedness/FourColours/`: four colours suffice when every coefficient has
  absolute value at most 8 (see [Four colours for small coefficients](#four-colours-for-small-coefficients)).
- `TruthMines/RadoBoundedness/FiveColours/ThreeSixEleven.lean`: five colours suffice for
  `3x + 6y = 11z` (see [Five colours for 3x + 6y = 11z](#five-colours-for-3x--6y--11z)).
- `TruthMines/RadoBoundedness/Questions.lean`: Frontier declarations registered for `#frontier`:
  - Settled: `RadoThreeVariableBoundSixteen` (`minColours a ≤ 16`),
    `RadoThreeVariableBoundFifteen` (`minColours a ≤ 15`),
    `RadoThreeVariableBoundTwelve` (`minColours a ≤ 12`),
    `RadoThreeVariableFourColoursCoeffEight` (`minColours a ≤ 4` for coefficients up to 8).
  - Open: `RadoThreeVariableFourRegularExists` (`∃ a, ¬ RadoCondition a ∧ 5 ≤ minColours a`),
    `RadoThreeVariableBoundEleven` (`∀ a, ¬ RadoCondition a → minColours a ≤ 11`).

## Proof Architecture

Lowering the uniform bound from `16` to `12` combines three structural tightenings:

- **Three `M = 12` prime-product inequalities (`PadicColoring.lean`)**: At `M = 12`, failure of the
  3-fold circular Lemmas 5 and 6 at every prime `p` forces `v_p(a + b) > 3 v_p(a)` in the
  two-equal-valuation case and `3 v_p(a + b) > 2 v_p(c)` (and hence `3 v_p(a + b + c) ≥ 2 v_p(c)`)
  in the one-positive-valuation case. Multiplying across all primes yields three exact integer
  product inequalities matched to the sign/size configurations:
  - `Q_sym`: `|a₁|⁶ |a₂|⁶ |a₃|⁶ ≤ S₁₂⁴ S₁₃⁴ S₂₃⁴ S₁₂₃⁵` (super-homogeneous, degree `18 > 17`),
  - `Q_S12`: `|a₁|¹⁴ |a₂|¹⁴ |a₃|¹⁶ ≤ S₁₂¹³ S₁₃¹⁰ S₂₃¹⁰ S₁₂₃¹¹` (degree `44`),
  - `Q_hi23`: `|a₁|⁹ |a₂|¹² |a₃|¹² ≤ S₁₂⁷ S₁₃⁷ S₂₃⁸ S₁₂₃¹¹` (degree `33`).
- **Two-base product colourings and two-sided `k = 1` logarithmic 12-colourings (`ArchimedeanColoring.lean`)**:
  Factoring `12 = 3 × 4 = 4 × 3` gives independent logarithmic colourings
  `n ↦ (⌊log_{R₁} n⌋ mod M₁, ⌊log_{R₂} n⌋ mod M₂)` on two scales simultaneously, tightening the
  Archimedean exclusion thresholds compared to single-base `logCol 12` alone. On
  `c / (a₁ + a₂) ∈ [5/4, 7/5]`, after first applying `avoidsThree_prod34_two_pos_one_neg`,
  enforcing two-sided `k = 1` exclusion on single-base `logCol 12` eliminates the remaining region
  in two explicit rational intervals with no infinite covering loop.
- **Elementary contradictions across all five sign/size configurations (`MainBound.lean`)**:
  - *All positive (`0 < u₁ ≤ u₂ ≤ u₃`)*: Trivially 1-colourable (`avoidsThree_of_pos`).
  - *Two positive, subadditive negative (`u₁ ≤ u₂ < u₃ < u₁ + u₂`)*: Closed in one shot by squaring
    `Q_sym` and applying AM–GM (`4 S₂₃ S₁₂₃ ≤ u₁²`, `4 S₁₃ S₁₂₃ ≤ u₂²`).
  - *One positive, two negative (`u₁ x₁ = u₂ x₂ + u₃ x₃`, `u₁ < u₂ ≤ u₃`)*: Closed using only the
    two product colourings (`3 × 4`, `4 × 3`) and `Q_S12` in three exact integer cases
    (`4 u₃ ≤ 7 u₁`, `7/4 u₁ < u₃ ≤ 5/2 u₁`, `5/2 u₁ < u₃`).
  - *Two positive, superadditive negative (`u₁ x₁ + u₂ x₂ = u₃ x₃`, `u₁ + u₂ < u₃`)*: For
    `4 u₃ ≥ 5 (u₁ + u₂)`, `avoidsThree_arch12_two_pos_large_neg` applies directly; for
    `u₁ + u₂ < u₃ < (5/4)(u₁ + u₂)` and `¬prod34`, `Q_hi23` closes via the degree-2 weighted bound
    `5¹⁸ S₁₂⁷ S₁₂₃¹¹ ≤ 4⁷ u₃¹⁸` plus 3 monotone intervals on `u₂ / u₁ ∈ [1, 31/2]`, 24 monotone
    rational boxes on `[31/2, 40]`, and a one-shot weighted AM–GM bound (`8⁸ a⁷ b ≤ 7⁷ (a + b)⁸`)
    with 6 copies of `¬prod34` on `[40, ∞)`.
  - *Alternating signs (`u₁ x₁ + u₃ x₃ = u₂ x₂`, `u₁ < u₂ < u₃`)*: Outside the Archimedean quadrant
    (`a₂/a₁ ≥ 31/20`, `a₃/a₂ ≥ 3/2`), the small-lower-ratio band (`a₂/a₁ < 31/20`) closes against
    `Q_S12` in one tail (`a₃/a₂ ≥ 7/2`) plus 10 1D boxes, and the small-upper-ratio band
    (`a₃/a₂ < 3/2`) closes against `Q_hi23` in one tail (`a₂/a₁ ≥ 10`) plus 12 1D boxes via exact
    monotonicity of `(1 + 1/(a b))(1 - 1/b)`.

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

## Five Colours for 3x + 6y = 11z

```lean
theorem avoidsThree_three_six_eleven : AvoidsThree 3 6 (-11) 5

theorem minColours_three_six_eleven_le_five : minColours ![3, 6, -11] ≤ 5
```

Write `n = 11 ^ v * u` with `11 ∤ u` and colour `n` by the class of `u` modulo 11 up to sign. In a
solution the least of the 11-adic valuations of `3x`, `6y` and `11z` is attained at least twice, and
the four congruences that can result have no solution within one class; Lean's kernel checks them
for all residues (`decide +kernel`). This file proves only the upper bound. The matching lower
bound, that four colours do not suffice, is a computation with checked certificates in
[experiments/rado-three-variable-lower](../../experiments/rado-three-variable-lower/README.md); it
is not proved in Lean.

## Scope and Prior-Art Check

- **What is settled**: The uniform upper bound `minColours a ≤ 12` over `ℕ_{>0}` for all non-Rado
  3-variable homogeneous equations (`RadoThreeVariableBoundTwelve`), together with
  `RadoThreeVariableBoundFifteen`, `RadoThreeVariableBoundSixteen`, and `minColours_le_twentyFour`
  (matching `Green21.green_21.variants.fox_kleitman`, currently `sorry` upstream). Note that Fox
  and Kleitman's Theorem 2 proved 24-colourability of the positive integers (and even the nonzero
  rationals), whereas the logarithmic colourings in `ArchimedeanColoring.lean` colour `ℕ_{>0}`,
  matching `Green21.minColours`. For coefficients of absolute value at most 8, four colours suffice
  (`RadoThreeVariableFourColoursCoeffEight`), so no such equation is 4-regular.
- **What remains open**: Determining the exact sharp homogeneous bound asked in
  `Green21.green_21.variants.fox_kleitman_sharp`. It lies in `[5, 12]`: the lower end comes from
  the certified computation for `3x + 6y = 11z`, which is not formalized, so within Lean the
  question `RadoThreeVariableFourRegularExists` (`minColours a ≥ 5` for some non-Rado triple) stays
  registered as open. Whether `minColours a ≤ 11` holds universally (`RadoThreeVariableBoundEleven`)
  is open. The lower bound
  `4` is cited from Fox–Kleitman (2006, Section 1, citing Guy 1994, E14) and is not formalized in
  Lean here. Fox–Kleitman's Problem 1 concerns the general threshold `k(1, 3) ∈ [4, 36]` including
  inhomogeneous equations, whose upper bound `36` is unchanged.
- **Prior-art check (`2026-12-01` UTC)**: Checked via `tools/check_prior_art.py` across all 8
  configured venues (`upstream_prs_issues`, `github_issues`, `github_repositories`, `github_code`,
  `palomar`, `lefttosolve`, `arxiv`, and key-authenticated `openalex` — all 8 returned `ok`) for
  `Green21.green_21.variants.fox_kleitman_sharp`, `"Rado's boundedness conjecture"`, and
  `"Fox Kleitman Rado"`, supplemented by direct inspection of Fox–Kleitman (2006). Relevant hits
  were Fox–Kleitman (2006, JCTA, bound `24`), `yooeonwoo/green-open-problem-21-lean` (Lean 4
  formalization of `24`), our earlier `16`-colour release (`tomato414941/rado-three-variable-bound`
  and `google-deepmind/formal-conjectures#8848`), `arXiv:2310.18163` (open-problem collection), and
  an unrefereed third-party upload by Ender Uygun (*Resolution of Rado's Boundedness Conjecture via
  the 2-Adic Milićević Variant*, Zenodo `doi:10.5281/zenodo.19781580` / OSF
  `doi:10.17605/osf.io/njkgy`, 2026, not reviewed or audited here). No peer-reviewed paper or Lean 4
  formalization establishing a uniform upper bound below `16` was found; as always, zero hits in
  public indices do not rule out unpublished or unindexed work.

## Reproduce

```sh
lake build TruthMines
python3 -B tools/check_records.py
python3 tools/verify_lean.py --allow-no-theorems --json \
  TruthMines/RadoBoundedness/Defs.lean \
  TruthMines/RadoBoundedness/PadicColoring.lean \
  TruthMines/RadoBoundedness/ArchimedeanColoring.lean
python3 tools/verify_lean.py --json \
  --theorem TruthMines.RadoBoundedness.avoidsColoring_twelve \
  --theorem TruthMines.RadoBoundedness.minColours_le_twelve \
  --theorem TruthMines.RadoBoundedness.minColours_le_fifteen \
  --theorem TruthMines.RadoBoundedness.avoidsColoring_sixteen \
  --theorem TruthMines.RadoBoundedness.minColours_le_sixteen \
  --theorem TruthMines.RadoBoundedness.minColours_le_twentyFour \
  TruthMines/RadoBoundedness/MainBound.lean
python3 tools/verify_lean.py --json \
  --theorem TruthMines.RadoBoundedness.radoThreeVariableBoundTwelve_proved \
  --theorem TruthMines.RadoBoundedness.radoThreeVariableBoundFifteen_proved \
  --theorem TruthMines.RadoBoundedness.radoThreeVariableBoundSixteen_proved \
  --theorem TruthMines.RadoBoundedness.radoThreeVariableFourColoursCoeffEight_proved \
  TruthMines/RadoBoundedness/Questions.lean
python3 tools/verify_lean.py --json \
  --theorem TruthMines.RadoBoundedness.avoidsColoring_four_of_coeff_le_eight \
  --theorem TruthMines.RadoBoundedness.minColours_le_four_of_coeff_le_eight \
  TruthMines/RadoBoundedness/FourColours/Main.lean
python3 -B -m mining
printf "import TruthMines\n#frontier\n" | lake env lean --stdin
```
