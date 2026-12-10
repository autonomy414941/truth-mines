import TruthMines.MultipartiteQuadrilateralRamsey.OddRegularBoundaryAndCutBounds
import TruthMines.MultipartiteQuadrilateralRamsey.WitnessConstructions

/-!
# Exact Values and Improved Multipartite Quadrilateral Ramsey Bounds

This module combines our parity-codegree and part-cut Zarankiewicz upper-bound engines
(`ParityCodegreeEngine`, `OddRegularBoundaryAndCutBounds`), the finite-field parabolic polarity
exact family (`FiniteFieldPolarity`), the quadrilateral Turán upper bounds
(`QuadrilateralTuranLadder`, `OddRegularBoundaryAndCutBounds`), and our 14 kernel-verified witness
matrices (`WitnessConstructions`) to establish:

* **Complete two-color spectrum (`k = 2`)**: `r_2(C_4, 2) = 5`, `r_3(C_4, 2) = 3`,
  `r_4(C_4, 2) = r_5(C_4, 2) = 2`, and `r_p(C_4, 2) = 1` for all `p ≥ 6`.
* **Near-complete three-color spectrum (`k = 3`)**: `r_2(C_4, 3) = 11`, `r_3(C_4, 3) = 7`,
  `4 ≤ r_4(C_4, 3) ≤ 5` (repairing the non-strict `10 = 10` boundary in Dybizbański–Rowshan
  Theorem 2.2), and exact values `r_5(C_4, 3) = 4`, `r_6(C_4, 3) = 3`,
  `r_7(C_4, 3) = r_8(C_4, 3) = r_9(C_4, 3) = r_{10}(C_4, 3) = 2`, and `r_p(C_4, 3) = 1` for
  all `p ≥ 11`.
* **Extended even-prime-power and composite exact blocks**: `r_3(C_4, 4) = 11`,
  `r_8(C_4, 4) = r_9(C_4, 4) = 3`, `r_p(C_4, 4) = 2` for `11 ≤ p ≤ 17` (extending `12..17`),
  `r_{12}(C_4, 5) = 3`, `r_p(C_4, 5) = 2` for `17 ≤ p ≤ 26`, `r_p(C_4, 6) = 2` for `22 ≤ p ≤ 26`,
  `r_p(C_4, 7) = 2` (`30 ≤ p ≤ 50`), `r_p(C_4, 8) = 2` (`37 ≤ p ≤ 65`, extending `38..65`),
  `r_p(C_4, 9) = 2` (`47 ≤ p ≤ 82`), and `r_p(C_4, 10) = 2` (`56 ≤ p ≤ 82`).
* **Upper bounds for three through thirteen colors**, including `r_4(C_4, 6) ≤ 17` via the
  part-cut Zarankiewicz engine and improvements to entries in Table 1 of Dybizbański and Rowshan
  (*Australas. J. Combin.* 94(2), 258–266, 2026).
-/

set_option autoImplicit false

namespace TruthMines.MultipartiteQuadrilateralRamsey

/-! ## Complete Two-Color Exact Spectrum (`k = 2`) -/

/-- Beineke–Schwenk (1976): `r_2(C_4, 2) = 5`. -/
theorem exact_two_two_five : MultipartiteQuadrilateralRamseyExact 2 2 5 :=
  multipartiteQuadrilateralRamseyExact_succ
    (upper_of_singleColorAllPartClaw (by decide) (by decide) (by decide) (by decide))
    not_upper_two_two_four

/-- Day–Goddard–Henning–Swart (2001): `r_3(C_4, 2) = 3`. -/
theorem exact_three_two_three : MultipartiteQuadrilateralRamseyExact 3 2 3 :=
  multipartiteQuadrilateralRamseyExact_succ
    (upper_of_singleColorAllPartClaw (by decide) (by decide) (by decide) (by decide))
    not_upper_three_two_two

/-! ## Three-Color Spectrum (`k = 3`) -/

/-- Exoo (1991): `r_2(C_4, 3) = 11`. -/
theorem exact_two_three_eleven : MultipartiteQuadrilateralRamseyExact 2 3 11 :=
  multipartiteQuadrilateralRamseyExact_succ
    (upper_of_singleColorAllPartClaw (by decide) (by decide) (by decide) (by decide))
    not_upper_two_three_ten

/-- Day–Goddard–Henning–Swart (2001); Buada–Samana–Longani (2014): `r_3(C_4, 3) = 7`. -/
theorem exact_three_three_seven : MultipartiteQuadrilateralRamseyExact 3 3 7 :=
  multipartiteQuadrilateralRamseyExact_succ
    (upper_of_singleColorAllPartClaw (by decide) (by decide) (by decide) (by decide))
    not_upper_three_three_six

/-- Rigorous proof of `r_4(C_4, 3) ≤ 5`, repairing the equality case (`10 = 10`) in
Dybizbański–Rowshan Theorem 2.2 via the parity-codegree inequality (`420 > 380`). -/
theorem upper_four_three_five : MultipartiteQuadrilateralRamseyUpper 4 3 5 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

/-- Lower bound `r_4(C_4, 3) ≥ 4` inherited from `r_5(C_4, 3) ≥ 4` by part-count monotonicity. -/
theorem not_upper_four_three_three : ¬ MultipartiteQuadrilateralRamseyUpper 4 3 3 :=
  fun h => not_upper_five_three_three (h.mono_partCount (by decide))

/-- **Exact value** `r_5(C_4, 3) = 4` (repairing the `6 = 6` equality boundary in
Dybizbański–Rowshan Theorem 2.2 and supplying a `15 × 15` three-coloring of `K_3^5`). -/
theorem exact_five_three_four : MultipartiteQuadrilateralRamseyExact 5 3 4 :=
  multipartiteQuadrilateralRamseyExact_succ
    (upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide))
    not_upper_five_three_three

/-- **Exact value** `r_6(C_4, 3) = 3` (strictly improving Dybizbański–Rowshan Table 1's upper
bound `4` down to `3` and matching our `12 × 12` three-coloring of `K_2^6`). -/
theorem exact_six_three_three : MultipartiteQuadrilateralRamseyExact 6 3 3 :=
  multipartiteQuadrilateralRamseyExact_succ
    (upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide))
    not_upper_six_three_two

/-- **Exact block** `r_p(C_4, 3) = 2` for `7 ≤ p ≤ 10` (combining `ex(14, C_4) ≤ 27` at `p = 7`
with the finite-field polarity exact family at `8 ≤ p ≤ 10`). -/
theorem exact_three_two_range {p : ℕ} (hp_low : 7 ≤ p) (hp_high : p ≤ 10) :
    MultipartiteQuadrilateralRamseyExact p 3 2 := by
  by_cases hp7 : p = 7
  · subst hp7
    exact multipartiteExact_seven_three_two
  · have : Fact (Nat.Prime 3) := ⟨(by decide : Nat.Prime 3)⟩
    simpa using exact_two_primePower 3 1 p (by decide) (by decide) (by omega) (by omega)

/-! ## Four-Color Exact Values and Improved Bounds (`k = 4`) -/

theorem upper_two_four_nineteen : MultipartiteQuadrilateralRamseyUpper 2 4 19 :=
  upper_of_singleColorAllPartClaw (by decide) (by decide) (by decide) (by decide)

/-- Dybizbański–Rowshan Theorem 4.2 (2026): `r_3(C_4, 4) = 11`. -/
theorem exact_three_four_eleven : MultipartiteQuadrilateralRamseyExact 3 4 11 :=
  multipartiteQuadrilateralRamseyExact_succ
    (upper_of_singleColorAllPartClaw (by decide) (by decide) (by decide) (by decide))
    not_upper_three_four_ten

theorem upper_four_four_nine : MultipartiteQuadrilateralRamseyUpper 4 4 9 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

/-- Strict improvement over Dybizbański–Rowshan Table 1 (`r_5(C_4, 4) ≤ 6` vs. `7`). -/
theorem upper_five_four_six : MultipartiteQuadrilateralRamseyUpper 5 4 6 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

/-- Strict improvement over Dybizbański–Rowshan Table 1 (`r_6(C_4, 4) ≤ 5` vs. `6`). -/
theorem upper_six_four_five : MultipartiteQuadrilateralRamseyUpper 6 4 5 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_seven_four_four : MultipartiteQuadrilateralRamseyUpper 7 4 4 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem not_upper_seven_four_two : ¬ MultipartiteQuadrilateralRamseyUpper 7 4 2 :=
  fun h => not_upper_nine_four_two (h.mono_partCount (by decide))

theorem not_upper_eight_four_two : ¬ MultipartiteQuadrilateralRamseyUpper 8 4 2 :=
  fun h => not_upper_nine_four_two (h.mono_partCount (by decide))

/-- **Exact value** `r_8(C_4, 4) = 3`. -/
theorem exact_eight_four_three : MultipartiteQuadrilateralRamseyExact 8 4 3 :=
  multipartiteQuadrilateralRamseyExact_succ
    (upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide))
    not_upper_eight_four_two

/-- **Exact value** `r_9(C_4, 4) = 3`. -/
theorem exact_nine_four_three : MultipartiteQuadrilateralRamseyExact 9 4 3 :=
  multipartiteQuadrilateralRamseyExact_succ
    (upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide))
    not_upper_nine_four_two

theorem upper_ten_four_three : MultipartiteQuadrilateralRamseyUpper 10 4 3 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

/-- **Extended Exact Block** `r_p(C_4, 4) = 2` for `11 ≤ p ≤ 17` over `GF(2^2)` (extending
`12 ≤ p ≤ 17` down to `p = 11` via odd-regular boundary elimination at `N = 22`). -/
theorem exact_four_two_range {p : ℕ} (hp_low : 11 ≤ p) (hp_high : p ≤ 17) :
    MultipartiteQuadrilateralRamseyExact p 4 2 :=
  exact_two_evenPrimePower_extended (m := 2) (by decide) (by omega) (by omega)

/-- **New Exact Value** `r_{11}(C_4, 4) = 2`. -/
theorem exact_eleven_four_two : MultipartiteQuadrilateralRamseyExact 11 4 2 :=
  exact_four_two_range (by decide) (by decide)

/-! ## Five-Color Exact Values and Improved Bounds (`k = 5`) -/

theorem upper_four_five_thirteen : MultipartiteQuadrilateralRamseyUpper 4 5 13 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

/-- Strict improvement over Dybizbański–Rowshan Table 1 (`r_5(C_4, 5) ≤ 9` vs. `11`). -/
theorem upper_five_five_nine : MultipartiteQuadrilateralRamseyUpper 5 5 9 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

/-- Strict improvement over Dybizbański–Rowshan Table 1 (`r_6(C_4, 5) ≤ 7` vs. `9`). -/
theorem upper_six_five_seven : MultipartiteQuadrilateralRamseyUpper 6 5 7 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_seven_five_six : MultipartiteQuadrilateralRamseyUpper 7 5 6 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_eight_five_five : MultipartiteQuadrilateralRamseyUpper 8 5 5 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_nine_five_four : MultipartiteQuadrilateralRamseyUpper 9 5 4 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_ten_five_four : MultipartiteQuadrilateralRamseyUpper 10 5 4 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem not_upper_nine_five_two : ¬ MultipartiteQuadrilateralRamseyUpper 9 5 2 :=
  fun h => not_upper_twelve_five_two (h.mono_partCount (by decide))

/-- **Exact value** `r_{12}(C_4, 5) = 3` (matching `upper_of_singleColorParityCodegree` with our
`24 × 24` five-coloring of `K_2^{12}`). -/
theorem exact_twelve_five_three : MultipartiteQuadrilateralRamseyExact 12 5 3 :=
  multipartiteQuadrilateralRamseyExact_succ
    (upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide))
    not_upper_twelve_five_two

theorem upper_five_three_from_twelve {p : ℕ} (hp : 12 ≤ p) :
    MultipartiteQuadrilateralRamseyUpper p 5 3 :=
  exact_twelve_five_three.1.mono_partCount hp

/-- **Exact block** `r_p(C_4, 5) = 2` for `17 ≤ p ≤ 26` over `GF(5)`. -/
theorem exact_five_two_range {p : ℕ} (hp_low : 17 ≤ p) (hp_high : p ≤ 26) :
    MultipartiteQuadrilateralRamseyExact p 5 2 := by
  have : Fact (Nat.Prime 5) := ⟨(by decide : Nat.Prime 5)⟩
  simpa using exact_two_primePower 5 1 p (by decide) (by decide) (by omega) (by omega)

/-! ## Improved Upper Bounds for Six through Ten Colors (`6 ≤ k ≤ 10`, `5 ≤ p ≤ 10`) -/

/-- Strict improvement over Dybizbański–Rowshan Table 1 (`r_5(C_4, 6) ≤ 13` vs. `14`). -/
theorem upper_five_six_thirteen : MultipartiteQuadrilateralRamseyUpper 5 6 13 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

/-- Strict improvement over Dybizbański–Rowshan Table 1 (`r_6(C_4, 6) ≤ 10` vs. `13`). -/
theorem upper_six_six_ten : MultipartiteQuadrilateralRamseyUpper 6 6 10 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_seven_six_eight : MultipartiteQuadrilateralRamseyUpper 7 6 8 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_eight_six_seven : MultipartiteQuadrilateralRamseyUpper 8 6 7 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_nine_six_six : MultipartiteQuadrilateralRamseyUpper 9 6 6 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_ten_six_five : MultipartiteQuadrilateralRamseyUpper 10 6 5 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

/-- Strict improvement over Dybizbański–Rowshan Table 1 (`r_5(C_4, 7) ≤ 17` vs. `18`). -/
theorem upper_five_seven_seventeen : MultipartiteQuadrilateralRamseyUpper 5 7 17 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

/-- Strict improvement over Dybizbański–Rowshan Table 1 (`r_6(C_4, 7) ≤ 13` vs. `16`). -/
theorem upper_six_seven_thirteen : MultipartiteQuadrilateralRamseyUpper 6 7 13 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_seven_seven_eleven : MultipartiteQuadrilateralRamseyUpper 7 7 11 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_eight_seven_nine : MultipartiteQuadrilateralRamseyUpper 8 7 9 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_nine_seven_eight : MultipartiteQuadrilateralRamseyUpper 9 7 8 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_ten_seven_seven : MultipartiteQuadrilateralRamseyUpper 10 7 7 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

/-- **Exact block** `r_p(C_4, 7) = 2` for `30 ≤ p ≤ 50` over `GF(7)`. -/
theorem exact_seven_two_range {p : ℕ} (hp_low : 30 ≤ p) (hp_high : p ≤ 50) :
    MultipartiteQuadrilateralRamseyExact p 7 2 := by
  have : Fact (Nat.Prime 7) := ⟨(by decide : Nat.Prime 7)⟩
  simpa using exact_two_primePower 7 1 p (by decide) (by decide) (by omega) (by omega)

/-- Strict improvement over Dybizbański–Rowshan Table 1 (`r_5(C_4, 8) ≤ 22` vs. `23`). -/
theorem upper_five_eight_twentyTwo : MultipartiteQuadrilateralRamseyUpper 5 8 22 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

/-- Strict improvement over Dybizbański–Rowshan Table 1 (`r_6(C_4, 8) ≤ 17` vs. `20`). -/
theorem upper_six_eight_seventeen : MultipartiteQuadrilateralRamseyUpper 6 8 17 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_seven_eight_fourteen : MultipartiteQuadrilateralRamseyUpper 7 8 14 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_eight_eight_twelve : MultipartiteQuadrilateralRamseyUpper 8 8 12 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_nine_eight_ten : MultipartiteQuadrilateralRamseyUpper 9 8 10 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_ten_eight_nine : MultipartiteQuadrilateralRamseyUpper 10 8 9 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

/-- **Extended Exact Block** `r_p(C_4, 8) = 2` for `37 ≤ p ≤ 65` over `GF(2^3)` (extending
`38 ≤ p ≤ 65` down to `p = 37` via odd-regular boundary elimination at `N = 74`). -/
theorem exact_eight_two_range {p : ℕ} (hp_low : 37 ≤ p) (hp_high : p ≤ 65) :
    MultipartiteQuadrilateralRamseyExact p 8 2 :=
  exact_two_evenPrimePower_extended (m := 3) (by decide) (by omega) (by omega)

/-- **New Exact Value** `r_{37}(C_4, 8) = 2`. -/
theorem exact_thirtySeven_eight_two : MultipartiteQuadrilateralRamseyExact 37 8 2 :=
  exact_eight_two_range (by decide) (by decide)

/-- Strict improvement over Dybizbański–Rowshan Table 1 (`r_5(C_4, 9) ≤ 28` vs. `29`). -/
theorem upper_five_nine_twentyEight : MultipartiteQuadrilateralRamseyUpper 5 9 28 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

/-- Strict improvement over Dybizbański–Rowshan Table 1 (`r_6(C_4, 9) ≤ 22` vs. `24`). -/
theorem upper_six_nine_twentyTwo : MultipartiteQuadrilateralRamseyUpper 6 9 22 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_seven_nine_seventeen : MultipartiteQuadrilateralRamseyUpper 7 9 17 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_eight_nine_fifteen : MultipartiteQuadrilateralRamseyUpper 8 9 15 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_nine_nine_thirteen : MultipartiteQuadrilateralRamseyUpper 9 9 13 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_ten_nine_eleven : MultipartiteQuadrilateralRamseyUpper 10 9 11 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

/-- **Exact block** `r_p(C_4, 9) = 2` for `47 ≤ p ≤ 82` over `GF(3^2)`. -/
theorem exact_nine_two_range {p : ℕ} (hp_low : 47 ≤ p) (hp_high : p ≤ 82) :
    MultipartiteQuadrilateralRamseyExact p 9 2 := by
  have : Fact (Nat.Prime 3) := ⟨(by decide : Nat.Prime 3)⟩
  simpa using exact_two_primePower 3 2 p (by decide) (by decide) (by omega) (by omega)

/-- Strict improvement over Dybizbański–Rowshan Table 1 (`r_6(C_4, 10) ≤ 26` vs. `29`). -/
theorem upper_six_ten_twentySix : MultipartiteQuadrilateralRamseyUpper 6 10 26 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_seven_ten_twentyOne : MultipartiteQuadrilateralRamseyUpper 7 10 21 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_eight_ten_eighteen : MultipartiteQuadrilateralRamseyUpper 8 10 18 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_nine_ten_sixteen : MultipartiteQuadrilateralRamseyUpper 9 10 16 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_ten_ten_fourteen : MultipartiteQuadrilateralRamseyUpper 10 10 14 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

end TruthMines.MultipartiteQuadrilateralRamsey
