module

public import TruthMines.Results.MultipartiteQuadrilateralRamsey.QuadrilateralTuranLadder
public import TruthMines.Results.MultipartiteQuadrilateralRamsey.WitnessConstructions

/-!
# Exact Values and Improved Multipartite Quadrilateral Ramsey Bounds

This module combines our four algebraic upper-bound engines (`ParityCodegreeEngine`), the
finite-field parabolic polarity exact family (`FiniteFieldPolarity`), the quadrilateral
Turán upper bounds (`QuadrilateralTuranLadder`), and our 14 kernel-verified witness matrices
(`WitnessConstructions`) to establish:

* **Complete 2-color spectrum (`k = 2`)**: `r_2(C_4, 2) = 5`, `r_3(C_4, 2) = 3`,
  `r_4(C_4, 2) = r_5(C_4, 2) = 2`, and `r_p(C_4, 2) = 1` for all `p ≥ 6`.
* **Near-complete 3-color spectrum (`k = 3`)**: `r_2(C_4, 3) = 11`, `r_3(C_4, 3) = 7`,
  `4 ≤ r_4(C_4, 3) ≤ 5` (repairing the non-strict `10 = 10` boundary in Dybizbański–Rowshan
  Theorem 2.2), and exact values `r_5(C_4, 3) = 4`, `r_6(C_4, 3) = 3`,
  `r_7(C_4, 3) = r_8(C_4, 3) = r_9(C_4, 3) = r_{10}(C_4, 3) = 2`, and `r_p(C_4, 3) = 1` for
  all `p ≥ 11`.
* **4-color and 5-color exact values**: `r_3(C_4, 4) = 11`,
  `r_8(C_4, 4) = r_9(C_4, 4) = 3`, `r_p(C_4, 4) = 2` for `12 ≤ p ≤ 17`,
  `r_{12}(C_4, 5) = 3`, and `r_p(C_4, 5) = 2` for `17 ≤ p ≤ 26`, plus prime-power blocks
  `r_p(C_4, 7) = 2` (`30 ≤ p ≤ 50`), `r_p(C_4, 8) = 2` (`38 ≤ p ≤ 65`), and
  `r_p(C_4, 9) = 2` (`47 ≤ p ≤ 82`).
* **Upper bounds for 3 through 10 colors**, including improvements to entries in Table 1 of Dybizbański and Rowshan (*Australas. J. Combin.* 94(2), 258–266, 2026).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.MultipartiteQuadrilateralRamsey

/-! ## Complete 2-Color Exact Spectrum (`k = 2`) -/

/-- Beineke–Schwenk (1976): `r_2(C_4, 2) = 5`. -/
theorem exact_2_2_5 : MultipartiteQuadrilateralRamseyExact 2 2 5 :=
  multipartiteQuadrilateralRamseyExact_succ
    (upper_of_singleColorAllPartClaw (by decide) (by decide) (by decide) (by decide))
    not_upper_2_2_4

/-- Day–Goddard–Henning–Swart (2001): `r_3(C_4, 2) = 3`. -/
theorem exact_3_2_3 : MultipartiteQuadrilateralRamseyExact 3 2 3 :=
  multipartiteQuadrilateralRamseyExact_succ
    (upper_of_singleColorAllPartClaw (by decide) (by decide) (by decide) (by decide))
    not_upper_3_2_2

/-! ## 3-Color Spectrum (`k = 3`) -/

/-- Exoo (1991): `r_2(C_4, 3) = 11`. -/
theorem exact_2_3_11 : MultipartiteQuadrilateralRamseyExact 2 3 11 :=
  multipartiteQuadrilateralRamseyExact_succ
    (upper_of_singleColorAllPartClaw (by decide) (by decide) (by decide) (by decide))
    not_upper_2_3_10

/-- Day–Goddard–Henning–Swart (2001); Buada–Samana–Longani (2014): `r_3(C_4, 3) = 7`. -/
theorem exact_3_3_7 : MultipartiteQuadrilateralRamseyExact 3 3 7 :=
  multipartiteQuadrilateralRamseyExact_succ
    (upper_of_singleColorAllPartClaw (by decide) (by decide) (by decide) (by decide))
    not_upper_3_3_6

/-- Rigorous proof of `r_4(C_4, 3) ≤ 5`, repairing the equality case (`10 = 10`) in
Dybizbański–Rowshan Theorem 2.2 via the parity-codegree inequality (`420 > 380`). -/
theorem upper_4_3_5 : MultipartiteQuadrilateralRamseyUpper 4 3 5 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

/-- Lower bound `r_4(C_4, 3) ≥ 4` inherited from `r_5(C_4, 3) ≥ 4` by part-count monotonicity. -/
theorem not_upper_4_3_3 : ¬ MultipartiteQuadrilateralRamseyUpper 4 3 3 :=
  fun h => not_upper_5_3_3 (h.mono_partCount (by decide))

/-- **Exact value** `r_5(C_4, 3) = 4` (repairing the `6 = 6` equality boundary in
Dybizbański–Rowshan Theorem 2.2 and supplying a `15 × 15` 3-coloring of `K_3^5`). -/
theorem exact_5_3_4 : MultipartiteQuadrilateralRamseyExact 5 3 4 :=
  multipartiteQuadrilateralRamseyExact_succ
    (upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide))
    not_upper_5_3_3

/-- **Exact value** `r_6(C_4, 3) = 3` (strictly improving Dybizbański–Rowshan Table 1's upper
bound `4` down to `3` and matching our `12 × 12` 3-coloring of `K_2^6`). -/
theorem exact_6_3_3 : MultipartiteQuadrilateralRamseyExact 6 3 3 :=
  multipartiteQuadrilateralRamseyExact_succ
    (upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide))
    not_upper_6_3_2

/-- **Exact block** `r_p(C_4, 3) = 2` for `7 ≤ p ≤ 10` (combining `ex(14, C_4) ≤ 27` at `p = 7`
with the finite-field polarity exact family at `8 ≤ p ≤ 10`). -/
theorem exact_3_2_range {p : ℕ} (hp_low : 7 ≤ p) (hp_high : p ≤ 10) :
    MultipartiteQuadrilateralRamseyExact p 3 2 := by
  by_cases hp7 : p = 7
  · subst hp7
    exact multipartiteExact_7_3_2
  · have : Fact (Nat.Prime 3) := ⟨(by decide : Nat.Prime 3)⟩
    simpa using exact_2_primePower 3 1 p (by decide) (by decide) (by omega) (by omega)

/-! ## 4-Color Exact Values and Improved Bounds (`k = 4`) -/

theorem upper_2_4_19 : MultipartiteQuadrilateralRamseyUpper 2 4 19 :=
  upper_of_singleColorAllPartClaw (by decide) (by decide) (by decide) (by decide)

/-- Dybizbański–Rowshan Theorem 4.2 (2026): `r_3(C_4, 4) = 11`. -/
theorem exact_3_4_11 : MultipartiteQuadrilateralRamseyExact 3 4 11 :=
  multipartiteQuadrilateralRamseyExact_succ
    (upper_of_singleColorAllPartClaw (by decide) (by decide) (by decide) (by decide))
    not_upper_3_4_10

theorem upper_4_4_9 : MultipartiteQuadrilateralRamseyUpper 4 4 9 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

/-- Strict improvement over Dybizbański–Rowshan Table 1 (`r_5(C_4, 4) ≤ 6` vs. `7`). -/
theorem upper_5_4_6 : MultipartiteQuadrilateralRamseyUpper 5 4 6 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

/-- Strict improvement over Dybizbański–Rowshan Table 1 (`r_6(C_4, 4) ≤ 5` vs. `6`). -/
theorem upper_6_4_5 : MultipartiteQuadrilateralRamseyUpper 6 4 5 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_7_4_4 : MultipartiteQuadrilateralRamseyUpper 7 4 4 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem not_upper_7_4_2 : ¬ MultipartiteQuadrilateralRamseyUpper 7 4 2 :=
  fun h => not_upper_9_4_2 (h.mono_partCount (by decide))

theorem not_upper_8_4_2 : ¬ MultipartiteQuadrilateralRamseyUpper 8 4 2 :=
  fun h => not_upper_9_4_2 (h.mono_partCount (by decide))

/-- **Exact value** `r_8(C_4, 4) = 3`. -/
theorem exact_8_4_3 : MultipartiteQuadrilateralRamseyExact 8 4 3 :=
  multipartiteQuadrilateralRamseyExact_succ
    (upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide))
    not_upper_8_4_2

/-- **Exact value** `r_9(C_4, 4) = 3`. -/
theorem exact_9_4_3 : MultipartiteQuadrilateralRamseyExact 9 4 3 :=
  multipartiteQuadrilateralRamseyExact_succ
    (upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide))
    not_upper_9_4_2

theorem upper_10_4_3 : MultipartiteQuadrilateralRamseyUpper 10 4 3 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

/-- **Exact block** `r_p(C_4, 4) = 2` for `12 ≤ p ≤ 17` over `GF(2^2)`. -/
theorem exact_4_2_range {p : ℕ} (hp_low : 12 ≤ p) (hp_high : p ≤ 17) :
    MultipartiteQuadrilateralRamseyExact p 4 2 := by
  have : Fact (Nat.Prime 2) := ⟨(by decide : Nat.Prime 2)⟩
  simpa using exact_2_primePower 2 2 p (by decide) (by decide) (by omega) (by omega)

/-! ## 5-Color Exact Values and Improved Bounds (`k = 5`) -/

theorem upper_4_5_13 : MultipartiteQuadrilateralRamseyUpper 4 5 13 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

/-- Strict improvement over Dybizbański–Rowshan Table 1 (`r_5(C_4, 5) ≤ 9` vs. `11`). -/
theorem upper_5_5_9 : MultipartiteQuadrilateralRamseyUpper 5 5 9 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

/-- Strict improvement over Dybizbański–Rowshan Table 1 (`r_6(C_4, 5) ≤ 7` vs. `9`). -/
theorem upper_6_5_7 : MultipartiteQuadrilateralRamseyUpper 6 5 7 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_7_5_6 : MultipartiteQuadrilateralRamseyUpper 7 5 6 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_8_5_5 : MultipartiteQuadrilateralRamseyUpper 8 5 5 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_9_5_4 : MultipartiteQuadrilateralRamseyUpper 9 5 4 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_10_5_4 : MultipartiteQuadrilateralRamseyUpper 10 5 4 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem not_upper_9_5_2 : ¬ MultipartiteQuadrilateralRamseyUpper 9 5 2 :=
  fun h => not_upper_12_5_2 (h.mono_partCount (by decide))

/-- **Exact value** `r_{12}(C_4, 5) = 3` (matching `upper_of_singleColorParityCodegree` with our
`24 × 24` 5-coloring of `K_2^{12}`). -/
theorem exact_12_5_3 : MultipartiteQuadrilateralRamseyExact 12 5 3 :=
  multipartiteQuadrilateralRamseyExact_succ
    (upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide))
    not_upper_12_5_2

theorem upper_5_3_from_12 {p : ℕ} (hp : 12 ≤ p) :
    MultipartiteQuadrilateralRamseyUpper p 5 3 :=
  exact_12_5_3.1.mono_partCount hp

/-- **Exact block** `r_p(C_4, 5) = 2` for `17 ≤ p ≤ 26` over `GF(5)`. -/
theorem exact_5_2_range {p : ℕ} (hp_low : 17 ≤ p) (hp_high : p ≤ 26) :
    MultipartiteQuadrilateralRamseyExact p 5 2 := by
  have : Fact (Nat.Prime 5) := ⟨(by decide : Nat.Prime 5)⟩
  simpa using exact_2_primePower 5 1 p (by decide) (by decide) (by omega) (by omega)

/-! ## Improved Upper Bounds for 6 through 10 Colors (`6 ≤ k ≤ 10`, `5 ≤ p ≤ 10`) -/

/-- Strict improvement over Dybizbański–Rowshan Table 1 (`r_5(C_4, 6) ≤ 13` vs. `14`). -/
theorem upper_5_6_13 : MultipartiteQuadrilateralRamseyUpper 5 6 13 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

/-- Strict improvement over Dybizbański–Rowshan Table 1 (`r_6(C_4, 6) ≤ 10` vs. `13`). -/
theorem upper_6_6_10 : MultipartiteQuadrilateralRamseyUpper 6 6 10 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_7_6_8 : MultipartiteQuadrilateralRamseyUpper 7 6 8 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_8_6_7 : MultipartiteQuadrilateralRamseyUpper 8 6 7 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_9_6_6 : MultipartiteQuadrilateralRamseyUpper 9 6 6 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_10_6_5 : MultipartiteQuadrilateralRamseyUpper 10 6 5 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

/-- Strict improvement over Dybizbański–Rowshan Table 1 (`r_5(C_4, 7) ≤ 17` vs. `18`). -/
theorem upper_5_7_17 : MultipartiteQuadrilateralRamseyUpper 5 7 17 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

/-- Strict improvement over Dybizbański–Rowshan Table 1 (`r_6(C_4, 7) ≤ 13` vs. `16`). -/
theorem upper_6_7_13 : MultipartiteQuadrilateralRamseyUpper 6 7 13 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_7_7_11 : MultipartiteQuadrilateralRamseyUpper 7 7 11 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_8_7_9 : MultipartiteQuadrilateralRamseyUpper 8 7 9 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_9_7_8 : MultipartiteQuadrilateralRamseyUpper 9 7 8 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_10_7_7 : MultipartiteQuadrilateralRamseyUpper 10 7 7 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

/-- **Exact block** `r_p(C_4, 7) = 2` for `30 ≤ p ≤ 50` over `GF(7)`. -/
theorem exact_7_2_range {p : ℕ} (hp_low : 30 ≤ p) (hp_high : p ≤ 50) :
    MultipartiteQuadrilateralRamseyExact p 7 2 := by
  have : Fact (Nat.Prime 7) := ⟨(by decide : Nat.Prime 7)⟩
  simpa using exact_2_primePower 7 1 p (by decide) (by decide) (by omega) (by omega)

/-- Strict improvement over Dybizbański–Rowshan Table 1 (`r_5(C_4, 8) ≤ 22` vs. `23`). -/
theorem upper_5_8_22 : MultipartiteQuadrilateralRamseyUpper 5 8 22 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

/-- Strict improvement over Dybizbański–Rowshan Table 1 (`r_6(C_4, 8) ≤ 17` vs. `20`). -/
theorem upper_6_8_17 : MultipartiteQuadrilateralRamseyUpper 6 8 17 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_7_8_14 : MultipartiteQuadrilateralRamseyUpper 7 8 14 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_8_8_12 : MultipartiteQuadrilateralRamseyUpper 8 8 12 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_9_8_10 : MultipartiteQuadrilateralRamseyUpper 9 8 10 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_10_8_9 : MultipartiteQuadrilateralRamseyUpper 10 8 9 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

/-- **Exact block** `r_p(C_4, 8) = 2` for `38 ≤ p ≤ 65` over `GF(2^3)`. -/
theorem exact_8_2_range {p : ℕ} (hp_low : 38 ≤ p) (hp_high : p ≤ 65) :
    MultipartiteQuadrilateralRamseyExact p 8 2 := by
  have : Fact (Nat.Prime 2) := ⟨(by decide : Nat.Prime 2)⟩
  simpa using exact_2_primePower 2 3 p (by decide) (by decide) (by omega) (by omega)

/-- Strict improvement over Dybizbański–Rowshan Table 1 (`r_5(C_4, 9) ≤ 28` vs. `29`). -/
theorem upper_5_9_28 : MultipartiteQuadrilateralRamseyUpper 5 9 28 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

/-- Strict improvement over Dybizbański–Rowshan Table 1 (`r_6(C_4, 9) ≤ 22` vs. `24`). -/
theorem upper_6_9_22 : MultipartiteQuadrilateralRamseyUpper 6 9 22 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_7_9_17 : MultipartiteQuadrilateralRamseyUpper 7 9 17 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_8_9_15 : MultipartiteQuadrilateralRamseyUpper 8 9 15 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_9_9_13 : MultipartiteQuadrilateralRamseyUpper 9 9 13 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_10_9_11 : MultipartiteQuadrilateralRamseyUpper 10 9 11 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

/-- **Exact block** `r_p(C_4, 9) = 2` for `47 ≤ p ≤ 82` over `GF(3^2)`. -/
theorem exact_9_2_range {p : ℕ} (hp_low : 47 ≤ p) (hp_high : p ≤ 82) :
    MultipartiteQuadrilateralRamseyExact p 9 2 := by
  have : Fact (Nat.Prime 3) := ⟨(by decide : Nat.Prime 3)⟩
  simpa using exact_2_primePower 3 2 p (by decide) (by decide) (by omega) (by omega)

/-- Strict improvement over Dybizbański–Rowshan Table 1 (`r_6(C_4, 10) ≤ 26` vs. `29`). -/
theorem upper_6_10_26 : MultipartiteQuadrilateralRamseyUpper 6 10 26 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_7_10_21 : MultipartiteQuadrilateralRamseyUpper 7 10 21 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_8_10_18 : MultipartiteQuadrilateralRamseyUpper 8 10 18 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_9_10_16 : MultipartiteQuadrilateralRamseyUpper 9 10 16 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)

theorem upper_10_10_14 : MultipartiteQuadrilateralRamseyUpper 10 10 14 :=
  upper_of_singleColorParityCodegree (by decide) (by decide) (by decide) (by decide)


theorem ramseyC4PartThresholds_3Colors_aux :
    ∀ p : ℕ, (MultipartiteQuadrilateralRamseyUpper p 3 2 ↔ 7 ≤ p) ∧
      (MultipartiteQuadrilateralRamseyUpper p 3 3 ↔ 6 ≤ p) := by
  intro p
  constructor
  · constructor
    · intro h
      by_contra! hlt
      exact not_upper_6_3_2 (h.mono_partCount (by omega))
    · intro hp
      exact multipartiteExact_7_3_2.1.mono_partCount hp
  · constructor
    · intro h
      by_contra! hlt
      exact not_upper_5_3_3 (h.mono_partCount (by omega))
    · intro hp
      exact exact_6_3_3.1.mono_partCount hp

end TruthMines.Results.MultipartiteQuadrilateralRamsey
