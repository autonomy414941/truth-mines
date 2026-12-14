import TruthMines.MultipartiteQuadrilateralRamsey.QuadrilateralEdgeBounds
import TruthMines.MultipartiteQuadrilateralRamsey.MultipartiteBounds

/-!
# Named Questions and Frontier for Multipartite Quadrilateral Ramsey Numbers

This module registers settled theorems and open next-threshold propositions for multicolor
multipartite quadrilateral Ramsey numbers `r_p(C_4, k)`, benchmarking against Dybizbański and
Rowshan (*Australas. J. Combin.* 94(2), 258–266, 2026) and Monte Carmelo and Sanches
(*Discrete Mathematics* 339, 2775–2784, 2016).
-/

set_option autoImplicit false

namespace TruthMines.MultipartiteQuadrilateralRamsey

/-! ## Settled questions -/

/-- Universal closed-form upper bound `r_p(C_4, k) ≤ ⌊k^2 / (p - 1)⌋ + k + 1` for all `p ≥ 2, k ≥ 1`. -/
def UniversalMultipartiteQuadrilateralClosedFormBound : Prop :=
  ∀ {p k : ℕ}, 2 ≤ p → 1 ≤ k →
    MultipartiteQuadrilateralRamseyUpper p k (k * k / (p - 1) + k + 1)

theorem universalMultipartiteQuadrilateralClosedFormBound_proved :
    UniversalMultipartiteQuadrilateralClosedFormBound :=
  @upper_closedForm_allParts

/-- Infinite two-parameter prime-power exact family `r_p(C_4, ell^r) = 2` for `(q^2 + q)/2 + 2 ≤ p ≤ q^2 + 1`. -/
def PrimePowerRamseyC4Exact2 : Prop :=
  ∀ (ell r p : ℕ) [Fact (Nat.Prime ell)], r ≠ 0 → 3 ≤ ell ^ r →
    ((ell ^ r) * (ell ^ r) + ell ^ r) / 2 + 2 ≤ p →
    p ≤ (ell ^ r) * (ell ^ r) + 1 →
    MultipartiteQuadrilateralRamseyExact p (ell ^ r) 2

theorem primePowerRamseyC4Exact2_proved :
    PrimePowerRamseyC4Exact2 :=
  exact_2_primePower

/-- Exact 3-color 5-partite value `r_5(C_4, 3) = 4`. -/
def RamseyC4Exact_5_3_4 : Prop :=
  MultipartiteQuadrilateralRamseyExact 5 3 4

theorem ramseyC4Exact_5_3_4_proved :
    RamseyC4Exact_5_3_4 :=
  exact_5_3_4

/-- Exact 3-color 6-partite value `r_6(C_4, 3) = 3`, with a witness at part size 2. -/
def RamseyC4Exact_6_3_3 : Prop :=
  MultipartiteQuadrilateralRamseyExact 6 3 3

theorem ramseyC4Exact_6_3_3_proved :
    RamseyC4Exact_6_3_3 :=
  exact_6_3_3

/-- Exact 3-color values `r_p(C_4, 3) = 2` across the entire block `7 ≤ p ≤ 10`. -/
def RamseyC4Exact_7_to_10_3_2 : Prop :=
  ∀ {p : ℕ}, 7 ≤ p → p ≤ 10 → MultipartiteQuadrilateralRamseyExact p 3 2

theorem ramseyC4Exact_7_to_10_3_2_proved :
    RamseyC4Exact_7_to_10_3_2 :=
  @exact_3_2_range

/-- Exact 4-color 8-partite value `r_8(C_4, 4) = 3`. -/
def RamseyC4Exact_8_4_3 : Prop :=
  MultipartiteQuadrilateralRamseyExact 8 4 3

theorem ramseyC4Exact_8_4_3_proved :
    RamseyC4Exact_8_4_3 :=
  exact_8_4_3

/-- Exact 4-color 9-partite value `r_9(C_4, 4) = 3`. -/
def RamseyC4Exact_9_4_3 : Prop :=
  MultipartiteQuadrilateralRamseyExact 9 4 3

theorem ramseyC4Exact_9_4_3_proved :
    RamseyC4Exact_9_4_3 :=
  exact_9_4_3

/-- Exact 5-color 12-partite value `r_{12}(C_4, 5) = 3`. -/
def RamseyC4Exact_12_5_3 : Prop :=
  MultipartiteQuadrilateralRamseyExact 12 5 3

theorem ramseyC4Exact_12_5_3_proved :
    RamseyC4Exact_12_5_3 :=
  exact_12_5_3

/-- Improved 4-color 5-partite upper bound `r_5(C_4, 4) ≤ 6` (improving `7` in Dybizbański–Rowshan Table 1). -/
def RamseyC4Upper_5_4_6 : Prop :=
  MultipartiteQuadrilateralRamseyUpper 5 4 6

theorem ramseyC4Upper_5_4_6_proved :
    RamseyC4Upper_5_4_6 :=
  upper_5_4_6

/-- Improved 4-color 6-partite upper bound `r_6(C_4, 4) ≤ 5` (improving `6` in Dybizbański–Rowshan Table 1). -/
def RamseyC4Upper_6_4_5 : Prop :=
  MultipartiteQuadrilateralRamseyUpper 6 4 5

theorem ramseyC4Upper_6_4_5_proved :
    RamseyC4Upper_6_4_5 :=
  upper_6_4_5

/-- Improved 5-color 5-partite upper bound `r_5(C_4, 5) ≤ 9` (improving `11` in Dybizbański–Rowshan Table 1). -/
def RamseyC4Upper_5_5_9 : Prop :=
  MultipartiteQuadrilateralRamseyUpper 5 5 9

theorem ramseyC4Upper_5_5_9_proved :
    RamseyC4Upper_5_5_9 :=
  upper_5_5_9

/-- Improved 5-color 6-partite upper bound `r_6(C_4, 5) ≤ 7` (improving `9` in Dybizbański–Rowshan Table 1). -/
def RamseyC4Upper_6_5_7 : Prop :=
  MultipartiteQuadrilateralRamseyUpper 6 5 7

theorem ramseyC4Upper_6_5_7_proved :
    RamseyC4Upper_6_5_7 :=
  upper_6_5_7

/-- With three colors and fixed part size two or three, the least number of parts forcing a
quadrilateral is seven or six, respectively, sharpening the intervals in Monte Carmelo–Sanches, Example 17. -/
def RamseyC4PartThresholds_3Colors : Prop :=
  ∀ p : ℕ, (MultipartiteQuadrilateralRamseyUpper p 3 2 ↔ 7 ≤ p) ∧
    (MultipartiteQuadrilateralRamseyUpper p 3 3 ↔ 6 ≤ p)

theorem ramseyC4PartThresholds_3Colors_proved : RamseyC4PartThresholds_3Colors := by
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

/-- Dybizbański–Rowshan Theorem 2.2 reaches equality at this threshold.
The bound of 171 edges per color gives a strict deficit of 9 edges. -/
def RamseyC4Upper_4_5_12 : Prop :=
  MultipartiteQuadrilateralRamseyUpper 4 5 12

theorem ramseyC4Upper_4_5_12_proved :
    RamseyC4Upper_4_5_12 :=
  upper_4_5_12

/-! ## Open thresholds -/

/-- **Remaining 3-Color Multipartite Case (`r_4(C_4, 3) = 4`)**:
With `4 ≤ r_4(C_4, 3) ≤ 5` proved (`not_upper_4_3_3` and `upper_4_3_5`),
`p = 4` is the unique remaining undetermined value of `r_p(C_4, 3)` for all `p ≥ 2`. Day et al. suggest the value 5 after their Theorem 7.
Does every `3`-coloring of `K_4^4` force a monochromatic `C_4`, which would give 4? -/
def RamseyC4Exact_4_3_4 : Prop :=
  MultipartiteQuadrilateralRamseyExact 4 3 4

/-- **5-Partite 4-Color Exactness Threshold (`r_5(C_4, 4) = 5`)**:
We prove `5 ≤ r_5(C_4, 4) ≤ 6` (`not_upper_5_4_4` and `upper_5_4_6`, improving
Dybizbański–Rowshan's `≤ 7`). Does `r_5(C_4, 4) = 5` hold? -/
def RamseyC4Exact_5_4_5 : Prop :=
  MultipartiteQuadrilateralRamseyExact 5 4 5

/-- **Classical 5-Color Quadrilateral Threshold (`R_5(C_4) ≤ 28`)**:
Can the classical upper bound `R_5(C_4) ≤ 29` be lowered to `28` toward the Lazebnik–Woldar
polarity lower bound `27 ≤ R_5(C_4)` (`not_classicalQuadrilateralRamseyUpper_primePower 5 1`)? -/
def ClassicalRamseyC4_5ColorsBelow29 : Prop :=
  ClassicalQuadrilateralRamseyUpper 5 28

end TruthMines.MultipartiteQuadrilateralRamsey
