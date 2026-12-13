import TruthMines.Frontier
import TruthMines.EuclideanRamseySimplices.MainBounds

/-!
# Named Questions and Frontier for Higher-Dimensional Euclidean Ramsey Simplex-Avoiding Sets

Registers 12 settled unconditional bounds (8 density upper bounds on `α(ℝ^d, k)` and 4 measurable
chromatic number lower bounds on `χ_m(ℝ^d, k)`) across `d ∈ {8, 24}` and
`k ∈ {4, 5, 6, 7, 8, 9}`, alongside open follow-up questions in `#frontier`.
-/

set_option autoImplicit false

namespace TruthMines.EuclideanRamseySimplices

/-! ## Settled questions -/

/-- **Unconditional `791 / 5000 = 0.1582` Upper Bound on `α(ℝ⁸, 4)`**. -/
@[open_question, search_keys "simplex-avoiding sets R^8" "regular tetrahedron avoiding density R^8" "791/5000" "E8 Gosset"]
def EuclideanRamseySimplex8Dk4Bound791Div5000 : Prop :=
  unitSimplexSupremeDensity 8 4 ≤ 791 / 5000

theorem euclideanRamseySimplex8Dk4Bound791Div5000_proved :
    EuclideanRamseySimplex8Dk4Bound791Div5000 :=
  unitSimplexSupremeDensity_8D_k4_le

/-- **Unconditional Measurable Chromatic Lower Bound `χ_m(ℝ⁸, 4) ≥ 7`**. -/
@[open_question, search_keys "measurable chromatic number simplex R^8" "chi_m(R^8, 4) >= 7" "monochromatic regular tetrahedron R^8"]
def MeasurableSimplexChromatic8Dk4AtLeast7 : Prop :=
  7 ≤ measurableSimplexChromaticNumber 8 4

theorem measurableSimplexChromatic8Dk4AtLeast7_proved :
    MeasurableSimplexChromatic8Dk4AtLeast7 :=
  measurableSimplexChromaticNumber_8D_k4_ge_7

/-- **Unconditional `2553 / 10000 = 0.2553` Upper Bound on `α(ℝ⁸, 5)`**. -/
@[open_question, search_keys "simplex-avoiding sets R^8 k=5" "2553/10000" "recursive Lovasz theta simplex"]
def EuclideanRamseySimplex8Dk5Bound2553Div10000 : Prop :=
  unitSimplexSupremeDensity 8 5 ≤ 2553 / 10000

theorem euclideanRamseySimplex8Dk5Bound2553Div10000_proved :
    EuclideanRamseySimplex8Dk5Bound2553Div10000 :=
  unitSimplexSupremeDensity_8D_k5_le

/-- **Unconditional `141 / 400 = 0.3525` Upper Bound on `α(ℝ⁸, 6)`**. -/
@[open_question, search_keys "simplex-avoiding sets R^8 k=6" "141/400" "E8 simplex density"]
def EuclideanRamseySimplex8Dk6Bound141Div400 : Prop :=
  unitSimplexSupremeDensity 8 6 ≤ 141 / 400

theorem euclideanRamseySimplex8Dk6Bound141Div400_proved :
    EuclideanRamseySimplex8Dk6Bound141Div400 :=
  unitSimplexSupremeDensity_8D_k6_le

/-- **Unconditional `241 / 500 = 0.482` Upper Bound on `α(ℝ⁸, 7)`**. -/
@[open_question, search_keys "simplex-avoiding sets R^8 k=7" "241/500" "E8 7-simplex avoiding density"]
def EuclideanRamseySimplex8Dk7Bound241Div500 : Prop :=
  unitSimplexSupremeDensity 8 7 ≤ 241 / 500

theorem euclideanRamseySimplex8Dk7Bound241Div500_proved :
    EuclideanRamseySimplex8Dk7Bound241Div500 :=
  unitSimplexSupremeDensity_8D_k7_le

/-- **Unconditional Measurable Chromatic Lower Bound `χ_m(ℝ⁸, 7) ≥ 3`**. -/
@[open_question, search_keys "measurable chromatic number simplex R^8 k=7" "chi_m(R^8, 7) >= 3" "Euclidean Ramsey 7-simplex R^8"]
def MeasurableSimplexChromatic8Dk7AtLeast3 : Prop :=
  3 ≤ measurableSimplexChromaticNumber 8 7

theorem measurableSimplexChromatic8Dk7AtLeast3_proved :
    MeasurableSimplexChromatic8Dk7AtLeast3 :=
  measurableSimplexChromaticNumber_8D_k7_ge_3

/-- **Unconditional `6601 / 10000 = 0.6601` Upper Bound on `α(ℝ⁸, 8)`**. -/
@[open_question, search_keys "simplex-avoiding sets R^8 k=8" "6601/10000" "E8 8-simplex avoiding density"]
def EuclideanRamseySimplex8Dk8Bound6601Div10000 : Prop :=
  unitSimplexSupremeDensity 8 8 ≤ 6601 / 10000

theorem euclideanRamseySimplex8Dk8Bound6601Div10000_proved :
    EuclideanRamseySimplex8Dk8Bound6601Div10000 :=
  unitSimplexSupremeDensity_8D_k8_le

/-- **Unconditional `4029 / 5000 = 0.8058` Upper Bound on `α(ℝ⁸, 9)`**. -/
@[open_question, search_keys "simplex-avoiding sets R^8 k=9" "4029/5000" "regular full-dimensional simplex density R^8"]
def EuclideanRamseySimplex8Dk9Bound4029Div5000 : Prop :=
  unitSimplexSupremeDensity 8 9 ≤ 4029 / 5000

theorem euclideanRamseySimplex8Dk9Bound4029Div5000_proved :
    EuclideanRamseySimplex8Dk9Bound4029Div5000 :=
  unitSimplexSupremeDensity_8D_k9_le

/-- **Unconditional `2579 / 100000 = 0.02579` Upper Bound on `α(ℝ²⁴, 5)`**. -/
@[open_question, search_keys "simplex-avoiding sets R^24 k=5" "2579/100000" "Leech 5-simplex avoiding density"]
def EuclideanRamseySimplex24Dk5Bound2579Div100000 : Prop :=
  unitSimplexSupremeDensity 24 5 ≤ 2579 / 100000

theorem euclideanRamseySimplex24Dk5Bound2579Div100000_proved :
    EuclideanRamseySimplex24Dk5Bound2579Div100000 :=
  unitSimplexSupremeDensity_24D_k5_le

/-- **Unconditional Measurable Chromatic Lower Bound `χ_m(ℝ²⁴, 5) ≥ 39`**. -/
@[open_question, search_keys "measurable chromatic number simplex R^24 k=5" "chi_m(R^24, 5) >= 39" "Leech Euclidean Ramsey"]
def MeasurableSimplexChromatic24Dk5AtLeast39 : Prop :=
  39 ≤ measurableSimplexChromaticNumber 24 5

theorem measurableSimplexChromatic24Dk5AtLeast39_proved :
    MeasurableSimplexChromatic24Dk5AtLeast39 :=
  measurableSimplexChromaticNumber_24D_k5_ge_39

/-- **Unconditional `457 / 10000 = 0.0457` Upper Bound on `α(ℝ²⁴, 6)`**. -/
@[open_question, search_keys "simplex-avoiding sets R^24 k=6" "457/10000" "Leech 6-simplex avoiding density"]
def EuclideanRamseySimplex24Dk6Bound457Div10000 : Prop :=
  unitSimplexSupremeDensity 24 6 ≤ 457 / 10000

theorem euclideanRamseySimplex24Dk6Bound457Div10000_proved :
    EuclideanRamseySimplex24Dk6Bound457Div10000 :=
  unitSimplexSupremeDensity_24D_k6_le

/-- **Unconditional Measurable Chromatic Lower Bound `χ_m(ℝ²⁴, 6) ≥ 22`**. -/
@[open_question, search_keys "measurable chromatic number simplex R^24 k=6" "chi_m(R^24, 6) >= 22" "Leech 6-simplex coloring"]
def MeasurableSimplexChromatic24Dk6AtLeast22 : Prop :=
  22 ≤ measurableSimplexChromaticNumber 24 6

theorem measurableSimplexChromatic24Dk6AtLeast22_proved :
    MeasurableSimplexChromatic24Dk6AtLeast22 :=
  measurableSimplexChromaticNumber_24D_k6_ge_22

/-! ## Open next questions in the vein -/

/-- **Breaking the `1 / 2` Barrier for Full-Dimensional Regular `9`-Simplices in `ℝ⁸` (`α(ℝ⁸, 9) < 1 / 2`)**:
Frankl and Rödl (*Trans. Amer. Math. Soc.* **300** (1987), 259–286) established exponential Ramsey
growth for simplices, and Castro-Silva et al. (*Proc. Amer. Math. Soc.* **150** (2022), 3307–3322)
studied exponential decay of `α(ℝ^n, k)`; in `ℝ⁸`, our bound `α(ℝ⁸, 9) ≤ 0.8058` leaves open
whether measurable `2`-colorings of `ℝ⁸` can avoid monochromatic unit regular `9`-simplices. -/
@[open_question, search_keys "simplex-avoiding sets R^8 k=9 below 1/2" "chi_m(R^8, 9) >= 3" "monochromatic regular 9-simplex R^8"]
def EuclideanRamseySimplex8Dk9BelowOneHalf : Prop :=
  unitSimplexSupremeDensity 8 9 < 1 / 2

/-- **Breaking the `1 / 3` Barrier for Regular `6`-Simplices in `ℝ⁸` (`α(ℝ⁸, 6) < 1 / 3`)**:
Our `E₈` link-sphere bound `α(ℝ⁸, 6) ≤ 141 / 400 = 0.3525` comes within `0.0192` of `1 / 3`; does
every Lebesgue-measurable subset of `ℝ⁸` avoiding unit regular `6`-simplices have upper density
strictly below `1 / 3` (implying `χ_m(ℝ⁸, 6) ≥ 4`)? -/
@[open_question, search_keys "simplex-avoiding sets R^8 k=6 below 1/3" "chi_m(R^8, 6) >= 4" "8D regular 6-simplex avoiding density"]
def EuclideanRamseySimplex8Dk6BelowOneThird : Prop :=
  unitSimplexSupremeDensity 8 6 < 1 / 3

end TruthMines.EuclideanRamseySimplices
