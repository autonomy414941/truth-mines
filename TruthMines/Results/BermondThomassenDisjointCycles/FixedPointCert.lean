module

public import TruthMines.Results.BermondThomassenDisjointCycles.ProbabilisticSplittingAndDeletion


/-!
# Explicit Small-`k` Records and Splitting Spine Certificates up to `k = 524288`

Pure-kernel (`decide`, zero `native_decide`) verification of the 141-node 2-type weighted
vertex-splitting DAG and 140-step monotone spine covering every integer `1 ≤ k ≤ 524288 = 2^19`,
including the explicit small-`k` upper bounds:

* `validOutDegreeThreshold_four_sixteen` / `bermondThomassenNumber_four_le_sixteen` (`f(4) ≤ 16`),
* `validOutDegreeThreshold_five_twentytwo` / `bermondThomassenNumber_five_le_twentytwo` (`f(5) ≤ 22`),
* `validOutDegreeThreshold_thirteen_mul_of_le_524288` (`f(k) ≤ 13 * k` for all `1 ≤ k ≤ 524288`).
-/

@[expose] public section

namespace TruthMines.Results.BermondThomassenDisjointCycles

/-- Explicit small-`k` threshold `f(4) ≤ 16` via oriented `(1, 3)` weighted splitting `(1 : 2)`. -/
theorem validOutDegreeThreshold_four_sixteen : ValidOutDegreeThreshold 4 16 :=
  validOutDegreeThreshold_of_checkSplit128_oriented (k := 4) (r := 16) (c₁ := 1) (k₁ := 1) (d₁ := 1) (w₁ := 1) (ex₁ := true) (c₂ := 1) (k₂ := 3) (d₂ := 5) (w₂ := 2) (ex₂ := true) (dPrev := 5) validOutDegreeThreshold_three_five (fun _ => validOutDegreeThreshold_one_one) (fun _ => validOutDegreeThreshold_three_five) (by decide)

/-- Explicit small-`k` threshold `f(5) ≤ 22` via oriented `(2, 3)` weighted splitting `(5 : 7)`. -/
theorem validOutDegreeThreshold_five_twentytwo : ValidOutDegreeThreshold 5 22 :=
  validOutDegreeThreshold_of_checkSplit128_oriented (k := 5) (r := 22) (c₁ := 1) (k₁ := 2) (d₁ := 3) (w₁ := 5) (ex₁ := true) (c₂ := 1) (k₂ := 3) (d₂ := 5) (w₂ := 7) (ex₂ := true) (dPrev := 16) validOutDegreeThreshold_four_sixteen (fun _ => validOutDegreeThreshold_two_three) (fun _ => validOutDegreeThreshold_three_five) (by decide)

private theorem cert_6_26 : ValidOutDegreeThreshold 6 26 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 6) (r := 26) (c₁ := 2) (k₁ := 3) (d₁ := 5) (w₁ := 1) (ex₁ := true) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => validOutDegreeThreshold_three_five) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_12_72 : ValidOutDegreeThreshold 12 72 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 12) (r := 72) (c₁ := 4) (k₁ := 3) (d₁ := 5) (w₁ := 1) (ex₁ := true) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => validOutDegreeThreshold_three_five) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_21_148 : ValidOutDegreeThreshold 21 148 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 21) (r := 148) (c₁ := 7) (k₁ := 3) (d₁ := 5) (w₁ := 1) (ex₁ := true) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => validOutDegreeThreshold_three_five) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_36_286 : ValidOutDegreeThreshold 36 286 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 36) (r := 286) (c₁ := 12) (k₁ := 3) (d₁ := 5) (w₁ := 1) (ex₁ := true) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => validOutDegreeThreshold_three_five) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_42_344 : ValidOutDegreeThreshold 42 344 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 42) (r := 344) (c₁ := 14) (k₁ := 3) (d₁ := 5) (w₁ := 1) (ex₁ := true) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => validOutDegreeThreshold_three_five) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_54_463 : ValidOutDegreeThreshold 54 463 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 54) (r := 463) (c₁ := 18) (k₁ := 3) (d₁ := 5) (w₁ := 1) (ex₁ := true) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => validOutDegreeThreshold_three_five) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_72_647 : ValidOutDegreeThreshold 72 647 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 72) (r := 647) (c₁ := 24) (k₁ := 3) (d₁ := 5) (w₁ := 1) (ex₁ := true) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => validOutDegreeThreshold_three_five) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_78_710 : ValidOutDegreeThreshold 78 710 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 78) (r := 710) (c₁ := 26) (k₁ := 3) (d₁ := 5) (w₁ := 1) (ex₁ := true) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => validOutDegreeThreshold_three_five) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_96_901 : ValidOutDegreeThreshold 96 901 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 96) (r := 901) (c₁ := 32) (k₁ := 3) (d₁ := 5) (w₁ := 1) (ex₁ := true) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => validOutDegreeThreshold_three_five) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_105_999 : ValidOutDegreeThreshold 105 999 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 105) (r := 999) (c₁ := 35) (k₁ := 3) (d₁ := 5) (w₁ := 1) (ex₁ := true) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => validOutDegreeThreshold_three_five) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_126_1229 : ValidOutDegreeThreshold 126 1229 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 126) (r := 1229) (c₁ := 42) (k₁ := 3) (d₁ := 5) (w₁ := 1) (ex₁ := true) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => validOutDegreeThreshold_three_five) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_138_1363 : ValidOutDegreeThreshold 138 1363 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 138) (r := 1363) (c₁ := 46) (k₁ := 3) (d₁ := 5) (w₁ := 1) (ex₁ := true) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => validOutDegreeThreshold_three_five) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_177_1807 : ValidOutDegreeThreshold 177 1807 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 177) (r := 1807) (c₁ := 59) (k₁ := 3) (d₁ := 5) (w₁ := 1) (ex₁ := true) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => validOutDegreeThreshold_three_five) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_219_2296 : ValidOutDegreeThreshold 219 2296 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 219) (r := 2296) (c₁ := 73) (k₁ := 3) (d₁ := 5) (w₁ := 1) (ex₁ := true) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => validOutDegreeThreshold_three_five) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_264_2831 : ValidOutDegreeThreshold 264 2831 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 264) (r := 2831) (c₁ := 88) (k₁ := 3) (d₁ := 5) (w₁ := 1) (ex₁ := true) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => validOutDegreeThreshold_three_five) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_312_3411 : ValidOutDegreeThreshold 312 3411 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 312) (r := 3411) (c₁ := 104) (k₁ := 3) (d₁ := 5) (w₁ := 1) (ex₁ := true) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => validOutDegreeThreshold_three_five) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_363_4038 : ValidOutDegreeThreshold 363 4038 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 363) (r := 4038) (c₁ := 121) (k₁ := 3) (d₁ := 5) (w₁ := 1) (ex₁ := true) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => validOutDegreeThreshold_three_five) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_417_4711 : ValidOutDegreeThreshold 417 4711 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 417) (r := 4711) (c₁ := 139) (k₁ := 3) (d₁ := 5) (w₁ := 1) (ex₁ := true) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => validOutDegreeThreshold_three_five) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_474_5430 : ValidOutDegreeThreshold 474 5430 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 474) (r := 5430) (c₁ := 158) (k₁ := 3) (d₁ := 5) (w₁ := 1) (ex₁ := true) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => validOutDegreeThreshold_three_five) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_534_6135 : ValidOutDegreeThreshold 534 6135 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 534) (r := 6135) (c₁ := 2) (k₁ := 72) (d₁ := 647) (w₁ := 72) (ex₁ := false) (c₂ := 5) (k₂ := 78) (d₂ := 710) (w₂ := 79) (ex₂ := false) (fun _ => cert_72_647) (fun _ => cert_78_710) (by decide)

private theorem cert_600_6915 : ValidOutDegreeThreshold 600 6915 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 600) (r := 6915) (c₁ := 4) (k₁ := 72) (d₁ := 647) (w₁ := 72) (ex₁ := false) (c₂ := 4) (k₂ := 78) (d₂ := 710) (w₂ := 79) (ex₂ := false) (fun _ => cert_72_647) (fun _ => cert_78_710) (by decide)

private theorem cert_672_7754 : ValidOutDegreeThreshold 672 7754 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 672) (r := 7754) (c₁ := 16) (k₁ := 42) (d₁ := 344) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_42_344) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_756_8739 : ValidOutDegreeThreshold 756 8739 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 756) (r := 8739) (c₁ := 14) (k₁ := 54) (d₁ := 463) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_54_463) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_840_9755 : ValidOutDegreeThreshold 840 9755 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 840) (r := 9755) (c₁ := 20) (k₁ := 42) (d₁ := 344) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_42_344) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_936_10879 : ValidOutDegreeThreshold 936 10879 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 936) (r := 10879) (c₁ := 13) (k₁ := 72) (d₁ := 647) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_72_647) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_1032_12119 : ValidOutDegreeThreshold 1032 12119 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 1032) (r := 12119) (c₁ := 2) (k₁ := 96) (d₁ := 901) (w₁ := 451) (ex₁ := false) (c₂ := 8) (k₂ := 105) (d₂ := 999) (w₂ := 500) (ex₂ := false) (fun _ => cert_96_901) (fun _ => cert_105_999) (by decide)

private theorem cert_1137_13380 : ValidOutDegreeThreshold 1137 13380 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 1137) (r := 13380) (c₁ := 2) (k₁ := 96) (d₁ := 901) (w₁ := 451) (ex₁ := false) (c₂ := 9) (k₂ := 105) (d₂ := 999) (w₂ := 500) (ex₂ := false) (fun _ => cert_96_901) (fun _ => cert_105_999) (by decide)

private theorem cert_1260_14790 : ValidOutDegreeThreshold 1260 14790 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 1260) (r := 14790) (c₁ := 30) (k₁ := 42) (d₁ := 344) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_42_344) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_1386_16307 : ValidOutDegreeThreshold 1386 16307 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 1386) (r := 16307) (c₁ := 33) (k₁ := 42) (d₁ := 344) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_42_344) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_1518_18014 : ValidOutDegreeThreshold 1518 18014 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 1518) (r := 18014) (c₁ := 11) (k₁ := 138) (d₁ := 1363) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_138_1363) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_1674_19725 : ValidOutDegreeThreshold 1674 19725 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 1674) (r := 19725) (c₁ := 31) (k₁ := 54) (d₁ := 463) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_54_463) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_1836_21677 : ValidOutDegreeThreshold 1836 21677 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 1836) (r := 21677) (c₁ := 34) (k₁ := 54) (d₁ := 463) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_54_463) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_2016_23817 : ValidOutDegreeThreshold 2016 23817 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 2016) (r := 23817) (c₁ := 28) (k₁ := 72) (d₁ := 647) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_72_647) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_2208_26184 : ValidOutDegreeThreshold 2208 26184 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 2208) (r := 26184) (c₁ := 23) (k₁ := 96) (d₁ := 901) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_96_901) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_2418_28679 : ValidOutDegreeThreshold 2418 28679 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 2418) (r := 28679) (c₁ := 31) (k₁ := 78) (d₁ := 710) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_78_710) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_2625_31276 : ValidOutDegreeThreshold 2625 31276 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 2625) (r := 31276) (c₁ := 25) (k₁ := 105) (d₁ := 999) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_105_999) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_2862_34093 : ValidOutDegreeThreshold 2862 34093 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 2862) (r := 34093) (c₁ := 53) (k₁ := 54) (d₁ := 463) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_54_463) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_3120_37166 : ValidOutDegreeThreshold 3120 37166 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 3120) (r := 37166) (c₁ := 40) (k₁ := 78) (d₁ := 710) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_78_710) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_3384_40346 : ValidOutDegreeThreshold 3384 40346 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 3384) (r := 40346) (c₁ := 47) (k₁ := 72) (d₁ := 647) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_72_647) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_3672_43839 : ValidOutDegreeThreshold 3672 43839 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 3672) (r := 43839) (c₁ := 51) (k₁ := 72) (d₁ := 647) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_72_647) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_3978_47572 : ValidOutDegreeThreshold 3978 47572 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 3978) (r := 47572) (c₁ := 51) (k₁ := 78) (d₁ := 710) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_78_710) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_4320_51712 : ValidOutDegreeThreshold 4320 51712 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 4320) (r := 51712) (c₁ := 60) (k₁ := 72) (d₁ := 647) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_72_647) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_4680_56092 : ValidOutDegreeThreshold 4680 56092 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 4680) (r := 56092) (c₁ := 65) (k₁ := 72) (d₁ := 647) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_72_647) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_5040_60477 : ValidOutDegreeThreshold 5040 60477 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 5040) (r := 60477) (c₁ := 70) (k₁ := 72) (d₁ := 647) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_72_647) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_5418_65375 : ValidOutDegreeThreshold 5418 65375 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 5418) (r := 65375) (c₁ := 43) (k₁ := 126) (d₁ := 1229) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_126_1229) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_5850_70370 : ValidOutDegreeThreshold 5850 70370 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 5850) (r := 70370) (c₁ := 75) (k₁ := 78) (d₁ := 710) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_78_710) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_6300_75998 : ValidOutDegreeThreshold 6300 75998 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 6300) (r := 75998) (c₁ := 60) (k₁ := 105) (d₁ := 999) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_105_999) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_6786_81806 : ValidOutDegreeThreshold 6786 81806 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 6786) (r := 81806) (c₁ := 87) (k₁ := 78) (d₁ := 710) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_78_710) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_7296_88053 : ValidOutDegreeThreshold 7296 88053 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 7296) (r := 88053) (c₁ := 76) (k₁ := 96) (d₁ := 901) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_96_901) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_7848_94801 : ValidOutDegreeThreshold 7848 94801 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 7848) (r := 94801) (c₁ := 109) (k₁ := 72) (d₁ := 647) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_72_647) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_8424_101864 : ValidOutDegreeThreshold 8424 101864 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 8424) (r := 101864) (c₁ := 117) (k₁ := 72) (d₁ := 647) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_72_647) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_9048_109518 : ValidOutDegreeThreshold 9048 109518 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 9048) (r := 109518) (c₁ := 116) (k₁ := 78) (d₁ := 710) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_78_710) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_9696_117444 : ValidOutDegreeThreshold 9696 117444 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 9696) (r := 117444) (c₁ := 101) (k₁ := 96) (d₁ := 901) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_96_901) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_10374_125805 : ValidOutDegreeThreshold 10374 125805 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 10374) (r := 125805) (c₁ := 133) (k₁ := 78) (d₁ := 710) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_78_710) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_11088_134604 : ValidOutDegreeThreshold 11088 134604 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 11088) (r := 134604) (c₁ := 154) (k₁ := 72) (d₁ := 647) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_72_647) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_11856_144037 : ValidOutDegreeThreshold 11856 144037 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 11856) (r := 144037) (c₁ := 152) (k₁ := 78) (d₁ := 710) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_78_710) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_12672_153999 : ValidOutDegreeThreshold 12672 153999 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 12672) (r := 153999) (c₁ := 132) (k₁ := 96) (d₁ := 901) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_96_901) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_13536_164630 : ValidOutDegreeThreshold 13536 164630 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 13536) (r := 164630) (c₁ := 141) (k₁ := 96) (d₁ := 901) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_96_901) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_14430_175767 : ValidOutDegreeThreshold 14430 175767 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 14430) (r := 175767) (c₁ := 185) (k₁ := 78) (d₁ := 710) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_78_710) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_15366_187323 : ValidOutDegreeThreshold 15366 187323 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 15366) (r := 187323) (c₁ := 197) (k₁ := 78) (d₁ := 710) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_78_710) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_16344_199474 : ValidOutDegreeThreshold 16344 199474 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 16344) (r := 199474) (c₁ := 227) (k₁ := 72) (d₁ := 647) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_72_647) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_17394_212388 : ValidOutDegreeThreshold 17394 212388 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 17394) (r := 212388) (c₁ := 223) (k₁ := 78) (d₁ := 710) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_78_710) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_18486_225900 : ValidOutDegreeThreshold 18486 225900 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 18486) (r := 225900) (c₁ := 237) (k₁ := 78) (d₁ := 710) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_78_710) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_19635_240083 : ValidOutDegreeThreshold 19635 240083 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 19635) (r := 240083) (c₁ := 187) (k₁ := 105) (d₁ := 999) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_105_999) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_20832_254658 : ValidOutDegreeThreshold 20832 254658 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 20832) (r := 254658) (c₁ := 217) (k₁ := 96) (d₁ := 901) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_96_901) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_22080_270094 : ValidOutDegreeThreshold 22080 270094 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 22080) (r := 270094) (c₁ := 230) (k₁ := 96) (d₁ := 901) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_96_901) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_23424_286729 : ValidOutDegreeThreshold 23424 286729 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 23424) (r := 286729) (c₁ := 244) (k₁ := 96) (d₁ := 901) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_96_901) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_24804_304243 : ValidOutDegreeThreshold 24804 304243 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 24804) (r := 304243) (c₁ := 318) (k₁ := 78) (d₁ := 710) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_78_710) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_26304_322408 : ValidOutDegreeThreshold 26304 322408 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 26304) (r := 322408) (c₁ := 274) (k₁ := 96) (d₁ := 901) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_96_901) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_27840_341453 : ValidOutDegreeThreshold 27840 341453 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 27840) (r := 341453) (c₁ := 290) (k₁ := 96) (d₁ := 901) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_96_901) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_29472_361701 : ValidOutDegreeThreshold 29472 361701 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 29472) (r := 361701) (c₁ := 307) (k₁ := 96) (d₁ := 901) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_96_901) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_31136_383149 : ValidOutDegreeThreshold 31136 383149 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 31136) (r := 383149) (c₁ := 325) (k₁ := 96) (d₁ := 901) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_96_901) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_32928_404616 : ValidOutDegreeThreshold 32928 404616 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 32928) (r := 404616) (c₁ := 343) (k₁ := 96) (d₁ := 901) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_96_901) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_34755_427600 : ValidOutDegreeThreshold 34755 427600 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 34755) (r := 427600) (c₁ := 331) (k₁ := 105) (d₁ := 999) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_105_999) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_36672_451160 : ValidOutDegreeThreshold 36672 451160 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 36672) (r := 451160) (c₁ := 382) (k₁ := 96) (d₁ := 901) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_96_901) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_38688_476243 : ValidOutDegreeThreshold 38688 476243 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 38688) (r := 476243) (c₁ := 403) (k₁ := 96) (d₁ := 901) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_96_901) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_40800_502534 : ValidOutDegreeThreshold 40800 502534 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 40800) (r := 502534) (c₁ := 425) (k₁ := 96) (d₁ := 901) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_96_901) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_43008_530036 : ValidOutDegreeThreshold 43008 530036 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 43008) (r := 530036) (c₁ := 448) (k₁ := 96) (d₁ := 901) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_96_901) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_45312_558748 : ValidOutDegreeThreshold 45312 558748 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 45312) (r := 558748) (c₁ := 472) (k₁ := 96) (d₁ := 901) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_96_901) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_47712_588673 : ValidOutDegreeThreshold 47712 588673 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 47712) (r := 588673) (c₁ := 497) (k₁ := 96) (d₁ := 901) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_96_901) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_50208_619811 : ValidOutDegreeThreshold 50208 619811 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 50208) (r := 619811) (c₁ := 523) (k₁ := 96) (d₁ := 901) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_96_901) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_52815_652642 : ValidOutDegreeThreshold 52815 652642 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 52815) (r := 652642) (c₁ := 503) (k₁ := 105) (d₁ := 999) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_105_999) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_55488_685730 : ValidOutDegreeThreshold 55488 685730 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 55488) (r := 685730) (c₁ := 578) (k₁ := 96) (d₁ := 901) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_96_901) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_58275_720840 : ValidOutDegreeThreshold 58275 720840 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 58275) (r := 720840) (c₁ := 555) (k₁ := 105) (d₁ := 999) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_105_999) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_61215_757588 : ValidOutDegreeThreshold 61215 757588 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 61215) (r := 757588) (c₁ := 583) (k₁ := 105) (d₁ := 999) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_105_999) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_64260_795665 : ValidOutDegreeThreshold 64260 795665 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 64260) (r := 795665) (c₁ := 612) (k₁ := 105) (d₁ := 999) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_105_999) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_67410_835057 : ValidOutDegreeThreshold 67410 835057 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 67410) (r := 835057) (c₁ := 535) (k₁ := 126) (d₁ := 1229) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_126_1229) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_70686_876023 : ValidOutDegreeThreshold 70686 876023 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 70686) (r := 876023) (c₁ := 561) (k₁ := 126) (d₁ := 1229) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_126_1229) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_74112_918717 : ValidOutDegreeThreshold 74112 918717 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 74112) (r := 918717) (c₁ := 772) (k₁ := 96) (d₁ := 901) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_96_901) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_77664_963224 : ValidOutDegreeThreshold 77664 963224 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 77664) (r := 963224) (c₁ := 809) (k₁ := 96) (d₁ := 901) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_96_901) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_81312_1008955 : ValidOutDegreeThreshold 81312 1008955 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 81312) (r := 1008955) (c₁ := 847) (k₁ := 96) (d₁ := 901) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_96_901) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_85056_1055911 : ValidOutDegreeThreshold 85056 1055911 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 85056) (r := 1055911) (c₁ := 886) (k₁ := 96) (d₁ := 901) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_96_901) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_88992_1105297 : ValidOutDegreeThreshold 88992 1105297 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 88992) (r := 1105297) (c₁ := 927) (k₁ := 96) (d₁ := 901) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_96_901) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_93114_1156891 : ValidOutDegreeThreshold 93114 1156891 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 93114) (r := 1156891) (c₁ := 739) (k₁ := 126) (d₁ := 1229) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_126_1229) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_97344_1210162 : ValidOutDegreeThreshold 97344 1210162 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 97344) (r := 1210162) (c₁ := 1014) (k₁ := 96) (d₁ := 901) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_96_901) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_101790_1264360 : ValidOutDegreeThreshold 101790 1264360 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 101790) (r := 1264360) (c₁ := 15) (k₁ := 6786) (d₁ := 81806) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_6786_81806) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_106344_1322855 : ValidOutDegreeThreshold 106344 1322855 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 106344) (r := 1322855) (c₁ := 844) (k₁ := 126) (d₁ := 1229) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_126_1229) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_111150_1381326 : ValidOutDegreeThreshold 111150 1381326 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 111150) (r := 1381326) (c₁ := 19) (k₁ := 5850) (d₁ := 70370) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_5850_70370) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_116298_1444854 : ValidOutDegreeThreshold 116298 1444854 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 116298) (r := 1444854) (c₁ := 12) (k₁ := 9696) (d₁ := 117444) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_9696_117444) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_121338_1511160 : ValidOutDegreeThreshold 121338 1511160 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 121338) (r := 1511160) (c₁ := 963) (k₁ := 126) (d₁ := 1229) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_126_1229) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_126630_1573654 : ValidOutDegreeThreshold 126630 1573654 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 126630) (r := 1573654) (c₁ := 10) (k₁ := 12672) (d₁ := 153999) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_12672_153999) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_131072_1634692 : ValidOutDegreeThreshold 131072 1634692 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 131072) (r := 1634692) (c₁ := 1041) (k₁ := 126) (d₁ := 1229) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_126_1229) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_135864_1691771 : ValidOutDegreeThreshold 135864 1691771 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 135864) (r := 1691771) (c₁ := 37) (k₁ := 3672) (d₁ := 43839) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_3672_43839) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_141372_1763066 : ValidOutDegreeThreshold 141372 1763066 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 141372) (r := 1763066) (c₁ := 1122) (k₁ := 126) (d₁ := 1229) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_126_1229) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_146880_1827839 : ValidOutDegreeThreshold 146880 1827839 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 146880) (r := 1827839) (c₁ := 34) (k₁ := 4320) (d₁ := 51712) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_4320_51712) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_152388_1902616 : ValidOutDegreeThreshold 152388 1902616 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 152388) (r := 1902616) (c₁ := 1210) (k₁ := 126) (d₁ := 1229) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_126_1229) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_155520_1933947 : ValidOutDegreeThreshold 155520 1933947 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 155520) (r := 1933947) (c₁ := 15) (k₁ := 10374) (d₁ := 125805) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_10374_125805) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_161568_2012558 : ValidOutDegreeThreshold 161568 2012558 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 161568) (r := 2012558) (c₁ := 44) (k₁ := 3672) (d₁ := 43839) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_3672_43839) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_168480_2094235 : ValidOutDegreeThreshold 168480 2094235 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 168480) (r := 2094235) (c₁ := 20) (k₁ := 8424) (d₁ := 101864) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_8424_101864) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_174528_2177226 : ValidOutDegreeThreshold 174528 2177226 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 174528) (r := 2177226) (c₁ := 24) (k₁ := 7296) (d₁ := 88053) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_7296_88053) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_181764_2268102 : ValidOutDegreeThreshold 181764 2268102 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 181764) (r := 2268102) (c₁ := 25) (k₁ := 7296) (d₁ := 88053) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_7296_88053) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_190080_2362186 : ValidOutDegreeThreshold 190080 2362186 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 190080) (r := 2362186) (c₁ := 15) (k₁ := 12672) (d₁ := 153999) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_12672_153999) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_198288_2470959 : ValidOutDegreeThreshold 198288 2470959 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 198288) (r := 2470959) (c₁ := 54) (k₁ := 3672) (d₁ := 43839) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_3672_43839) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_203616_2547473 : ValidOutDegreeThreshold 203616 2547473 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 203616) (r := 2547473) (c₁ := 35) (k₁ := 5850) (d₁ := 70370) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_5850_70370) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_211680_2634495 : ValidOutDegreeThreshold 211680 2634495 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 211680) (r := 2634495) (c₁ := 42) (k₁ := 5040) (d₁ := 60477) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_5040_60477) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_220320_2743864 : ValidOutDegreeThreshold 220320 2743864 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 220320) (r := 2743864) (c₁ := 51) (k₁ := 4320) (d₁ := 51712) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_4320_51712) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_229152_2855184 : ValidOutDegreeThreshold 229152 2855184 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 229152) (r := 2855184) (c₁ := 49) (k₁ := 4680) (d₁ := 56092) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_4680_56092) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_237600_2959467 : ValidOutDegreeThreshold 237600 2959467 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 237600) (r := 2959467) (c₁ := 55) (k₁ := 4320) (d₁ := 51712) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_4320_51712) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_246240_3067277 : ValidOutDegreeThreshold 246240 3067277 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 246240) (r := 3067277) (c₁ := 57) (k₁ := 4320) (d₁ := 51712) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_4320_51712) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_255168_3177053 : ValidOutDegreeThreshold 255168 3177053 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 255168) (r := 3177053) (c₁ := 35) (k₁ := 7296) (d₁ := 88053) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_7296_88053) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_263520_3282912 : ValidOutDegreeThreshold 263520 3282912 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 263520) (r := 3282912) (c₁ := 61) (k₁ := 4320) (d₁ := 51712) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_4320_51712) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_272160_3388644 : ValidOutDegreeThreshold 272160 3388644 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 272160) (r := 3388644) (c₁ := 54) (k₁ := 5040) (d₁ := 60477) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_5040_60477) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_281184_3514352 : ValidOutDegreeThreshold 281184 3514352 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 281184) (r := 3514352) (c₁ := 56) (k₁ := 5040) (d₁ := 60477) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_5040_60477) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_291648_3628583 : ValidOutDegreeThreshold 291648 3628583 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 291648) (r := 3628583) (c₁ := 14) (k₁ := 20832) (d₁ := 254658) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_20832_254658) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_302400_3765802 : ValidOutDegreeThreshold 302400 3765802 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 302400) (r := 3765802) (c₁ := 60) (k₁ := 5040) (d₁ := 60477) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_5040_60477) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_315360_3929747 : ValidOutDegreeThreshold 315360 3929747 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 315360) (r := 3929747) (c₁ := 12) (k₁ := 26304) (d₁ := 322408) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_26304_322408) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_328320_4086282 : ValidOutDegreeThreshold 328320 4086282 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 328320) (r := 4086282) (c₁ := 45) (k₁ := 7296) (d₁ := 88053) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_7296_88053) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_341280_4253494 : ValidOutDegreeThreshold 341280 4253494 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 341280) (r := 4253494) (c₁ := 79) (k₁ := 4320) (d₁ := 51712) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_4320_51712) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_354240_4413290 : ValidOutDegreeThreshold 354240 4413290 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 354240) (r := 4413290) (c₁ := 28) (k₁ := 12672) (d₁ := 153999) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_12672_153999) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_368448_4583772 : ValidOutDegreeThreshold 368448 4583772 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 368448) (r := 4583772) (c₁ := 38) (k₁ := 9696) (d₁ := 117444) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_9696_117444) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_384480_4786088 : ValidOutDegreeThreshold 384480 4786088 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 384480) (r := 4786088) (c₁ := 49) (k₁ := 7848) (d₁ := 94801) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_7848_94801) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_397536_4946123 : ValidOutDegreeThreshold 397536 4946123 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 397536) (r := 4946123) (c₁ := 41) (k₁ := 9696) (d₁ := 117444) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_9696_117444) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_414720_5164510 : ValidOutDegreeThreshold 414720 5164510 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 414720) (r := 5164510) (c₁ := 40) (k₁ := 10374) (d₁ := 125805) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_10374_125805) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_432000_5383440 : ValidOutDegreeThreshold 432000 5383440 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 432000) (r := 5383440) (c₁ := 39) (k₁ := 11088) (d₁ := 134604) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_11088_134604) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_446016_5550094 : ValidOutDegreeThreshold 446016 5550094 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 446016) (r := 5550094) (c₁ := 46) (k₁ := 9696) (d₁ := 117444) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_9696_117444) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_465408_5791699 : ValidOutDegreeThreshold 465408 5791699 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 465408) (r := 5791699) (c₁ := 48) (k₁ := 9696) (d₁ := 117444) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_9696_117444) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_484800_6033313 : ValidOutDegreeThreshold 484800 6033313 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 484800) (r := 6033313) (c₁ := 50) (k₁ := 9696) (d₁ := 117444) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_9696_117444) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_505440_6292578 : ValidOutDegreeThreshold 505440 6292578 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 505440) (r := 6292578) (c₁ := 60) (k₁ := 8424) (d₁ := 101864) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_8424_101864) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

private theorem cert_524288_6533318 : ValidOutDegreeThreshold 524288 6533318 :=
  validOutDegreeThreshold_of_checkSplit128_uncond (k := 524288) (r := 6533318) (c₁ := 58) (k₁ := 9048) (d₁ := 109518) (w₁ := 1) (ex₁ := false) (c₂ := 0) (k₂ := 0) (d₂ := 0) (w₂ := 0) (ex₂ := false) (fun _ => cert_9048_109518) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)

/-- Explicit upper bound `f(4) ≤ 16` on the Bermond–Thomassen number for `k = 4`. -/
theorem bermondThomassenNumber_four_le_sixteen : bermondThomassenNumber 4 ≤ 16 :=
  bermondThomassenNumber_le_of_valid validOutDegreeThreshold_four_sixteen

/-- Explicit upper bound `f(5) ≤ 22` on the Bermond–Thomassen number for `k = 5`. -/
theorem bermondThomassenNumber_five_le_twentytwo : bermondThomassenNumber 5 ≤ 22 :=
  bermondThomassenNumber_le_of_valid validOutDegreeThreshold_five_twentytwo

/-- Finite-range linear bound `ValidOutDegreeThreshold k (13 * k)` for all `1 ≤ k ≤ 524288`. -/
theorem validOutDegreeThreshold_thirteen_mul_of_le_524288 {k : ℕ}
    (hk_lo : 1 ≤ k) (hk_hi : k ≤ 524288) :
    ValidOutDegreeThreshold k (13 * k) := by
  by_cases h_0_139 : k ≤ 26304
  ·
    by_cases h_0_69 : k ≤ 2208
    ·
      by_cases h_0_34 : k ≤ 363
      ·
        by_cases h_0_17 : k ≤ 36
        ·
          by_cases h_0_8 : k ≤ 5
          ·
            by_cases h_0_4 : k ≤ 3
            ·
              by_cases h_0_2 : k ≤ 2
              ·
                by_cases h_0_1 : k ≤ 1
                ·
                  exact validOutDegreeThreshold_one_one.mono (by omega : k ≤ 1) (by omega : 1 ≤ 13 * k)
                ·
                  exact validOutDegreeThreshold_two_three.mono (by omega : k ≤ 2) (by omega : 3 ≤ 13 * k)
              ·
                exact validOutDegreeThreshold_three_five.mono (by omega : k ≤ 3) (by omega : 5 ≤ 13 * k)
            ·
              by_cases h_3_4 : k ≤ 4
              ·
                exact validOutDegreeThreshold_four_sixteen.mono (by omega : k ≤ 4) (by omega : 16 ≤ 13 * k)
              ·
                exact validOutDegreeThreshold_five_twentytwo.mono (by omega : k ≤ 5) (by omega : 22 ≤ 13 * k)
          ·
            by_cases h_5_8 : k ≤ 12
            ·
              by_cases h_5_6 : k ≤ 6
              ·
                exact cert_6_26.mono (by omega : k ≤ 6) (by omega : 26 ≤ 13 * k)
              ·
                exact cert_12_72.mono (by omega : k ≤ 12) (by omega : 72 ≤ 13 * k)
            ·
              by_cases h_7_8 : k ≤ 21
              ·
                exact cert_21_148.mono (by omega : k ≤ 21) (by omega : 148 ≤ 13 * k)
              ·
                exact cert_36_286.mono (by omega : k ≤ 36) (by omega : 286 ≤ 13 * k)
        ·
          by_cases h_9_17 : k ≤ 177
          ·
            by_cases h_9_13 : k ≤ 105
            ·
              by_cases h_9_11 : k ≤ 78
              ·
                by_cases h_9_10 : k ≤ 54
                ·
                  exact cert_54_463.mono (by omega : k ≤ 54) (by omega : 463 ≤ 13 * k)
                ·
                  exact cert_78_710.mono (by omega : k ≤ 78) (by omega : 710 ≤ 13 * k)
              ·
                exact cert_105_999.mono (by omega : k ≤ 105) (by omega : 999 ≤ 13 * k)
            ·
              by_cases h_12_13 : k ≤ 138
              ·
                exact cert_138_1363.mono (by omega : k ≤ 138) (by omega : 1363 ≤ 13 * k)
              ·
                exact cert_177_1807.mono (by omega : k ≤ 177) (by omega : 1807 ≤ 13 * k)
          ·
            by_cases h_14_17 : k ≤ 264
            ·
              by_cases h_14_15 : k ≤ 219
              ·
                exact cert_219_2296.mono (by omega : k ≤ 219) (by omega : 2296 ≤ 13 * k)
              ·
                exact cert_264_2831.mono (by omega : k ≤ 264) (by omega : 2831 ≤ 13 * k)
            ·
              by_cases h_16_17 : k ≤ 312
              ·
                exact cert_312_3411.mono (by omega : k ≤ 312) (by omega : 3411 ≤ 13 * k)
              ·
                exact cert_363_4038.mono (by omega : k ≤ 363) (by omega : 4038 ≤ 13 * k)
      ·
        by_cases h_18_34 : k ≤ 1032
        ·
          by_cases h_18_26 : k ≤ 672
          ·
            by_cases h_18_22 : k ≤ 534
            ·
              by_cases h_18_20 : k ≤ 474
              ·
                by_cases h_18_19 : k ≤ 417
                ·
                  exact cert_417_4711.mono (by omega : k ≤ 417) (by omega : 4711 ≤ 13 * k)
                ·
                  exact cert_474_5430.mono (by omega : k ≤ 474) (by omega : 5430 ≤ 13 * k)
              ·
                exact cert_534_6135.mono (by omega : k ≤ 534) (by omega : 6135 ≤ 13 * k)
            ·
              by_cases h_21_22 : k ≤ 600
              ·
                exact cert_600_6915.mono (by omega : k ≤ 600) (by omega : 6915 ≤ 13 * k)
              ·
                exact cert_672_7754.mono (by omega : k ≤ 672) (by omega : 7754 ≤ 13 * k)
          ·
            by_cases h_23_26 : k ≤ 840
            ·
              by_cases h_23_24 : k ≤ 756
              ·
                exact cert_756_8739.mono (by omega : k ≤ 756) (by omega : 8739 ≤ 13 * k)
              ·
                exact cert_840_9755.mono (by omega : k ≤ 840) (by omega : 9755 ≤ 13 * k)
            ·
              by_cases h_25_26 : k ≤ 936
              ·
                exact cert_936_10879.mono (by omega : k ≤ 936) (by omega : 10879 ≤ 13 * k)
              ·
                exact cert_1032_12119.mono (by omega : k ≤ 1032) (by omega : 12119 ≤ 13 * k)
        ·
          by_cases h_27_34 : k ≤ 1518
          ·
            by_cases h_27_30 : k ≤ 1260
            ·
              by_cases h_27_28 : k ≤ 1137
              ·
                exact cert_1137_13380.mono (by omega : k ≤ 1137) (by omega : 13380 ≤ 13 * k)
              ·
                exact cert_1260_14790.mono (by omega : k ≤ 1260) (by omega : 14790 ≤ 13 * k)
            ·
              by_cases h_29_30 : k ≤ 1386
              ·
                exact cert_1386_16307.mono (by omega : k ≤ 1386) (by omega : 16307 ≤ 13 * k)
              ·
                exact cert_1518_18014.mono (by omega : k ≤ 1518) (by omega : 18014 ≤ 13 * k)
          ·
            by_cases h_31_34 : k ≤ 1836
            ·
              by_cases h_31_32 : k ≤ 1674
              ·
                exact cert_1674_19725.mono (by omega : k ≤ 1674) (by omega : 19725 ≤ 13 * k)
              ·
                exact cert_1836_21677.mono (by omega : k ≤ 1836) (by omega : 21677 ≤ 13 * k)
            ·
              by_cases h_33_34 : k ≤ 2016
              ·
                exact cert_2016_23817.mono (by omega : k ≤ 2016) (by omega : 23817 ≤ 13 * k)
              ·
                exact cert_2208_26184.mono (by omega : k ≤ 2208) (by omega : 26184 ≤ 13 * k)
    ·
      by_cases h_35_69 : k ≤ 9048
      ·
        by_cases h_35_52 : k ≤ 4680
        ·
          by_cases h_35_43 : k ≤ 3384
          ·
            by_cases h_35_39 : k ≤ 2862
            ·
              by_cases h_35_37 : k ≤ 2625
              ·
                by_cases h_35_36 : k ≤ 2418
                ·
                  exact cert_2418_28679.mono (by omega : k ≤ 2418) (by omega : 28679 ≤ 13 * k)
                ·
                  exact cert_2625_31276.mono (by omega : k ≤ 2625) (by omega : 31276 ≤ 13 * k)
              ·
                exact cert_2862_34093.mono (by omega : k ≤ 2862) (by omega : 34093 ≤ 13 * k)
            ·
              by_cases h_38_39 : k ≤ 3120
              ·
                exact cert_3120_37166.mono (by omega : k ≤ 3120) (by omega : 37166 ≤ 13 * k)
              ·
                exact cert_3384_40346.mono (by omega : k ≤ 3384) (by omega : 40346 ≤ 13 * k)
          ·
            by_cases h_40_43 : k ≤ 3978
            ·
              by_cases h_40_41 : k ≤ 3672
              ·
                exact cert_3672_43839.mono (by omega : k ≤ 3672) (by omega : 43839 ≤ 13 * k)
              ·
                exact cert_3978_47572.mono (by omega : k ≤ 3978) (by omega : 47572 ≤ 13 * k)
            ·
              by_cases h_42_43 : k ≤ 4320
              ·
                exact cert_4320_51712.mono (by omega : k ≤ 4320) (by omega : 51712 ≤ 13 * k)
              ·
                exact cert_4680_56092.mono (by omega : k ≤ 4680) (by omega : 56092 ≤ 13 * k)
        ·
          by_cases h_44_52 : k ≤ 6786
          ·
            by_cases h_44_48 : k ≤ 5850
            ·
              by_cases h_44_46 : k ≤ 5418
              ·
                by_cases h_44_45 : k ≤ 5040
                ·
                  exact cert_5040_60477.mono (by omega : k ≤ 5040) (by omega : 60477 ≤ 13 * k)
                ·
                  exact cert_5418_65375.mono (by omega : k ≤ 5418) (by omega : 65375 ≤ 13 * k)
              ·
                exact cert_5850_70370.mono (by omega : k ≤ 5850) (by omega : 70370 ≤ 13 * k)
            ·
              by_cases h_47_48 : k ≤ 6300
              ·
                exact cert_6300_75998.mono (by omega : k ≤ 6300) (by omega : 75998 ≤ 13 * k)
              ·
                exact cert_6786_81806.mono (by omega : k ≤ 6786) (by omega : 81806 ≤ 13 * k)
          ·
            by_cases h_49_52 : k ≤ 7848
            ·
              by_cases h_49_50 : k ≤ 7296
              ·
                exact cert_7296_88053.mono (by omega : k ≤ 7296) (by omega : 88053 ≤ 13 * k)
              ·
                exact cert_7848_94801.mono (by omega : k ≤ 7848) (by omega : 94801 ≤ 13 * k)
            ·
              by_cases h_51_52 : k ≤ 8424
              ·
                exact cert_8424_101864.mono (by omega : k ≤ 8424) (by omega : 101864 ≤ 13 * k)
              ·
                exact cert_9048_109518.mono (by omega : k ≤ 9048) (by omega : 109518 ≤ 13 * k)
      ·
        by_cases h_53_69 : k ≤ 16344
        ·
          by_cases h_53_61 : k ≤ 12672
          ·
            by_cases h_53_57 : k ≤ 11088
            ·
              by_cases h_53_55 : k ≤ 10374
              ·
                by_cases h_53_54 : k ≤ 9696
                ·
                  exact cert_9696_117444.mono (by omega : k ≤ 9696) (by omega : 117444 ≤ 13 * k)
                ·
                  exact cert_10374_125805.mono (by omega : k ≤ 10374) (by omega : 125805 ≤ 13 * k)
              ·
                exact cert_11088_134604.mono (by omega : k ≤ 11088) (by omega : 134604 ≤ 13 * k)
            ·
              by_cases h_56_57 : k ≤ 11856
              ·
                exact cert_11856_144037.mono (by omega : k ≤ 11856) (by omega : 144037 ≤ 13 * k)
              ·
                exact cert_12672_153999.mono (by omega : k ≤ 12672) (by omega : 153999 ≤ 13 * k)
          ·
            by_cases h_58_61 : k ≤ 14430
            ·
              by_cases h_58_59 : k ≤ 13536
              ·
                exact cert_13536_164630.mono (by omega : k ≤ 13536) (by omega : 164630 ≤ 13 * k)
              ·
                exact cert_14430_175767.mono (by omega : k ≤ 14430) (by omega : 175767 ≤ 13 * k)
            ·
              by_cases h_60_61 : k ≤ 15366
              ·
                exact cert_15366_187323.mono (by omega : k ≤ 15366) (by omega : 187323 ≤ 13 * k)
              ·
                exact cert_16344_199474.mono (by omega : k ≤ 16344) (by omega : 199474 ≤ 13 * k)
        ·
          by_cases h_62_69 : k ≤ 20832
          ·
            by_cases h_62_65 : k ≤ 18486
            ·
              by_cases h_62_63 : k ≤ 17394
              ·
                exact cert_17394_212388.mono (by omega : k ≤ 17394) (by omega : 212388 ≤ 13 * k)
              ·
                exact cert_18486_225900.mono (by omega : k ≤ 18486) (by omega : 225900 ≤ 13 * k)
            ·
              by_cases h_64_65 : k ≤ 19635
              ·
                exact cert_19635_240083.mono (by omega : k ≤ 19635) (by omega : 240083 ≤ 13 * k)
              ·
                exact cert_20832_254658.mono (by omega : k ≤ 20832) (by omega : 254658 ≤ 13 * k)
          ·
            by_cases h_66_69 : k ≤ 23424
            ·
              by_cases h_66_67 : k ≤ 22080
              ·
                exact cert_22080_270094.mono (by omega : k ≤ 22080) (by omega : 270094 ≤ 13 * k)
              ·
                exact cert_23424_286729.mono (by omega : k ≤ 23424) (by omega : 286729 ≤ 13 * k)
            ·
              by_cases h_68_69 : k ≤ 24804
              ·
                exact cert_24804_304243.mono (by omega : k ≤ 24804) (by omega : 304243 ≤ 13 * k)
              ·
                exact cert_26304_322408.mono (by omega : k ≤ 26304) (by omega : 322408 ≤ 13 * k)
  ·
    by_cases h_70_139 : k ≤ 141372
    ·
      by_cases h_70_104 : k ≤ 67410
      ·
        by_cases h_70_87 : k ≤ 43008
        ·
          by_cases h_70_78 : k ≤ 34755
          ·
            by_cases h_70_74 : k ≤ 31136
            ·
              by_cases h_70_72 : k ≤ 29472
              ·
                by_cases h_70_71 : k ≤ 27840
                ·
                  exact cert_27840_341453.mono (by omega : k ≤ 27840) (by omega : 341453 ≤ 13 * k)
                ·
                  exact cert_29472_361701.mono (by omega : k ≤ 29472) (by omega : 361701 ≤ 13 * k)
              ·
                exact cert_31136_383149.mono (by omega : k ≤ 31136) (by omega : 383149 ≤ 13 * k)
            ·
              by_cases h_73_74 : k ≤ 32928
              ·
                exact cert_32928_404616.mono (by omega : k ≤ 32928) (by omega : 404616 ≤ 13 * k)
              ·
                exact cert_34755_427600.mono (by omega : k ≤ 34755) (by omega : 427600 ≤ 13 * k)
          ·
            by_cases h_75_78 : k ≤ 38688
            ·
              by_cases h_75_76 : k ≤ 36672
              ·
                exact cert_36672_451160.mono (by omega : k ≤ 36672) (by omega : 451160 ≤ 13 * k)
              ·
                exact cert_38688_476243.mono (by omega : k ≤ 38688) (by omega : 476243 ≤ 13 * k)
            ·
              by_cases h_77_78 : k ≤ 40800
              ·
                exact cert_40800_502534.mono (by omega : k ≤ 40800) (by omega : 502534 ≤ 13 * k)
              ·
                exact cert_43008_530036.mono (by omega : k ≤ 43008) (by omega : 530036 ≤ 13 * k)
        ·
          by_cases h_79_87 : k ≤ 55488
          ·
            by_cases h_79_83 : k ≤ 50208
            ·
              by_cases h_79_81 : k ≤ 47712
              ·
                by_cases h_79_80 : k ≤ 45312
                ·
                  exact cert_45312_558748.mono (by omega : k ≤ 45312) (by omega : 558748 ≤ 13 * k)
                ·
                  exact cert_47712_588673.mono (by omega : k ≤ 47712) (by omega : 588673 ≤ 13 * k)
              ·
                exact cert_50208_619811.mono (by omega : k ≤ 50208) (by omega : 619811 ≤ 13 * k)
            ·
              by_cases h_82_83 : k ≤ 52815
              ·
                exact cert_52815_652642.mono (by omega : k ≤ 52815) (by omega : 652642 ≤ 13 * k)
              ·
                exact cert_55488_685730.mono (by omega : k ≤ 55488) (by omega : 685730 ≤ 13 * k)
          ·
            by_cases h_84_87 : k ≤ 61215
            ·
              by_cases h_84_85 : k ≤ 58275
              ·
                exact cert_58275_720840.mono (by omega : k ≤ 58275) (by omega : 720840 ≤ 13 * k)
              ·
                exact cert_61215_757588.mono (by omega : k ≤ 61215) (by omega : 757588 ≤ 13 * k)
            ·
              by_cases h_86_87 : k ≤ 64260
              ·
                exact cert_64260_795665.mono (by omega : k ≤ 64260) (by omega : 795665 ≤ 13 * k)
              ·
                exact cert_67410_835057.mono (by omega : k ≤ 67410) (by omega : 835057 ≤ 13 * k)
      ·
        by_cases h_88_104 : k ≤ 101790
        ·
          by_cases h_88_96 : k ≤ 85056
          ·
            by_cases h_88_92 : k ≤ 77664
            ·
              by_cases h_88_90 : k ≤ 74112
              ·
                by_cases h_88_89 : k ≤ 70686
                ·
                  exact cert_70686_876023.mono (by omega : k ≤ 70686) (by omega : 876023 ≤ 13 * k)
                ·
                  exact cert_74112_918717.mono (by omega : k ≤ 74112) (by omega : 918717 ≤ 13 * k)
              ·
                exact cert_77664_963224.mono (by omega : k ≤ 77664) (by omega : 963224 ≤ 13 * k)
            ·
              by_cases h_91_92 : k ≤ 81312
              ·
                exact cert_81312_1008955.mono (by omega : k ≤ 81312) (by omega : 1008955 ≤ 13 * k)
              ·
                exact cert_85056_1055911.mono (by omega : k ≤ 85056) (by omega : 1055911 ≤ 13 * k)
          ·
            by_cases h_93_96 : k ≤ 93114
            ·
              by_cases h_93_94 : k ≤ 88992
              ·
                exact cert_88992_1105297.mono (by omega : k ≤ 88992) (by omega : 1105297 ≤ 13 * k)
              ·
                exact cert_93114_1156891.mono (by omega : k ≤ 93114) (by omega : 1156891 ≤ 13 * k)
            ·
              by_cases h_95_96 : k ≤ 97344
              ·
                exact cert_97344_1210162.mono (by omega : k ≤ 97344) (by omega : 1210162 ≤ 13 * k)
              ·
                exact cert_101790_1264360.mono (by omega : k ≤ 101790) (by omega : 1264360 ≤ 13 * k)
        ·
          by_cases h_97_104 : k ≤ 121338
          ·
            by_cases h_97_100 : k ≤ 111150
            ·
              by_cases h_97_98 : k ≤ 106344
              ·
                exact cert_106344_1322855.mono (by omega : k ≤ 106344) (by omega : 1322855 ≤ 13 * k)
              ·
                exact cert_111150_1381326.mono (by omega : k ≤ 111150) (by omega : 1381326 ≤ 13 * k)
            ·
              by_cases h_99_100 : k ≤ 116298
              ·
                exact cert_116298_1444854.mono (by omega : k ≤ 116298) (by omega : 1444854 ≤ 13 * k)
              ·
                exact cert_121338_1511160.mono (by omega : k ≤ 121338) (by omega : 1511160 ≤ 13 * k)
          ·
            by_cases h_101_104 : k ≤ 131072
            ·
              by_cases h_101_102 : k ≤ 126630
              ·
                exact cert_126630_1573654.mono (by omega : k ≤ 126630) (by omega : 1573654 ≤ 13 * k)
              ·
                exact cert_131072_1634692.mono (by omega : k ≤ 131072) (by omega : 1634692 ≤ 13 * k)
            ·
              by_cases h_103_104 : k ≤ 135864
              ·
                exact cert_135864_1691771.mono (by omega : k ≤ 135864) (by omega : 1691771 ≤ 13 * k)
              ·
                exact cert_141372_1763066.mono (by omega : k ≤ 141372) (by omega : 1763066 ≤ 13 * k)
    ·
      by_cases h_105_139 : k ≤ 272160
      ·
        by_cases h_105_122 : k ≤ 198288
        ·
          by_cases h_105_113 : k ≤ 168480
          ·
            by_cases h_105_109 : k ≤ 155520
            ·
              by_cases h_105_107 : k ≤ 152388
              ·
                by_cases h_105_106 : k ≤ 146880
                ·
                  exact cert_146880_1827839.mono (by omega : k ≤ 146880) (by omega : 1827839 ≤ 13 * k)
                ·
                  exact cert_152388_1902616.mono (by omega : k ≤ 152388) (by omega : 1902616 ≤ 13 * k)
              ·
                exact cert_155520_1933947.mono (by omega : k ≤ 155520) (by omega : 1933947 ≤ 13 * k)
            ·
              by_cases h_108_109 : k ≤ 161568
              ·
                exact cert_161568_2012558.mono (by omega : k ≤ 161568) (by omega : 2012558 ≤ 13 * k)
              ·
                exact cert_168480_2094235.mono (by omega : k ≤ 168480) (by omega : 2094235 ≤ 13 * k)
          ·
            by_cases h_110_113 : k ≤ 181764
            ·
              by_cases h_110_111 : k ≤ 174528
              ·
                exact cert_174528_2177226.mono (by omega : k ≤ 174528) (by omega : 2177226 ≤ 13 * k)
              ·
                exact cert_181764_2268102.mono (by omega : k ≤ 181764) (by omega : 2268102 ≤ 13 * k)
            ·
              by_cases h_112_113 : k ≤ 190080
              ·
                exact cert_190080_2362186.mono (by omega : k ≤ 190080) (by omega : 2362186 ≤ 13 * k)
              ·
                exact cert_198288_2470959.mono (by omega : k ≤ 198288) (by omega : 2470959 ≤ 13 * k)
        ·
          by_cases h_114_122 : k ≤ 237600
          ·
            by_cases h_114_118 : k ≤ 220320
            ·
              by_cases h_114_116 : k ≤ 211680
              ·
                by_cases h_114_115 : k ≤ 203616
                ·
                  exact cert_203616_2547473.mono (by omega : k ≤ 203616) (by omega : 2547473 ≤ 13 * k)
                ·
                  exact cert_211680_2634495.mono (by omega : k ≤ 211680) (by omega : 2634495 ≤ 13 * k)
              ·
                exact cert_220320_2743864.mono (by omega : k ≤ 220320) (by omega : 2743864 ≤ 13 * k)
            ·
              by_cases h_117_118 : k ≤ 229152
              ·
                exact cert_229152_2855184.mono (by omega : k ≤ 229152) (by omega : 2855184 ≤ 13 * k)
              ·
                exact cert_237600_2959467.mono (by omega : k ≤ 237600) (by omega : 2959467 ≤ 13 * k)
          ·
            by_cases h_119_122 : k ≤ 255168
            ·
              by_cases h_119_120 : k ≤ 246240
              ·
                exact cert_246240_3067277.mono (by omega : k ≤ 246240) (by omega : 3067277 ≤ 13 * k)
              ·
                exact cert_255168_3177053.mono (by omega : k ≤ 255168) (by omega : 3177053 ≤ 13 * k)
            ·
              by_cases h_121_122 : k ≤ 263520
              ·
                exact cert_263520_3282912.mono (by omega : k ≤ 263520) (by omega : 3282912 ≤ 13 * k)
              ·
                exact cert_272160_3388644.mono (by omega : k ≤ 272160) (by omega : 3388644 ≤ 13 * k)
      ·
        by_cases h_123_139 : k ≤ 384480
        ·
          by_cases h_123_131 : k ≤ 328320
          ·
            by_cases h_123_127 : k ≤ 302400
            ·
              by_cases h_123_125 : k ≤ 291648
              ·
                by_cases h_123_124 : k ≤ 281184
                ·
                  exact cert_281184_3514352.mono (by omega : k ≤ 281184) (by omega : 3514352 ≤ 13 * k)
                ·
                  exact cert_291648_3628583.mono (by omega : k ≤ 291648) (by omega : 3628583 ≤ 13 * k)
              ·
                exact cert_302400_3765802.mono (by omega : k ≤ 302400) (by omega : 3765802 ≤ 13 * k)
            ·
              by_cases h_126_127 : k ≤ 315360
              ·
                exact cert_315360_3929747.mono (by omega : k ≤ 315360) (by omega : 3929747 ≤ 13 * k)
              ·
                exact cert_328320_4086282.mono (by omega : k ≤ 328320) (by omega : 4086282 ≤ 13 * k)
          ·
            by_cases h_128_131 : k ≤ 354240
            ·
              by_cases h_128_129 : k ≤ 341280
              ·
                exact cert_341280_4253494.mono (by omega : k ≤ 341280) (by omega : 4253494 ≤ 13 * k)
              ·
                exact cert_354240_4413290.mono (by omega : k ≤ 354240) (by omega : 4413290 ≤ 13 * k)
            ·
              by_cases h_130_131 : k ≤ 368448
              ·
                exact cert_368448_4583772.mono (by omega : k ≤ 368448) (by omega : 4583772 ≤ 13 * k)
              ·
                exact cert_384480_4786088.mono (by omega : k ≤ 384480) (by omega : 4786088 ≤ 13 * k)
        ·
          by_cases h_132_139 : k ≤ 446016
          ·
            by_cases h_132_135 : k ≤ 414720
            ·
              by_cases h_132_133 : k ≤ 397536
              ·
                exact cert_397536_4946123.mono (by omega : k ≤ 397536) (by omega : 4946123 ≤ 13 * k)
              ·
                exact cert_414720_5164510.mono (by omega : k ≤ 414720) (by omega : 5164510 ≤ 13 * k)
            ·
              by_cases h_134_135 : k ≤ 432000
              ·
                exact cert_432000_5383440.mono (by omega : k ≤ 432000) (by omega : 5383440 ≤ 13 * k)
              ·
                exact cert_446016_5550094.mono (by omega : k ≤ 446016) (by omega : 5550094 ≤ 13 * k)
          ·
            by_cases h_136_139 : k ≤ 484800
            ·
              by_cases h_136_137 : k ≤ 465408
              ·
                exact cert_465408_5791699.mono (by omega : k ≤ 465408) (by omega : 5791699 ≤ 13 * k)
              ·
                exact cert_484800_6033313.mono (by omega : k ≤ 484800) (by omega : 6033313 ≤ 13 * k)
            ·
              by_cases h_138_139 : k ≤ 505440
              ·
                exact cert_505440_6292578.mono (by omega : k ≤ 505440) (by omega : 6292578 ≤ 13 * k)
              ·
                exact cert_524288_6533318.mono (by omega : k ≤ 524288) (by omega : 6533318 ≤ 13 * k)

end TruthMines.Results.BermondThomassenDisjointCycles
