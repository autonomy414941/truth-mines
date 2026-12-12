import TruthMines.TwinPrimeActiveTubeBounds.SimplexPolynomials

/-!
# Universal Ceiling `M_{3, ε} < 2`, `k = 3 → 4` Parity-Threshold Sign Flip, and Enlarged-Simplex Records

This module instantiates the exact `(k - 1)`-dimensional active-tube variational reduction and
universal Collatz-Wielandt bound (`ActiveTubeReduction.lean`) with three pure-kernel integer
polynomial certificates (`SimplexPolynomials.lean`):

1. **Universal `k = 3` Parity Ceiling Across All `0 ≤ ε < 1`
   (`enlargedMaynardConstant_two_le_universal`, `enlargedMaynardConstant_two_lt_two`)**:
   Certifies via a symmetric degree-`10` polynomial `certOnePoly` on `R_2` that
   `(A_3 φ)(u) ≥ (1 / 10) φ(u)` and `φ(u) ≥ 958 > 0` across `R_2`, proving
   `M_{3, ε} ≤ 2 - (1 - ε) / 10 < 2` for **all** `0 ≤ ε < 1` (sharpening Polymath8b Proposition 6.5's
   `M_{3, ε} ≤ (3 / 2) log 5 ≈ 2.41416` and blocking the Polymath8b Theorem 3.12 enlarged-simplex
   criterion `M_{3, ε} > 2 / θ` for `m = 1`, under its `EH`/`GEH` restrictions, across all
   `ε ∈ [0, 1)` even at `θ = 1`; note that Polymath8b Theorem 3.2(xii) instead obtains `DHL[3, 2]`
   under `GEH` via Theorems 3.14–3.15).
2. **New Lower Bound on `M_{3, ε}` (`enlargedMaynardConstant_two_ge_activeTube`,
   `enlargedMaynardConstant_two_record`)**:
   Certifies via a symmetric quartic `certTwoPoly` on `R_2` that for all `1 / 3 ≤ ε < 1`,
   `M_{3, ε} ≥ 2 - (48253040149 / 438791723898) (1 - ε) ≥ 2 - (10997 / 100000) (1 - ε)`, and in
   particular `M_{3, 56/113} ≥ 21973171 / 11300000 > 95863 / 50000 = 1.91726` (improving
   Polymath8b Remark 7.4's record `1.91726`).
3. **Exact `k = 3 → 4` Parity-Threshold Sign Flip and New Lower Bound on `M_{4, ε}`
   (`enlargedMaynardConstant_three_ge_activeTube`,
   `enlargedMaynardConstant_parity_threshold_crossing`,
   `enlargedMaynardConstant_three_record`)**:
   Certifies via a sign-changing symmetric sextic `certThreePoly` on `R_3` that the lowest
   eigenvalue of `A_4` is strictly negative
   (`μ_4^* ≤ -16278278572637 / 150264146243312 < -1083 / 10000 < 0`),
   yielding `M_{4, ε} ≥ 2 + (1083 / 10000) (1 - ε) > 2` for all `1 / 3 ≤ ε < 1` and
   `M_{4, 1/3} ≥ 10361 / 5000 = 2.0722 > 205411 / 100000 = 2.05411` (improving Polymath8b
   Remark 7.4's record `2.05411`).
-/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory

namespace TruthMines.TwinPrimeActiveTubeBounds

/-! ## Certificate One: Universal `k = 3` ceiling `M_{3, ε} ≤ 2 - (1 - ε) / 10 < 2` on `[0, 1)` -/

/-- Exact degree-`10` symmetric Collatz-Wielandt certificate polynomial on `R_2`. -/
def certOnePoly : PolyTwo :=
  [[10000, -33700, 106830, -267720, 503160, -703332, 730170, -559320, 307440, -111010, 19851], [-33700, 74880, -201240, 493920, -936180, 1325520, -1418760, 1178640, -691380, 203840], [106830, -201240, 435960, -894600, 1404900, -1620360, 1386000, -925200, 342900], [-267720, 493920, -894600, 1423800, -1646400, 1320480, -683760, 237600], [503160, -936180, 1404900, -1646400, 1288350, -616140, 119280], [-703332, 1325520, -1620360, 1320480, -616140, 125244], [730170, -1418760, 1386000, -683760, 119280], [-559320, 1178640, -925200, 237600], [307440, -691380, 342900], [-111010, 203840], [19851]]

noncomputable def certOneProfile (u : Fin 2 → ℝ) : ℝ :=
  evalStdTwo (u 0) (u 1) certOnePoly

private def certOneExcessPoly : PolyTwo :=
  addTwo certOnePoly [[-958]]

private def certOneGapPoly : PolyTwo :=
  addTwo (boundaryDefectPolyTwo 27720 certOnePoly) (scaleTwo (-2772) certOnePoly)

private lemma certOne_swap : swapXYTwo certOnePoly = certOnePoly := rfl
private lemma certOne_div : dividesIndices 27720 0 certOnePoly.length = true := rfl
private lemma certOneExcess_deg : degBoundPlane 10 0 0 certOneExcessPoly = true := rfl
private lemma certOneExcess_nonneg : allNonnegTwo (stdToBaryTwo 10 certOneExcessPoly) = true := rfl
private lemma certOneGap_deg : degBoundPlane 11 0 0 certOneGapPoly = true := rfl
private lemma certOneGap_nonneg : allNonnegTwo (stdToBaryTwo 11 certOneGapPoly) = true := rfl

lemma certOneProfile_pos_on_standardSimplex {u : Fin 2 → ℝ} (hu : u ∈ standardSimplex 2) :
    0 < certOneProfile u := by
  have hnonneg := evalBaryPlane_nonneg_on_standardSimplex 10 certOneExcess_nonneg hu
  rw [(evalBaryPlane_stdToBaryTwo 10 certOneExcessPoly certOneExcess_deg (u 0) (u 1)).1] at hnonneg
  unfold certOneExcessPoly at hnonneg
  rw [evalStdTwo_addTwo] at hnonneg
  have hconst : evalStdTwo (u 0) (u 1) [[-958]] = -958 := by
    simp [evalStdTwo, evalStdOne]
  rw [hconst] at hnonneg
  unfold certOneProfile
  linarith

lemma certOneProfile_collatzWielandt {u : Fin 2 → ℝ} (hu : u ∈ standardSimplex 2) :
    ((1 : ℝ) / 10) * certOneProfile u ≤ boundaryDefectOp certOneProfile u := by
  have hnonneg := evalBaryPlane_nonneg_on_standardSimplex 11 certOneGap_nonneg hu
  rw [(evalBaryPlane_stdToBaryTwo 11 certOneGapPoly certOneGap_deg (u 0) (u 1)).1] at hnonneg
  unfold certOneGapPoly at hnonneg
  rw [evalStdTwo_addTwo, evalStdTwo_boundaryDefectPolyTwo 27720 certOnePoly certOne_swap
    certOne_div u, evalStdTwo_scaleTwo] at hnonneg
  change (0 : ℝ) ≤ (27720 : ℝ) * boundaryDefectOp certOneProfile u +
    ((-2772 : Int) : ℝ) * certOneProfile u at hnonneg
  push_cast at hnonneg
  linarith

/-- **Universal `k = 3` Enlarged-Simplex Ceiling**:
For **every** `ε ∈ [0, 1)` (with no restriction to `ε ≥ 1 / 3`),
`M_{3, ε} ≤ 2 - (1 - ε) / 10`. -/
theorem enlargedMaynardConstant_two_le_universal {eps : ℝ}
    (heps_lo : 0 ≤ eps) (heps_hi : eps < 1) :
    enlargedMaynardConstant 2 eps ≤ 2 - (1 - eps) / 10 := by
  have hbound := enlargedMaynardConstant_le_of_collatzWielandt (m := 1) (mu := (1 : ℝ) / 10)
    heps_lo heps_hi (continuous_evalStdTwo certOnePoly)
    (isCoordSymmetric_of_swapXYTwo certOne_swap)
    (fun _ hu => certOneProfile_pos_on_standardSimplex hu)
    (fun _ hu => certOneProfile_collatzWielandt hu)
    (by linarith)
  linarith

/-- **Strict Parity-Threshold Obstruction on `M_{3, ε}` Across All `0 ≤ ε < 1`**:
For every `ε ∈ [0, 1)`, `M_{3, ε} < 2`, blocking the Polymath8b Theorem 3.12 enlarged-simplex
criterion `M_{3, ε} > 2 / θ` (`m = 1`, under its `EH`/`GEH` restrictions) at every enlargement
parameter `ε ∈ [0, 1)` even at `θ = 1` (whereas Polymath8b Theorem 3.2(xii) obtains `DHL[3, 2]`
under `GEH` via Theorems 3.14–3.15). -/
theorem enlargedMaynardConstant_two_lt_two {eps : ℝ}
    (heps_lo : 0 ≤ eps) (heps_hi : eps < 1) :
    enlargedMaynardConstant 2 eps < 2 := by
  have hle := enlargedMaynardConstant_two_le_universal heps_lo heps_hi
  linarith

/-! ## Certificate Two: New world-record lower bound on `M_{3, ε}` (`1.944528… > 1.91726`) -/

/-- Exact symmetric quartic active-tube test profile on `R_2`. -/
def certTwoPoly : PolyTwo :=
  [[2000, -5715, 11158, -11266, 4335], [-5715, 9167, -10434, 5011], [11158, -10434, 5014], [-11266, 5011], [4335]]

noncomputable def certTwoProfile (u : Fin 2 → ℝ) : ℝ :=
  evalStdTwo (u 0) (u 1) certTwoPoly

private def certTwoScale : Nat := factNat 11
private def certTwoSqPoly : PolyTwo := mulTwo certTwoPoly certTwoPoly
private def certTwoDefectProd : PolyTwo :=
  mulTwo certTwoPoly (boundaryDefectPolyTwo 60 certTwoPoly)

private lemma certTwo_swap : swapXYTwo certTwoPoly = certTwoPoly := rfl
private lemma certTwo_div : dividesIndices 60 0 certTwoPoly.length = true := rfl
private lemma certTwoSq_valid : validScalePlaneTwo certTwoScale 0 certTwoSqPoly = true := rfl
private lemma certTwoProd_valid : validScalePlaneTwo certTwoScale 0 certTwoDefectProd = true := rfl
private lemma certTwoSq_int_eq : intPlaneTwo certTwoScale 0 certTwoSqPoly = 7020667582368 := rfl
private lemma certTwoProd_int_eq : intPlaneTwo certTwoScale 0 certTwoDefectProd = 46322918543040 := rfl
private lemma certTwoScale_pos : 0 < certTwoScale := by decide

/-- **Active-Tube Affine Lower Bound on `M_{3, ε}` Across `[1 / 3, 1)`**:
For every `ε ∈ [1 / 3, 1)`,
`M_{3, ε} ≥ 2 - (48253040149 / 438791723898) (1 - ε) ≥ 2 - (10997 / 100000) (1 - ε)`. -/
theorem enlargedMaynardConstant_two_ge_activeTube {eps : ℝ}
    (heps_lo : (1 : ℝ) / 3 ≤ eps) (heps_hi : eps < 1) :
    2 - ((10997 : ℝ) / 100000) * (1 - eps) ≤ enlargedMaynardConstant 2 eps ∧
      2 - ((48253040149 : ℝ) / 438791723898) * (1 - eps) ≤
        enlargedMaynardConstant 2 eps := by
  have hM_pos : (0 : ℝ) < (certTwoScale : ℝ) := Nat.cast_pos.mpr certTwoScale_pos
  have hden_eq := intPlaneTwo_eq_setIntegral certTwoScale certTwoSqPoly certTwoSq_valid
  rw [certTwoSq_int_eq] at hden_eq
  have hI_eq : standardSimplexEnergy 2 certTwoProfile = (7020667582368 : ℝ) / (certTwoScale : ℝ) := by
    unfold standardSimplexEnergy simplexEnergy certTwoProfile
    have hcongr : (∫ u in dilatedSimplex 2 1, (evalStdTwo (u 0) (u 1) certTwoPoly) ^ 2) =
        ∫ u in standardSimplex 2, evalStdTwo (u 0) (u 1) certTwoSqPoly := by
      refine setIntegral_congr_fun (measurableSet_standardSimplex 2) (fun u _ => ?_)
      dsimp [certTwoSqPoly]
      rw [evalStdTwo_mulTwo, sq]
    rw [hcongr]
    exact eq_div_of_mul_eq hM_pos.ne' (by push_cast at hden_eq; linarith)
  have hI_pos : 0 < standardSimplexEnergy 2 certTwoProfile := by
    rw [hI_eq]; positivity
  have hnum_eq := intPlaneTwo_eq_setIntegral certTwoScale certTwoDefectProd certTwoProd_valid
  rw [certTwoProd_int_eq] at hnum_eq
  have hQ_eq : (∫ u in standardSimplex 2, certTwoProfile u * boundaryDefectOp certTwoProfile u) =
      (46322918543040 : ℝ) / ((60 : ℝ) * (certTwoScale : ℝ)) := by
    have h60 : ((60 : ℝ) * (certTwoScale : ℝ)) *
        (∫ u in standardSimplex 2, certTwoProfile u * boundaryDefectOp certTwoProfile u) =
        (certTwoScale : ℝ) * ∫ u in standardSimplex 2,
          evalStdTwo (u 0) (u 1) certTwoDefectProd := by
      rw [mul_comm (60 : ℝ), mul_assoc]
      congr 1
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_standardSimplex 2) (fun u _ => ?_)
      dsimp only [certTwoDefectProd]
      rw [evalStdTwo_mulTwo, evalStdTwo_boundaryDefectPolyTwo 60 certTwoPoly certTwo_swap
        certTwo_div u]
      unfold certTwoProfile
      ring
    exact eq_div_of_mul_eq (by positivity) (by push_cast at hnum_eq; linarith)
  have hRay : (∫ u in standardSimplex 2, certTwoProfile u * boundaryDefectOp certTwoProfile u) ≤
      ((48253040149 : ℝ) / 438791723898) * standardSimplexEnergy 2 certTwoProfile := by
    rw [hQ_eq, hI_eq]
    have hM_ne : (certTwoScale : ℝ) ≠ 0 := hM_pos.ne'
    have hEq : (46322918543040 : ℝ) / ((60 : ℝ) * (certTwoScale : ℝ)) =
        ((48253040149 : ℝ) / 438791723898) * ((7020667582368 : ℝ) / (certTwoScale : ℝ)) := by
      field_simp [hM_ne]; norm_num
    exact hEq.le
  have hexact := enlargedMaynardConstant_ge_of_activeTubeRayleigh (m := 1)
    (mu_bar := (48253040149 : ℝ) / 438791723898) heps_lo heps_hi
    (continuous_evalStdTwo certTwoPoly) (isCoordSymmetric_of_swapXYTwo certTwo_swap)
    hI_pos hRay (by nlinarith)
  refine ⟨?_, hexact⟩
  have h1 : 0 ≤ 1 - eps := by linarith
  have h2 : ((48253040149 : ℝ) / 438791723898) ≤ (10997 : ℝ) / 100000 := by norm_num
  nlinarith

/-- **Improved Enlarged-Simplex Lower Bound at `k = 3` (`1.944528… > 1.91726`)**:
At Polymath8b Remark 7.4's benchmark parameter `ε = 56 / 113`,
`M_{3, 56/113} ≥ 21973171 / 11300000 > 95863 / 50000 = 1.91726`. -/
theorem enlargedMaynardConstant_two_record :
    ((21973171 : ℝ) / 11300000) ≤ enlargedMaynardConstant 2 ((56 : ℝ) / 113) ∧
      ((95863 : ℝ) / 50000) < (21973171 : ℝ) / 11300000 := by
  have hge := (enlargedMaynardConstant_two_ge_activeTube (eps := (56 : ℝ) / 113)
    (by norm_num) (by norm_num)).1
  exact ⟨by linarith, by norm_num⟩

/-! ## Certificate Three: `k = 3 → 4` parity-threshold sign flip & `M_{4, 1/3} ≥ 2.0722 > 2.05411` -/

/-- Exact sign-changing symmetric sextic active-tube profile on `R_3` witnessing `μ_4^* < 0`. -/
def certThreePoly : PolyThree :=
  [[[2500, -12263, 48330, -118440, 165525, -120404, 35232], [-12263, 41092, -117048, 204263, -184706, 65969], [48330, -117048, 217539, -227039, 94538], [-118440, 204263, -227039, 107199], [165525, -184706, 94538], [-120404, 65969], [35232]], [[-12263, 41092, -117048, 204263, -184706, 65969], [41092, -81206, 154398, -173878, 78057], [-117048, 154398, -167720, 84729], [204263, -173878, 84729], [-184706, 78057], [65969]], [[48330, -117048, 217539, -227039, 94538], [-117048, 154398, -167720, 84729], [217539, -167720, 77687], [-227039, 84729], [94538]], [[-118440, 204263, -227039, 107199], [204263, -173878, 84729], [-227039, 84729], [107199]], [[165525, -184706, 94538], [-184706, 78057], [94538]], [[-120404, 65969], [65969]], [[35232]]]

noncomputable def certThreeProfile (u : Fin 3 → ℝ) : ℝ :=
  evalStdThree (u 0) (u 1) (u 2) certThreePoly

private def certThreeScale : Nat := factNat 16
private def certThreeSqPoly : PolyThree := mulThree certThreePoly certThreePoly
private def certThreeDefectVal : PolyThree :=
  [[[-133530, 1018178, -7896714, 37450350, -99141000, 143733030, -106540378, 31518754], [1018178, -5655678, 31970995, -110014940, 204036735, -187948054, 67293163], [-7896714, 31970995, -114518320, 246499050, -267665755, 112100527], [37450350, -110014940, 246499050, -301748020, 144803925], [-99141000, 204036735, -267665755, 144803925], [143733030, -187948054, 112100527], [-106540378, 67293163], [31518754]], [[1018178, -5655678, 31970995, -110014940, 204036735, -187948054, 67293163], [-5655678, 17669400, -67579680, 163399320, -195397860, 88197900], [31970995, -67579680, 150618300, -203241360, 108076080], [-110014940, 163399320, -203241360, 116195940], [204036735, -195397860, 108076080], [-187948054, 88197900], [67293163]], [[-7896714, 31970995, -114518320, 246499050, -267665755, 112100527], [31970995, -67579680, 150618300, -203241360, 108076080], [-114518320, 150618300, -178698660, 103800900], [246499050, -203241360, 103800900], [-267665755, 108076080], [112100527]], [[37450350, -110014940, 246499050, -301748020, 144803925], [-110014940, 163399320, -203241360, 116195940], [246499050, -203241360, 103800900], [-301748020, 116195940], [144803925]], [[-99141000, 204036735, -267665755, 144803925], [204036735, -195397860, 108076080], [-267665755, 108076080], [144803925]], [[143733030, -187948054, 112100527], [-187948054, 88197900], [112100527]], [[-106540378, 67293163], [67293163]], [[31518754]]]

private lemma certThreeDefectVal_eq :
    boundaryDefectPolyThree 420 certThreePoly = certThreeDefectVal := rfl

private def certThreeDefectProd : PolyThree :=
  mulThree certThreePoly certThreeDefectVal

private lemma certThree_swapXY : swapXYThree certThreePoly = certThreePoly := rfl
private lemma certThree_swapYZ : swapYZThree certThreePoly = certThreePoly := rfl
private lemma certThree_div : dividesIndices 420 0 certThreePoly.length = true := rfl
private lemma certThreeSq_valid : validScaleCubeThree certThreeScale 0 certThreeSqPoly = true := rfl
private lemma certThreeProd_valid :
    validScaleCubeThree certThreeScale 0 certThreeDefectProd = true := rfl
private lemma certThreeSq_int_eq : intCubeThree certThreeScale 0 certThreeSqPoly = 346208592944590848 := rfl
private lemma certThreeProd_int_eq :
    intCubeThree certThreeScale 0 certThreeDefectProd = (-15752164609169372160 : Int) := rfl
private lemma certThreeScale_pos : 0 < certThreeScale := by decide

/-- **Active-Tube Affine Lower Bound and Negative Ground-State Sign Flip on `M_{4, ε}`**:
For every `ε ∈ [1 / 3, 1)`,
`M_{4, ε} ≥ 2 + (16278278572637 / 150264146243312) (1 - ε) ≥ 2 + (1083 / 10000) (1 - ε)`. -/
theorem enlargedMaynardConstant_three_ge_activeTube {eps : ℝ}
    (heps_lo : (1 : ℝ) / 3 ≤ eps) (heps_hi : eps < 1) :
    2 + ((1083 : ℝ) / 10000) * (1 - eps) ≤ enlargedMaynardConstant 3 eps ∧
      2 + ((16278278572637 : ℝ) / 150264146243312) * (1 - eps) ≤
        enlargedMaynardConstant 3 eps := by
  have hM_pos : (0 : ℝ) < (certThreeScale : ℝ) := Nat.cast_pos.mpr certThreeScale_pos
  have hden_eq := intCubeThree_eq_setIntegral certThreeScale certThreeSqPoly certThreeSq_valid
  rw [certThreeSq_int_eq] at hden_eq
  have hI_eq : standardSimplexEnergy 3 certThreeProfile =
      (346208592944590848 : ℝ) / (certThreeScale : ℝ) := by
    unfold standardSimplexEnergy simplexEnergy certThreeProfile
    have hcongr : (∫ u in dilatedSimplex 3 1, (evalStdThree (u 0) (u 1) (u 2) certThreePoly) ^ 2) =
        ∫ u in standardSimplex 3, evalStdThree (u 0) (u 1) (u 2) certThreeSqPoly := by
      refine setIntegral_congr_fun (measurableSet_standardSimplex 3) (fun u _ => ?_)
      dsimp [certThreeSqPoly]
      rw [evalStdThree_mulThree, sq]
    rw [hcongr]
    exact eq_div_of_mul_eq hM_pos.ne' (by push_cast at hden_eq; linarith)
  have hI_pos : 0 < standardSimplexEnergy 3 certThreeProfile := by
    rw [hI_eq]; positivity
  have hnum_eq := intCubeThree_eq_setIntegral certThreeScale certThreeDefectProd certThreeProd_valid
  rw [certThreeProd_int_eq] at hnum_eq
  have hQ_eq : (∫ u in standardSimplex 3,
      certThreeProfile u * boundaryDefectOp certThreeProfile u) =
      (-15752164609169372160 : ℝ) / ((420 : ℝ) * (certThreeScale : ℝ)) := by
    have h420 : ((420 : ℝ) * (certThreeScale : ℝ)) *
        (∫ u in standardSimplex 3, certThreeProfile u * boundaryDefectOp certThreeProfile u) =
        (certThreeScale : ℝ) * ∫ u in standardSimplex 3,
          evalStdThree (u 0) (u 1) (u 2) certThreeDefectProd := by
      rw [mul_comm (420 : ℝ), mul_assoc]
      congr 1
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_standardSimplex 3) (fun u _ => ?_)
      dsimp only [certThreeDefectProd]
      rw [evalStdThree_mulThree, ← certThreeDefectVal_eq,
        evalStdThree_boundaryDefectPolyThree 420 certThreePoly
          certThree_swapXY certThree_swapYZ certThree_div u]
      unfold certThreeProfile
      ring
    exact eq_div_of_mul_eq (by positivity) (by push_cast at hnum_eq; linarith)
  have hRay : (∫ u in standardSimplex 3,
      certThreeProfile u * boundaryDefectOp certThreeProfile u) ≤
      (-(16278278572637 : ℝ) / 150264146243312) * standardSimplexEnergy 3 certThreeProfile := by
    rw [hQ_eq, hI_eq]
    have hM_ne : (certThreeScale : ℝ) ≠ 0 := hM_pos.ne'
    have hEq : (-15752164609169372160 : ℝ) / ((420 : ℝ) * (certThreeScale : ℝ)) =
        (-(16278278572637 : ℝ) / 150264146243312) * ((346208592944590848 : ℝ) / (certThreeScale : ℝ)) := by
      field_simp [hM_ne]; norm_num
    exact hEq.le
  have hexact := enlargedMaynardConstant_ge_of_activeTubeRayleigh (m := 2)
    (mu_bar := -(16278278572637 : ℝ) / 150264146243312) heps_lo heps_hi
    (continuous_evalStdThree certThreePoly)
    (isCoordSymmetric_of_swapsThree certThree_swapXY certThree_swapYZ)
    hI_pos hRay (by nlinarith)
  have hexact' : 2 + ((16278278572637 : ℝ) / 150264146243312) * (1 - eps) ≤
      enlargedMaynardConstant 3 eps := by linarith
  refine ⟨?_, hexact'⟩
  have h1 : 0 ≤ 1 - eps := by linarith
  have h2 : ((1083 : ℝ) / 10000) ≤ (16278278572637 : ℝ) / 150264146243312 := by norm_num
  nlinarith

/-- **Exact `k = 3 → 4` Parity-Threshold Crossing Across `[1 / 3, 1)`**:
For every `ε ∈ [1 / 3, 1)`, `M_{3, ε} < 2 < M_{4, ε}`. -/
theorem enlargedMaynardConstant_parity_threshold_crossing {eps : ℝ}
    (heps_lo : (1 : ℝ) / 3 ≤ eps) (heps_hi : eps < 1) :
    enlargedMaynardConstant 2 eps < 2 ∧ 2 < enlargedMaynardConstant 3 eps := by
  refine ⟨enlargedMaynardConstant_two_lt_two (by linarith) heps_hi, ?_⟩
  have hge := (enlargedMaynardConstant_three_ge_activeTube heps_lo heps_hi).1
  linarith

/-- **Improved Enlarged-Simplex Lower Bound at `k = 4` (`2.0722 > 2.05411`)**:
At `ε = 1 / 3`, `M_{4, 1/3} ≥ 10361 / 5000 = 2.0722 > 205411 / 100000 = 2.05411`
(sharpening Polymath8b Remark 7.4's record `2.05411`). -/
theorem enlargedMaynardConstant_three_record :
    ((10361 : ℝ) / 5000) ≤ enlargedMaynardConstant 3 ((1 : ℝ) / 3) ∧
      ((205411 : ℝ) / 100000) < (10361 : ℝ) / 5000 := by
  have hge := (enlargedMaynardConstant_three_ge_activeTube (eps := (1 : ℝ) / 3)
    le_rfl (by norm_num)).1
  exact ⟨by linarith, by norm_num⟩

end TruthMines.TwinPrimeActiveTubeBounds
