module

public import TruthMines.Results.TwinPrimeActiveTubeBounds.SimplexPolynomials

/-!
# Universal Ceiling `M_{3, ε} < 2`, `k = 3 → 4` Parity-Threshold Sign Flip, and Enlarged-Simplex Records

This module instantiates the exact `(k - 1)`-dimensional active-tube variational reduction and
universal Collatz-Wielandt bound (`ActiveTubeReduction.lean`) with three pure-kernel integer
polynomial certificates (`SimplexPolynomials.lean`):

1. **Universal `k = 3` Parity Ceiling Across All `0 ≤ ε < 1`
   (`enlargedMaynardConstant_two_le_universal`, `enlargedMaynardConstant_two_lt_two`)**:
   Certifies via a symmetric degree-`10` polynomial `cert1Poly` on `R_2` that
   `(A_3 φ)(u) ≥ (1 / 10) φ(u)` and `φ(u) ≥ 958 > 0` across `R_2`, proving
   `M_{3, ε} ≤ 2 - (1 - ε) / 10 < 2` for **all** `0 ≤ ε < 1` (sharpening Polymath8b Proposition 6.5's
   `M_{3, ε} ≤ (3 / 2) log 5 ≈ 2.41416` and blocking the Polymath8b Theorem 3.12 enlarged-simplex
   criterion `M_{3, ε} > 2 / θ` for `m = 1`, under its `EH`/`GEH` restrictions, across all
   `ε ∈ [0, 1)` even at `θ = 1`; note that Polymath8b Theorem 3.2(xii) instead obtains `DHL[3, 2]`
   under `GEH` via Theorems 3.14–3.15).
2. **New Lower Bound on `M_{3, ε}` (`enlargedMaynardConstant_two_ge_activeTube`,
   `enlargedMaynardConstant_two_record`)**:
   Certifies via a symmetric quartic `cert2Poly` on `R_2` that for all `1 / 3 ≤ ε < 1`,
   `M_{3, ε} ≥ 2 - (48253040149 / 438791723898) (1 - ε) ≥ 2 - (10997 / 100000) (1 - ε)`, and in
   particular `M_{3, 56/113} ≥ 21973171 / 11300000 > 95863 / 50000 = 1.91726` (improving
   Polymath8b Remark 7.4's record `1.91726`).
3. **Exact `k = 3 → 4` Parity-Threshold Sign Flip and New Lower Bound on `M_{4, ε}`
   (`enlargedMaynardConstant_three_ge_activeTube`,
   `enlargedMaynardConstant_parity_threshold_crossing`,
   `enlargedMaynardConstant_three_record`)**:
   Certifies via a sign-changing symmetric sextic `cert3Poly` on `R_3` that the lowest
   eigenvalue of `A_4` is strictly negative
   (`μ_4^* ≤ -16278278572637 / 150264146243312 < -1083 / 10000 < 0`),
   yielding `M_{4, ε} ≥ 2 + (1083 / 10000) (1 - ε) > 2` for all `1 / 3 ≤ ε < 1` and
   `M_{4, 1/3} ≥ 10361 / 5000 = 2.0722 > 205411 / 100000 = 2.05411` (improving Polymath8b
   Remark 7.4's record `2.05411`).
-/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory

open TruthMines.Core.NumberTheory.Sieve

@[expose] public section

namespace TruthMines.Results.TwinPrimeActiveTubeBounds

/-! ## Certificate 1: Universal `k = 3` ceiling `M_{3, ε} ≤ 2 - (1 - ε) / 10 < 2` on `[0, 1)` -/

/-- Exact degree-`10` symmetric Collatz-Wielandt certificate polynomial on `R_2`. -/
def cert1Poly : PolyTwo :=
  [[10000, -33700, 106830, -267720, 503160, -703332, 730170, -559320, 307440, -111010, 19851], [-33700, 74880, -201240, 493920, -936180, 1325520, -1418760, 1178640, -691380, 203840], [106830, -201240, 435960, -894600, 1404900, -1620360, 1386000, -925200, 342900], [-267720, 493920, -894600, 1423800, -1646400, 1320480, -683760, 237600], [503160, -936180, 1404900, -1646400, 1288350, -616140, 119280], [-703332, 1325520, -1620360, 1320480, -616140, 125244], [730170, -1418760, 1386000, -683760, 119280], [-559320, 1178640, -925200, 237600], [307440, -691380, 342900], [-111010, 203840], [19851]]

noncomputable def cert1Profile (u : Fin 2 → ℝ) : ℝ :=
  evalStdTwo (u 0) (u 1) cert1Poly

private def cert1ExcessPoly : PolyTwo :=
  addTwo cert1Poly [[-958]]

private def cert1GapPoly : PolyTwo :=
  addTwo (boundaryDefectPolyTwo 27720 cert1Poly) (scaleTwo (-2772) cert1Poly)

private lemma cert1_swap : swapXYTwo cert1Poly = cert1Poly := rfl
private lemma cert1_div : dividesIndices 27720 0 cert1Poly.length = true := rfl
private lemma cert1Excess_deg : degBoundPlane 10 0 0 cert1ExcessPoly = true := rfl
private lemma cert1Excess_nonneg : allNonnegTwo (stdToBaryTwo 10 cert1ExcessPoly) = true := rfl
private lemma cert1Gap_deg : degBoundPlane 11 0 0 cert1GapPoly = true := rfl
private lemma cert1Gap_nonneg : allNonnegTwo (stdToBaryTwo 11 cert1GapPoly) = true := rfl

lemma cert1Profile_pos_on_standardSimplex {u : Fin 2 → ℝ} (hu : u ∈ standardSimplex 2) :
    0 < cert1Profile u := by
  have hnonneg := evalBaryPlane_nonneg_on_standardSimplex 10 cert1Excess_nonneg hu
  rw [(evalBaryPlane_stdToBaryTwo 10 cert1ExcessPoly cert1Excess_deg (u 0) (u 1)).1] at hnonneg
  unfold cert1ExcessPoly at hnonneg
  rw [evalStdTwo_addTwo] at hnonneg
  have hconst : evalStdTwo (u 0) (u 1) [[-958]] = -958 := by
    simp [evalStdTwo, evalStdOne]
  rw [hconst] at hnonneg
  unfold cert1Profile
  linarith

lemma cert1Profile_collatzWielandt {u : Fin 2 → ℝ} (hu : u ∈ standardSimplex 2) :
    ((1 : ℝ) / 10) * cert1Profile u ≤ boundaryDefectOp cert1Profile u := by
  have hnonneg := evalBaryPlane_nonneg_on_standardSimplex 11 cert1Gap_nonneg hu
  rw [(evalBaryPlane_stdToBaryTwo 11 cert1GapPoly cert1Gap_deg (u 0) (u 1)).1] at hnonneg
  unfold cert1GapPoly at hnonneg
  rw [evalStdTwo_addTwo, evalStdTwo_boundaryDefectPolyTwo 27720 cert1Poly cert1_swap
    cert1_div u, evalStdTwo_scaleTwo] at hnonneg
  change (0 : ℝ) ≤ (27720 : ℝ) * boundaryDefectOp cert1Profile u +
    ((-2772 : Int) : ℝ) * cert1Profile u at hnonneg
  push_cast at hnonneg
  linarith

/-- **Universal `k = 3` Enlarged-Simplex Ceiling**:
For **every** `ε ∈ [0, 1)` (with no restriction to `ε ≥ 1 / 3`),
`M_{3, ε} ≤ 2 - (1 - ε) / 10`. -/
theorem enlargedMaynardConstant_two_le_universal {eps : ℝ}
    (heps_lo : 0 ≤ eps) (heps_hi : eps < 1) :
    enlargedMaynardConstant 2 eps ≤ 2 - (1 - eps) / 10 := by
  have hbound := enlargedMaynardConstant_le_of_collatzWielandt (m := 1) (mu := (1 : ℝ) / 10)
    heps_lo heps_hi (continuous_evalStdTwo cert1Poly)
    (isCoordSymmetric_of_swapXYTwo cert1_swap)
    (fun _ hu => cert1Profile_pos_on_standardSimplex hu)
    (fun _ hu => cert1Profile_collatzWielandt hu)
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

/-! ## Certificate 2: New world-record lower bound on `M_{3, ε}` (`1.944528… > 1.91726`) -/

/-- Exact symmetric quartic active-tube test profile on `R_2`. -/
def cert2Poly : PolyTwo :=
  [[2000, -5715, 11158, -11266, 4335], [-5715, 9167, -10434, 5011], [11158, -10434, 5014], [-11266, 5011], [4335]]

noncomputable def cert2Profile (u : Fin 2 → ℝ) : ℝ :=
  evalStdTwo (u 0) (u 1) cert2Poly

private def cert2Scale : Nat := factNat 11
private def cert2SqPoly : PolyTwo := mulTwo cert2Poly cert2Poly
private def cert2DefectProd : PolyTwo :=
  mulTwo cert2Poly (boundaryDefectPolyTwo 60 cert2Poly)

private lemma cert2_swap : swapXYTwo cert2Poly = cert2Poly := rfl
private lemma cert2_div : dividesIndices 60 0 cert2Poly.length = true := rfl
private lemma cert2Sq_valid : validScalePlaneTwo cert2Scale 0 cert2SqPoly = true := rfl
private lemma cert2Prod_valid : validScalePlaneTwo cert2Scale 0 cert2DefectProd = true := rfl
private lemma cert2Sq_int_eq : intPlaneTwo cert2Scale 0 cert2SqPoly = 7020667582368 := rfl
private lemma cert2Prod_int_eq : intPlaneTwo cert2Scale 0 cert2DefectProd = 46322918543040 := rfl
private lemma cert2Scale_pos : 0 < cert2Scale := by decide

/-- **Active-Tube Affine Lower Bound on `M_{3, ε}` Across `[1 / 3, 1)`**:
For every `ε ∈ [1 / 3, 1)`,
`M_{3, ε} ≥ 2 - (48253040149 / 438791723898) (1 - ε) ≥ 2 - (10997 / 100000) (1 - ε)`. -/
theorem enlargedMaynardConstant_two_ge_activeTube {eps : ℝ}
    (heps_lo : (1 : ℝ) / 3 ≤ eps) (heps_hi : eps < 1) :
    2 - ((10997 : ℝ) / 100000) * (1 - eps) ≤ enlargedMaynardConstant 2 eps ∧
      2 - ((48253040149 : ℝ) / 438791723898) * (1 - eps) ≤
        enlargedMaynardConstant 2 eps := by
  have hM_pos : (0 : ℝ) < (cert2Scale : ℝ) := Nat.cast_pos.mpr cert2Scale_pos
  have hden_eq := intPlaneTwo_eq_setIntegral cert2Scale cert2SqPoly cert2Sq_valid
  rw [cert2Sq_int_eq] at hden_eq
  have hI_eq : standardSimplexEnergy 2 cert2Profile = (7020667582368 : ℝ) / (cert2Scale : ℝ) := by
    unfold standardSimplexEnergy simplexEnergy cert2Profile
    have hcongr : (∫ u in dilatedSimplex 2 1, (evalStdTwo (u 0) (u 1) cert2Poly) ^ 2) =
        ∫ u in standardSimplex 2, evalStdTwo (u 0) (u 1) cert2SqPoly := by
      refine setIntegral_congr_fun (measurableSet_standardSimplex 2) (fun u _ => ?_)
      dsimp [cert2SqPoly]
      rw [evalStdTwo_mulTwo, sq]
    rw [hcongr]
    exact eq_div_of_mul_eq hM_pos.ne' (by push_cast at hden_eq; linarith)
  have hI_pos : 0 < standardSimplexEnergy 2 cert2Profile := by
    rw [hI_eq]; positivity
  have hnum_eq := intPlaneTwo_eq_setIntegral cert2Scale cert2DefectProd cert2Prod_valid
  rw [cert2Prod_int_eq] at hnum_eq
  have hQ_eq : (∫ u in standardSimplex 2, cert2Profile u * boundaryDefectOp cert2Profile u) =
      (46322918543040 : ℝ) / ((60 : ℝ) * (cert2Scale : ℝ)) := by
    have h60 : ((60 : ℝ) * (cert2Scale : ℝ)) *
        (∫ u in standardSimplex 2, cert2Profile u * boundaryDefectOp cert2Profile u) =
        (cert2Scale : ℝ) * ∫ u in standardSimplex 2,
          evalStdTwo (u 0) (u 1) cert2DefectProd := by
      rw [mul_comm (60 : ℝ), mul_assoc]
      congr 1
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_standardSimplex 2) (fun u _ => ?_)
      dsimp only [cert2DefectProd]
      rw [evalStdTwo_mulTwo, evalStdTwo_boundaryDefectPolyTwo 60 cert2Poly cert2_swap
        cert2_div u]
      unfold cert2Profile
      ring
    exact eq_div_of_mul_eq (by positivity) (by push_cast at hnum_eq; linarith)
  have hRay : (∫ u in standardSimplex 2, cert2Profile u * boundaryDefectOp cert2Profile u) ≤
      ((48253040149 : ℝ) / 438791723898) * standardSimplexEnergy 2 cert2Profile := by
    rw [hQ_eq, hI_eq]
    have hM_ne : (cert2Scale : ℝ) ≠ 0 := hM_pos.ne'
    have hEq : (46322918543040 : ℝ) / ((60 : ℝ) * (cert2Scale : ℝ)) =
        ((48253040149 : ℝ) / 438791723898) * ((7020667582368 : ℝ) / (cert2Scale : ℝ)) := by
      field_simp [hM_ne]; norm_num
    exact hEq.le
  have hexact := enlargedMaynardConstant_ge_of_activeTubeRayleigh (m := 1)
    (mu_bar := (48253040149 : ℝ) / 438791723898) heps_lo heps_hi
    (continuous_evalStdTwo cert2Poly) (isCoordSymmetric_of_swapXYTwo cert2_swap)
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

/-! ## Certificate 3: `k = 3 → 4` parity-threshold sign flip & `M_{4, 1/3} ≥ 2.0722 > 2.05411` -/

/-- Exact sign-changing symmetric sextic active-tube profile on `R_3` witnessing `μ_4^* < 0`. -/
def cert3Poly : PolyThree :=
  [[[2500, -12263, 48330, -118440, 165525, -120404, 35232], [-12263, 41092, -117048, 204263, -184706, 65969], [48330, -117048, 217539, -227039, 94538], [-118440, 204263, -227039, 107199], [165525, -184706, 94538], [-120404, 65969], [35232]], [[-12263, 41092, -117048, 204263, -184706, 65969], [41092, -81206, 154398, -173878, 78057], [-117048, 154398, -167720, 84729], [204263, -173878, 84729], [-184706, 78057], [65969]], [[48330, -117048, 217539, -227039, 94538], [-117048, 154398, -167720, 84729], [217539, -167720, 77687], [-227039, 84729], [94538]], [[-118440, 204263, -227039, 107199], [204263, -173878, 84729], [-227039, 84729], [107199]], [[165525, -184706, 94538], [-184706, 78057], [94538]], [[-120404, 65969], [65969]], [[35232]]]

noncomputable def cert3Profile (u : Fin 3 → ℝ) : ℝ :=
  evalStdThree (u 0) (u 1) (u 2) cert3Poly

private def cert3Scale : Nat := factNat 16
private def cert3SqPoly : PolyThree := mulThree cert3Poly cert3Poly
private def cert3DefectVal : PolyThree :=
  [[[-133530, 1018178, -7896714, 37450350, -99141000, 143733030, -106540378, 31518754], [1018178, -5655678, 31970995, -110014940, 204036735, -187948054, 67293163], [-7896714, 31970995, -114518320, 246499050, -267665755, 112100527], [37450350, -110014940, 246499050, -301748020, 144803925], [-99141000, 204036735, -267665755, 144803925], [143733030, -187948054, 112100527], [-106540378, 67293163], [31518754]], [[1018178, -5655678, 31970995, -110014940, 204036735, -187948054, 67293163], [-5655678, 17669400, -67579680, 163399320, -195397860, 88197900], [31970995, -67579680, 150618300, -203241360, 108076080], [-110014940, 163399320, -203241360, 116195940], [204036735, -195397860, 108076080], [-187948054, 88197900], [67293163]], [[-7896714, 31970995, -114518320, 246499050, -267665755, 112100527], [31970995, -67579680, 150618300, -203241360, 108076080], [-114518320, 150618300, -178698660, 103800900], [246499050, -203241360, 103800900], [-267665755, 108076080], [112100527]], [[37450350, -110014940, 246499050, -301748020, 144803925], [-110014940, 163399320, -203241360, 116195940], [246499050, -203241360, 103800900], [-301748020, 116195940], [144803925]], [[-99141000, 204036735, -267665755, 144803925], [204036735, -195397860, 108076080], [-267665755, 108076080], [144803925]], [[143733030, -187948054, 112100527], [-187948054, 88197900], [112100527]], [[-106540378, 67293163], [67293163]], [[31518754]]]

private lemma cert3DefectVal_eq :
    boundaryDefectPolyThree 420 cert3Poly = cert3DefectVal := rfl

private def cert3DefectProd : PolyThree :=
  mulThree cert3Poly cert3DefectVal

private lemma cert3_swapXY : swapXYThree cert3Poly = cert3Poly := rfl
private lemma cert3_swapYZ : swapYZThree cert3Poly = cert3Poly := rfl
private lemma cert3_div : dividesIndices 420 0 cert3Poly.length = true := rfl
private lemma cert3Sq_valid : validScaleCubeThree cert3Scale 0 cert3SqPoly = true := rfl
private lemma cert3Prod_valid :
    validScaleCubeThree cert3Scale 0 cert3DefectProd = true := rfl
private lemma cert3Sq_int_eq : intCubeThree cert3Scale 0 cert3SqPoly = 346208592944590848 := rfl
private lemma cert3Prod_int_eq :
    intCubeThree cert3Scale 0 cert3DefectProd = (-15752164609169372160 : Int) := rfl
private lemma cert3Scale_pos : 0 < cert3Scale := by decide

/-- **Active-Tube Affine Lower Bound and Negative Ground-State Sign Flip on `M_{4, ε}`**:
For every `ε ∈ [1 / 3, 1)`,
`M_{4, ε} ≥ 2 + (16278278572637 / 150264146243312) (1 - ε) ≥ 2 + (1083 / 10000) (1 - ε)`. -/
theorem enlargedMaynardConstant_three_ge_activeTube {eps : ℝ}
    (heps_lo : (1 : ℝ) / 3 ≤ eps) (heps_hi : eps < 1) :
    2 + ((1083 : ℝ) / 10000) * (1 - eps) ≤ enlargedMaynardConstant 3 eps ∧
      2 + ((16278278572637 : ℝ) / 150264146243312) * (1 - eps) ≤
        enlargedMaynardConstant 3 eps := by
  have hM_pos : (0 : ℝ) < (cert3Scale : ℝ) := Nat.cast_pos.mpr cert3Scale_pos
  have hden_eq := intCubeThree_eq_setIntegral cert3Scale cert3SqPoly cert3Sq_valid
  rw [cert3Sq_int_eq] at hden_eq
  have hI_eq : standardSimplexEnergy 3 cert3Profile =
      (346208592944590848 : ℝ) / (cert3Scale : ℝ) := by
    unfold standardSimplexEnergy simplexEnergy cert3Profile
    have hcongr : (∫ u in dilatedSimplex 3 1, (evalStdThree (u 0) (u 1) (u 2) cert3Poly) ^ 2) =
        ∫ u in standardSimplex 3, evalStdThree (u 0) (u 1) (u 2) cert3SqPoly := by
      refine setIntegral_congr_fun (measurableSet_standardSimplex 3) (fun u _ => ?_)
      dsimp [cert3SqPoly]
      rw [evalStdThree_mulThree, sq]
    rw [hcongr]
    exact eq_div_of_mul_eq hM_pos.ne' (by push_cast at hden_eq; linarith)
  have hI_pos : 0 < standardSimplexEnergy 3 cert3Profile := by
    rw [hI_eq]; positivity
  have hnum_eq := intCubeThree_eq_setIntegral cert3Scale cert3DefectProd cert3Prod_valid
  rw [cert3Prod_int_eq] at hnum_eq
  have hQ_eq : (∫ u in standardSimplex 3,
      cert3Profile u * boundaryDefectOp cert3Profile u) =
      (-15752164609169372160 : ℝ) / ((420 : ℝ) * (cert3Scale : ℝ)) := by
    have h420 : ((420 : ℝ) * (cert3Scale : ℝ)) *
        (∫ u in standardSimplex 3, cert3Profile u * boundaryDefectOp cert3Profile u) =
        (cert3Scale : ℝ) * ∫ u in standardSimplex 3,
          evalStdThree (u 0) (u 1) (u 2) cert3DefectProd := by
      rw [mul_comm (420 : ℝ), mul_assoc]
      congr 1
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_standardSimplex 3) (fun u _ => ?_)
      dsimp only [cert3DefectProd]
      rw [evalStdThree_mulThree, ← cert3DefectVal_eq,
        evalStdThree_boundaryDefectPolyThree 420 cert3Poly
          cert3_swapXY cert3_swapYZ cert3_div u]
      unfold cert3Profile
      ring
    exact eq_div_of_mul_eq (by positivity) (by push_cast at hnum_eq; linarith)
  have hRay : (∫ u in standardSimplex 3,
      cert3Profile u * boundaryDefectOp cert3Profile u) ≤
      (-(16278278572637 : ℝ) / 150264146243312) * standardSimplexEnergy 3 cert3Profile := by
    rw [hQ_eq, hI_eq]
    have hM_ne : (cert3Scale : ℝ) ≠ 0 := hM_pos.ne'
    have hEq : (-15752164609169372160 : ℝ) / ((420 : ℝ) * (cert3Scale : ℝ)) =
        (-(16278278572637 : ℝ) / 150264146243312) * ((346208592944590848 : ℝ) / (cert3Scale : ℝ)) := by
      field_simp [hM_ne]; norm_num
    exact hEq.le
  have hexact := enlargedMaynardConstant_ge_of_activeTubeRayleigh (m := 2)
    (mu_bar := -(16278278572637 : ℝ) / 150264146243312) heps_lo heps_hi
    (continuous_evalStdThree cert3Poly)
    (isCoordSymmetric_of_swapsThree cert3_swapXY cert3_swapYZ)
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

end TruthMines.Results.TwinPrimeActiveTubeBounds
