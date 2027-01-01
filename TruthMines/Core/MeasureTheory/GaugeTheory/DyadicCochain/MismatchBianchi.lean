/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.Mismatch0Data
public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.Mismatch1Data
public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.Mismatch2Data
public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.Mismatch3Data
public import Mathlib.Tactic.Linarith

/-! # Compact homotopies for the literal blocking--interpolation mismatch
The source peeling gives four integer-numerator compact rational
face cochains. Kernel checks prove the exact boundary identity on the
entire infinite lattice. The two small norm bounds concern the actual
cochain coefficients, not a matrix sampled at selected momenta. -/

@[expose] public section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain

def mismatchHi : SiteZ4 := fun _ => 2

def MData (i : Fin 4) : FaceData := ![mismatch0Data,mismatch1Data,mismatch2Data,mismatch3Data] i

def MTerms (i : Fin 4) : Terms FaceZ4 := faceTerms (MData i)

def MCochain (i : Fin 4) : FaceZ4 → ℚ := cochain (MTerms i) 98304

set_option maxRecDepth 4000 in
private theorem M_order0 : (mismatch0Data.map Prod.fst).IsChain (·<·) := by decide +kernel

set_option maxRecDepth 4000 in
private theorem M_box0 :
    mismatch0Data.all (fun p => decide (inBox mismatchHi (decodeFace p.1))) = true := by decide +kernel

set_option maxRecDepth 4000 in
private theorem M_abs0 : sumAbsNumerator (faceTerms mismatch0Data) = 89088 := by decide +kernel

set_option maxRecDepth 4000 in
private theorem M_sq0 : sumSqNumerator (faceTerms mismatch0Data) = 468605376 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem M_residual0 :
    normalizeLinkTerms (boundary (faceTerms mismatch0Data) ++ scaleTerms (-1) (mismatchTerms 0)) = [] := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem M_order1 : (mismatch1Data.map Prod.fst).IsChain (·<·) := by decide +kernel

set_option maxRecDepth 4000 in
private theorem M_box1 :
    mismatch1Data.all (fun p => decide (inBox mismatchHi (decodeFace p.1))) = true := by decide +kernel

set_option maxRecDepth 4000 in
private theorem M_abs1 : sumAbsNumerator (faceTerms mismatch1Data) = 89088 := by decide +kernel

set_option maxRecDepth 4000 in
private theorem M_sq1 : sumSqNumerator (faceTerms mismatch1Data) = 468605376 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem M_residual1 :
    normalizeLinkTerms (boundary (faceTerms mismatch1Data) ++ scaleTerms (-1) (mismatchTerms 1)) = [] := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem M_order2 : (mismatch2Data.map Prod.fst).IsChain (·<·) := by decide +kernel

set_option maxRecDepth 4000 in
private theorem M_box2 :
    mismatch2Data.all (fun p => decide (inBox mismatchHi (decodeFace p.1))) = true := by decide +kernel

set_option maxRecDepth 4000 in
private theorem M_abs2 : sumAbsNumerator (faceTerms mismatch2Data) = 83968 := by decide +kernel

set_option maxRecDepth 4000 in
private theorem M_sq2 : sumSqNumerator (faceTerms mismatch2Data) = 455891392 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem M_residual2 :
    normalizeLinkTerms (boundary (faceTerms mismatch2Data) ++ scaleTerms (-1) (mismatchTerms 2)) = [] := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem M_order3 : (mismatch3Data.map Prod.fst).IsChain (·<·) := by decide +kernel

set_option maxRecDepth 4000 in
private theorem M_box3 :
    mismatch3Data.all (fun p => decide (inBox mismatchHi (decodeFace p.1))) = true := by decide +kernel

set_option maxRecDepth 4000 in
private theorem M_abs3 : sumAbsNumerator (faceTerms mismatch3Data) = 73728 := by decide +kernel

set_option maxRecDepth 4000 in
private theorem M_sq3 : sumSqNumerator (faceTerms mismatch3Data) = 433899072 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem M_residual3 :
    normalizeLinkTerms (boundary (faceTerms mismatch3Data) ++ scaleTerms (-1) (mismatchTerms 3)) = [] := by
  decide +kernel

set_option maxRecDepth 5000 in
private theorem M_order (i : Fin 4) : ((MData i).map Prod.fst).IsChain (·<·) := by
  fin_cases i
  · exact M_order0
  · exact M_order1
  · exact M_order2
  · exact M_order3

set_option maxRecDepth 5000 in
private theorem M_box (i : Fin 4) :
    (MData i).all (fun p => decide (inBox mismatchHi (decodeFace p.1))) = true := by
  fin_cases i
  · exact M_box0
  · exact M_box1
  · exact M_box2
  · exact M_box3

set_option maxRecDepth 5000 in
private theorem M_residual (i : Fin 4) :
    normalizeLinkTerms (boundary (MTerms i) ++ scaleTerms (-1) (mismatchTerms i)) = [] := by
  fin_cases i
  · exact M_residual0
  · exact M_residual1
  · exact M_residual2
  · exact M_residual3

theorem MCochain_support (i : Fin 4) {p : FaceZ4} (hp : MCochain i p ≠ 0) :
    inBox mismatchHi p := inBox_cochain (M_box i) 98304 hp

theorem MCochain_normL1 (i : Fin 4) : cochainL1 (MTerms i) 98304 ≤ 29/32 := by
  unfold MTerms
  rw [cochainL1_eq_of_nodup _ _ (by norm_num) (faceTerms_nodup (M_order i))]
  fin_cases i
  · change (sumAbsNumerator (faceTerms mismatch0Data) : ℚ)/98304 ≤ _; rw [M_abs0]; norm_num
  · change (sumAbsNumerator (faceTerms mismatch1Data) : ℚ)/98304 ≤ _; rw [M_abs1]; norm_num
  · change (sumAbsNumerator (faceTerms mismatch2Data) : ℚ)/98304 ≤ _; rw [M_abs2]; norm_num
  · change (sumAbsNumerator (faceTerms mismatch3Data) : ℚ)/98304 ≤ _; rw [M_abs3]; norm_num

theorem MCochain_normSq (i : Fin 4) : cochainL2Sq (MTerms i) 98304 < 1/20 := by
  unfold MTerms
  rw [cochainL2Sq_eq_of_nodup _ _ (faceTerms_nodup (M_order i))]
  fin_cases i
  · change (sumSqNumerator (faceTerms mismatch0Data) : ℚ)/98304^2 < _; rw [M_sq0]; norm_num
  · change (sumSqNumerator (faceTerms mismatch1Data) : ℚ)/98304^2 < _; rw [M_sq1]; norm_num
  · change (sumSqNumerator (faceTerms mismatch2Data) : ℚ)/98304^2 < _; rw [M_sq2]; norm_num
  · change (sumSqNumerator (faceTerms mismatch3Data) : ℚ)/98304^2 < _; rw [M_sq3]; norm_num

/-- Exact physical curvature rewrite of each origin-link mismatch. -/
theorem MCochain_pair (i : Fin 4) (a : LinkField ℚ) :
    pair (MTerms i) (d₁ a) / 98304 = Qsym (I₁ a) (0,i) - a (0,i) := by
  have h := pair_eq_zero_of_normalizeLink _ (M_residual i) a
  simp only [pair_append,pair_boundary,pair_scaleTerms,pair_mismatchTerms,Int.cast_neg,
    Int.cast_one,neg_one_mul] at h
  apply (div_eq_iff (by norm_num : (98304:ℚ) ≠ 0)).2
  linarith

theorem MCochain_boundary (i : Fin 4) :
    d₁Transpose (MTerms i) 98304 = cochain (mismatchTerms i) 98304 := by
  funext e
  have h := pair_eq_zero_of_normalizeLink _ (M_residual i)
    (fun e' => if e'=e then (1:ℚ) else 0)
  simp only [pair_append,pair_scaleTerms,Int.cast_neg,Int.cast_one,neg_one_mul] at h
  have he := eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h :
      pair (boundary (MTerms i)) (fun e' => if e'=e then (1:ℚ) else 0) -
      pair (mismatchTerms i) (fun e' => if e'=e then (1:ℚ) else 0) = 0)
  exact congrArg (fun x : ℚ => x / 98304) he

end TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain
