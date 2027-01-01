/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.SymmetricData
public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.TightBianchi
public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.AxisPartition

/-! # Exact symmetric-box Bianchi lift
The larger witness has the identical physical boundary as the tight witness.
Four independent axis shards check the whole integer-numerator difference. -/

@[expose] public section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain

def symmetricHi : SiteZ4 := fun _ => 3

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem symmetric_order :
    (symmetricData.map Prod.fst).IsChain (· < ·) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem symmetric_box :
    symmetricData.all (fun p => decide (inBox symmetricHi (decodeFace p.1))) = true := by decide +kernel

private theorem sq_append (a b : FaceData) :
    sumSqNumerator (faceTerms (a++b)) =
      sumSqNumerator (faceTerms a)+sumSqNumerator (faceTerms b) := by
  simp [sumSqNumerator,faceTerms,List.sum_append]

set_option maxRecDepth 4000 in
private theorem sq_chunk0 : sumSqNumerator (faceTerms symmetricChunk0) = 36446671 := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem sq_chunk1 : sumSqNumerator (faceTerms symmetricChunk1) = 47471735 := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem sq_chunk2 : sumSqNumerator (faceTerms symmetricChunk2) = 32755058 := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem sq_chunk3 : sumSqNumerator (faceTerms symmetricChunk3) = 265560081 := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem sq_chunk4 : sumSqNumerator (faceTerms symmetricChunk4) = 277745970 := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem sq_chunk5 : sumSqNumerator (faceTerms symmetricChunk5) = 202881100 := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem sq_chunk6 : sumSqNumerator (faceTerms symmetricChunk6) = 353151324 := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem sq_chunk7 : sumSqNumerator (faceTerms symmetricChunk7) = 27751525 := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem sq_chunk8 : sumSqNumerator (faceTerms symmetricChunk8) = 60571742 := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem sq_chunk9 : sumSqNumerator (faceTerms symmetricChunk9) = 13946235 := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem sq_chunk10 : sumSqNumerator (faceTerms symmetricChunk10) = 32425871 := by
  decide +kernel

private theorem symmetric_sq_num :
    sumSqNumerator (faceTerms symmetricData) = 1350707312 := by
  rw [symmetricData]
  simp only [sq_append,sq_chunk0, sq_chunk1, sq_chunk2, sq_chunk3, sq_chunk4, sq_chunk5, sq_chunk6, sq_chunk7, sq_chunk8, sq_chunk9, sq_chunk10]
  norm_num

def symmetricCochain : FaceZ4 → ℚ := cochain (faceTerms symmetricData) 98304

theorem symmetricCochain_support {p : FaceZ4} (hp : symmetricCochain p ≠ 0) :
    inBox symmetricHi p := inBox_cochain symmetric_box 98304 hp

theorem symmetricCochain_normSq :
    cochainL2Sq (faceTerms symmetricData) 98304 < 7/50 := by
  rw [cochainL2Sq_eq_of_nodup _ _ (faceTerms_nodup symmetric_order),symmetric_sq_num]
  norm_num

def symmetricResidualTerms : Terms LinkZ4 :=
  boundary (faceTerms symmetricData) ++ scaleTerms (-1) (boundary (faceTerms tightData))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem symmetric_axis0 :
    normalizeLinkTerms (axisSlice symmetricResidualTerms 0) = [] := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem symmetric_axis1 :
    normalizeLinkTerms (axisSlice symmetricResidualTerms 1) = [] := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem symmetric_axis2 :
    normalizeLinkTerms (axisSlice symmetricResidualTerms 2) = [] := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem symmetric_axis3 :
    normalizeLinkTerms (axisSlice symmetricResidualTerms 3) = [] := by
  decide +kernel

private theorem symmetric_residual (i : Fin 4) :
    normalizeLinkTerms (axisSlice symmetricResidualTerms i) = [] := by
  fin_cases i
  · exact symmetric_axis0
  · exact symmetric_axis1
  · exact symmetric_axis2
  · exact symmetric_axis3

theorem symmetricCochain_pair_eq_tight (a : LinkField ℚ) :
    pair (faceTerms symmetricData) (d₁ a) = pair (faceTerms tightData) (d₁ a) := by
  have h := pair_eq_zero_of_axis_shards symmetricResidualTerms symmetric_residual a
  simp only [symmetricResidualTerms,pair_append,pair_scaleTerms,pair_boundary,Int.cast_neg,
    Int.cast_one,neg_one_mul] at h
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h)

theorem symmetricCochain_pair (a : LinkField ℚ) :
    pair (faceTerms symmetricData) (d₁ a) / 98304 = d₁ (Qsym a) basePlaquette := by
  rw [symmetricCochain_pair_eq_tight,tightCochain_pair]

theorem symmetricCochain_boundary :
    d₁Transpose (faceTerms symmetricData) 98304 = cochain blockedBoundaryTerms 6144 := by
  rw [← tightCochain_boundary]
  funext e
  have h := pair_eq_zero_of_axis_shards symmetricResidualTerms symmetric_residual
    (fun e' => if e'=e then (1:ℚ) else 0)
  simp only [symmetricResidualTerms,pair_append,pair_scaleTerms,Int.cast_neg,
    Int.cast_one,neg_one_mul] at h
  have he := eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h :
      pair (boundary (faceTerms symmetricData)) (fun e' => if e'=e then (1:ℚ) else 0) -
      pair (boundary (faceTerms tightData)) (fun e' => if e'=e then (1:ℚ) else 0) = 0)
  exact congrArg (fun x : ℚ => x / 98304) he

end TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain
