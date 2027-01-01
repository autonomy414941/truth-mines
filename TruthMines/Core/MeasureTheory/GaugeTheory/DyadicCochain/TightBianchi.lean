/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.TightData
public import Mathlib.Tactic.Linarith

/-!
# Exact tight-box Bianchi lift of the symmetric blocked plaquette

The denominator of the compact face witness is 98304; the denominator
of the genuine blocked-link row is 6144. The zero residual is checked
using the signed integer boundary and proved to hold on the entire
infinite lattice, not merely at a sample of sites.
-/

@[expose] public section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain

def tightHi : SiteZ4 := fun i => if i=0 ∨ i=1 then 3 else 1

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1000000 in
private theorem tight_order :
    (tightData.map Prod.fst).IsChain (· < ·) := by decide

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1000000 in
private theorem tight_box :
    tightData.all (fun p => decide (inBox tightHi (decodeFace p.1))) = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem tight_sq_num :
    sumSqNumerator (faceTerms tightData) = 1779378704 := by decide +kernel

def tightCochain : FaceZ4 → ℚ := cochain (faceTerms tightData) 98304

/-- Actual oriented faces and their entire boundary stay in the tight
5×5×3×3 box. -/
theorem tightCochain_support {p : FaceZ4} (hp : tightCochain p ≠ 0) :
    inBox tightHi p :=
  inBox_cochain tight_box 98304 hp

/-- The true squared norm of the compact rational cochain. -/
theorem tightCochain_normSq :
    cochainL2Sq (faceTerms tightData) 98304 < 37/200 := by
  rw [cochainL2Sq_eq_of_nodup _ _ (faceTerms_nodup tight_order),tight_sq_num]
  norm_num

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem tight_residual :
    normalizeLinkTerms
      (boundary (faceTerms tightData) ++ scaleTerms (-16) blockedBoundaryTerms) = [] := by
  decide +kernel

/-- Exact evaluation on every link field of the blocked plaquette
by the compact rational curvature cochain. -/
theorem tightCochain_pair (a : LinkField ℚ) :
    pair (faceTerms tightData) (d₁ a) / 98304 = d₁ (Qsym a) basePlaquette := by
  have h := pair_eq_zero_of_normalizeLink _ tight_residual a
  simp only [pair_append,pair_boundary,pair_scaleTerms,pair_blockedBoundaryTerms,
    Int.cast_neg,Int.cast_ofNat] at h
  apply (div_eq_iff (by norm_num : (98304:ℚ) ≠ 0)).2
  linarith

/-- The entire-lattice equation (d_1^T x_{mathbb Q}=w_{P_0}). -/
theorem tightCochain_boundary :
    d₁Transpose (faceTerms tightData) 98304 = cochain blockedBoundaryTerms 6144 := by
  funext e
  have h := pair_eq_zero_of_normalizeLink _ tight_residual
    (fun e' => if e'=e then (1:ℚ) else 0)
  simp only [pair_append,pair_scaleTerms,Int.cast_neg,Int.cast_ofNat] at h
  change pair (boundary (faceTerms tightData)) (fun e' => if e'=e then (1:ℚ) else 0) / 98304 =
    pair blockedBoundaryTerms (fun e' => if e'=e then (1:ℚ) else 0) / 6144
  linarith

end TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain
