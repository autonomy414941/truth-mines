/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.BlackRingRigidity.RingRicciStationary
public import TruthMines.Results.BlackRingRigidity.RingRicciMeridional
public import TruthMines.Results.BlackRingRigidity.RingRicciAzimuthal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact sparsity-aware rational identities of the canonical Ricci tensor. -/

@[expose] public noncomputable section
open Set Matrix TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.BlackRingRigidity.RingModel
open RationalExpr ReducedExpr


private theorem ricci_even_01 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 0 1).even.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_even_02 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 0 2).even.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_even_03 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 0 3).even.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_even_04 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 0 4).even.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_even_10 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 1 0).even.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring



private theorem ricci_even_13 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 1 3).even.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_even_14 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 1 4).even.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_even_20 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 2 0).even.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring



private theorem ricci_even_23 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 2 3).even.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_even_24 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 2 4).even.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_even_30 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 3 0).even.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_even_31 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 3 1).even.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_even_32 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 3 2).even.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring


private theorem ricci_even_34 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 3 4).even.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_even_40 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 4 0).even.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_even_41 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 4 1).even.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_even_42 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 4 2).even.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_even_43 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 4 3).even.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring


private theorem ricci_even_row_0 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : (reducedRicci ν 0 j).even.value x=0 := by
  fin_cases j
  · exact ricci_even_00 hν hν1 hx
  · exact ricci_even_01 hν hν1 hx
  · exact ricci_even_02 hν hν1 hx
  · exact ricci_even_03 hν hν1 hx
  · exact ricci_even_04 hν hν1 hx

private theorem ricci_even_row_1 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : (reducedRicci ν 1 j).even.value x=0 := by
  fin_cases j
  · exact ricci_even_10 hν hν1 hx
  · exact ricci_even_11 hν hν1 hx
  · exact ricci_even_12 hν hν1 hx
  · exact ricci_even_13 hν hν1 hx
  · exact ricci_even_14 hν hν1 hx

private theorem ricci_even_row_2 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : (reducedRicci ν 2 j).even.value x=0 := by
  fin_cases j
  · exact ricci_even_20 hν hν1 hx
  · exact ricci_even_21 hν hν1 hx
  · exact ricci_even_22 hν hν1 hx
  · exact ricci_even_23 hν hν1 hx
  · exact ricci_even_24 hν hν1 hx

private theorem ricci_even_row_3 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : (reducedRicci ν 3 j).even.value x=0 := by
  fin_cases j
  · exact ricci_even_30 hν hν1 hx
  · exact ricci_even_31 hν hν1 hx
  · exact ricci_even_32 hν hν1 hx
  · exact ricci_even_33 hν hν1 hx
  · exact ricci_even_34 hν hν1 hx

private theorem ricci_even_row_4 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : (reducedRicci ν 4 j).even.value x=0 := by
  fin_cases j
  · exact ricci_even_40 hν hν1 hx
  · exact ricci_even_41 hν hν1 hx
  · exact ricci_even_42 hν hν1 hx
  · exact ricci_even_43 hν hν1 hx
  · exact ricci_even_44 hν hν1 hx

theorem reducedRicci_even_zero {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (i j : I) : (reducedRicci ν i j).even.value x=0 := by
  fin_cases i
  · exact ricci_even_row_0 hν hν1 hx j
  · exact ricci_even_row_1 hν hν1 hx j
  · exact ricci_even_row_2 hν hν1 hx j
  · exact ricci_even_row_3 hν hν1 hx j
  · exact ricci_even_row_4 hν hν1 hx j

private theorem ricci_odd_00 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 0 0).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_01 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 0 1).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_02 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 0 2).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_03 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 0 3).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring


private theorem ricci_odd_10 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 1 0).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_11 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 1 1).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_12 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 1 2).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_13 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 1 3).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_14 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 1 4).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_20 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 2 0).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_21 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 2 1).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_22 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 2 2).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_23 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 2 3).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_24 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 2 4).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_30 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 3 0).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_31 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 3 1).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_32 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 3 2).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_33 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 3 3).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_34 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 3 4).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring


private theorem ricci_odd_41 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 4 1).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_42 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 4 2).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_43 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 4 3).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_44 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 4 4).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_row_0 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : (reducedRicci ν 0 j).odd.value x=0 := by
  fin_cases j
  · exact ricci_odd_00 hν hν1 hx
  · exact ricci_odd_01 hν hν1 hx
  · exact ricci_odd_02 hν hν1 hx
  · exact ricci_odd_03 hν hν1 hx
  · exact ricci_odd_04 hν hν1 hx

private theorem ricci_odd_row_1 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : (reducedRicci ν 1 j).odd.value x=0 := by
  fin_cases j
  · exact ricci_odd_10 hν hν1 hx
  · exact ricci_odd_11 hν hν1 hx
  · exact ricci_odd_12 hν hν1 hx
  · exact ricci_odd_13 hν hν1 hx
  · exact ricci_odd_14 hν hν1 hx

private theorem ricci_odd_row_2 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : (reducedRicci ν 2 j).odd.value x=0 := by
  fin_cases j
  · exact ricci_odd_20 hν hν1 hx
  · exact ricci_odd_21 hν hν1 hx
  · exact ricci_odd_22 hν hν1 hx
  · exact ricci_odd_23 hν hν1 hx
  · exact ricci_odd_24 hν hν1 hx

private theorem ricci_odd_row_3 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : (reducedRicci ν 3 j).odd.value x=0 := by
  fin_cases j
  · exact ricci_odd_30 hν hν1 hx
  · exact ricci_odd_31 hν hν1 hx
  · exact ricci_odd_32 hν hν1 hx
  · exact ricci_odd_33 hν hν1 hx
  · exact ricci_odd_34 hν hν1 hx

private theorem ricci_odd_row_4 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : (reducedRicci ν 4 j).odd.value x=0 := by
  fin_cases j
  · exact ricci_odd_40 hν hν1 hx
  · exact ricci_odd_41 hν hν1 hx
  · exact ricci_odd_42 hν hν1 hx
  · exact ricci_odd_43 hν hν1 hx
  · exact ricci_odd_44 hν hν1 hx

theorem reducedRicci_odd_zero {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (i j : I) : (reducedRicci ν i j).odd.value x=0 := by
  fin_cases i
  · exact ricci_odd_row_0 hν hν1 hx j
  · exact ricci_odd_row_1 hν hν1 hx j
  · exact ricci_odd_row_2 hν hν1 hx j
  · exact ricci_odd_row_3 hν hν1 hx j
  · exact ricci_odd_row_4 hν hν1 hx j

/-- All twenty-five actual coordinate Ricci components vanish throughout
the canonical nonsingular chart. -/
theorem canonical_ricci_zero {ν : ℝ} (hν : 0<ν) (hν1 : ν<1)
    {x : E} (hx : x∈belt ν) (i j : I) :
    Coordinate.ricci (Coordinate.riemann D (Coordinate.christoffel D (metric ν))) x i j=0 := by
  rw [← reducedRicci_value hν hν1 hx]
  simp [eval,reducedRicci_even_zero hν hν1 hx,reducedRicci_odd_zero hν hν1 hx]

end TruthMines.Results.BlackRingRigidity.RingModel
