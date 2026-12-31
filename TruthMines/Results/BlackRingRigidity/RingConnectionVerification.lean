/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingConnectionTable
public import TruthMines.Results.BlackRingRigidity.RingFactoredCoefficients
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Every entry in the reduced connection table is identified with
the exact derivative of the actual metric, in real rational algebra.
No precomputed numerical jet is accepted as an axiom. -/

@[expose] public noncomputable section
open Set Matrix TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.BlackRingRigidity.RingModel
open RationalExpr ReducedExpr

-- Expand only rational expressions and their actual derivative rules.
-- The separate even and odd coefficients contain no radical variables.
macro "ring_conn_simp" : tactic => `(tactic|
  simp [factoredGamma,ReducedExpr.sum,ReducedExpr.scale,
    ReducedExpr.times,ReducedExpr.diff,factoredMetric,factoredInverse,
    ReducedExpr.sparse,fq,gq,dq,bq,aq,cq,yp,
    ReducedExpr.pure,ReducedExpr.spin,ReducedExpr.divEven,
    difference,crossSquare,e,Pi.single_apply])

private theorem gamma_even_00 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 0 0 j).even.value x=(gammaSimple ν 0 0 j).even.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_even_01 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 0 1 j).even.value x=(gammaSimple ν 0 1 j).even.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_even_02 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 0 2 j).even.value x=(gammaSimple ν 0 2 j).even.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_even_03 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 0 3 j).even.value x=(gammaSimple ν 0 3 j).even.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_even_04 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 0 4 j).even.value x=(gammaSimple ν 0 4 j).even.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_even_10 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 1 0 j).even.value x=(gammaSimple ν 1 0 j).even.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_even_11 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 1 1 j).even.value x=(gammaSimple ν 1 1 j).even.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_even_12 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 1 2 j).even.value x=(gammaSimple ν 1 2 j).even.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_even_13 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 1 3 j).even.value x=(gammaSimple ν 1 3 j).even.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_even_14 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 1 4 j).even.value x=(gammaSimple ν 1 4 j).even.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_even_20 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 2 0 j).even.value x=(gammaSimple ν 2 0 j).even.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_even_21 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 2 1 j).even.value x=(gammaSimple ν 2 1 j).even.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_even_22 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 2 2 j).even.value x=(gammaSimple ν 2 2 j).even.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_even_23 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 2 3 j).even.value x=(gammaSimple ν 2 3 j).even.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_even_24 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 2 4 j).even.value x=(gammaSimple ν 2 4 j).even.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_even_30 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 3 0 j).even.value x=(gammaSimple ν 3 0 j).even.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_even_31 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 3 1 j).even.value x=(gammaSimple ν 3 1 j).even.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_even_32 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 3 2 j).even.value x=(gammaSimple ν 3 2 j).even.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_even_33 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 3 3 j).even.value x=(gammaSimple ν 3 3 j).even.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_even_34 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 3 4 j).even.value x=(gammaSimple ν 3 4 j).even.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_even_40 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 4 0 j).even.value x=(gammaSimple ν 4 0 j).even.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_even_41 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 4 1 j).even.value x=(gammaSimple ν 4 1 j).even.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_even_42 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 4 2 j).even.value x=(gammaSimple ν 4 2 j).even.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_even_43 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 4 3 j).even.value x=(gammaSimple ν 4 3 j).even.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_even_44 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 4 4 j).even.value x=(gammaSimple ν 4 4 j).even.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

theorem gammaSimple_even {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (a i j : I) :
    (factoredGamma ν a i j).even.value x=(gammaSimple ν a i j).even.value x := by
  fin_cases a <;> fin_cases i
  · exact gamma_even_00 hν hν1 hx j
  · exact gamma_even_01 hν hν1 hx j
  · exact gamma_even_02 hν hν1 hx j
  · exact gamma_even_03 hν hν1 hx j
  · exact gamma_even_04 hν hν1 hx j
  · exact gamma_even_10 hν hν1 hx j
  · exact gamma_even_11 hν hν1 hx j
  · exact gamma_even_12 hν hν1 hx j
  · exact gamma_even_13 hν hν1 hx j
  · exact gamma_even_14 hν hν1 hx j
  · exact gamma_even_20 hν hν1 hx j
  · exact gamma_even_21 hν hν1 hx j
  · exact gamma_even_22 hν hν1 hx j
  · exact gamma_even_23 hν hν1 hx j
  · exact gamma_even_24 hν hν1 hx j
  · exact gamma_even_30 hν hν1 hx j
  · exact gamma_even_31 hν hν1 hx j
  · exact gamma_even_32 hν hν1 hx j
  · exact gamma_even_33 hν hν1 hx j
  · exact gamma_even_34 hν hν1 hx j
  · exact gamma_even_40 hν hν1 hx j
  · exact gamma_even_41 hν hν1 hx j
  · exact gamma_even_42 hν hν1 hx j
  · exact gamma_even_43 hν hν1 hx j
  · exact gamma_even_44 hν hν1 hx j

private theorem gamma_odd_00 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 0 0 j).odd.value x=(gammaSimple ν 0 0 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_odd_01 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 0 1 j).odd.value x=(gammaSimple ν 0 1 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_odd_02 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 0 2 j).odd.value x=(gammaSimple ν 0 2 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_odd_03 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 0 3 j).odd.value x=(gammaSimple ν 0 3 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_odd_04 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 0 4 j).odd.value x=(gammaSimple ν 0 4 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_odd_10 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 1 0 j).odd.value x=(gammaSimple ν 1 0 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_odd_11 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 1 1 j).odd.value x=(gammaSimple ν 1 1 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_odd_12 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 1 2 j).odd.value x=(gammaSimple ν 1 2 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_odd_13 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 1 3 j).odd.value x=(gammaSimple ν 1 3 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_odd_14 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 1 4 j).odd.value x=(gammaSimple ν 1 4 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_odd_20 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 2 0 j).odd.value x=(gammaSimple ν 2 0 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_odd_21 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 2 1 j).odd.value x=(gammaSimple ν 2 1 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_odd_22 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 2 2 j).odd.value x=(gammaSimple ν 2 2 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_odd_23 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 2 3 j).odd.value x=(gammaSimple ν 2 3 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_odd_24 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 2 4 j).odd.value x=(gammaSimple ν 2 4 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_odd_30 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 3 0 j).odd.value x=(gammaSimple ν 3 0 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_odd_31 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 3 1 j).odd.value x=(gammaSimple ν 3 1 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_odd_32 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 3 2 j).odd.value x=(gammaSimple ν 3 2 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_odd_33 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 3 3 j).odd.value x=(gammaSimple ν 3 3 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_odd_34 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 3 4 j).odd.value x=(gammaSimple ν 3 4 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_odd_40 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 4 0 j).odd.value x=(gammaSimple ν 4 0 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_odd_41 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 4 1 j).odd.value x=(gammaSimple ν 4 1 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_odd_42 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 4 2 j).odd.value x=(gammaSimple ν 4 2 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_odd_43 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 4 3 j).odd.value x=(gammaSimple ν 4 3 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem gamma_odd_44 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (factoredGamma ν 4 4 j).odd.value x=(gammaSimple ν 4 4 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals try simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals try simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22,hx1,hx2,hd',hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r]
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,hvx1r,hvx2r,h.oneMinusV,h.onePlusV,
    h.onePlusV2,h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
  all_goals ring

theorem gammaSimple_odd {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (a i j : I) :
    (factoredGamma ν a i j).odd.value x=(gammaSimple ν a i j).odd.value x := by
  fin_cases a <;> fin_cases i
  · exact gamma_odd_00 hν hν1 hx j
  · exact gamma_odd_01 hν hν1 hx j
  · exact gamma_odd_02 hν hν1 hx j
  · exact gamma_odd_03 hν hν1 hx j
  · exact gamma_odd_04 hν hν1 hx j
  · exact gamma_odd_10 hν hν1 hx j
  · exact gamma_odd_11 hν hν1 hx j
  · exact gamma_odd_12 hν hν1 hx j
  · exact gamma_odd_13 hν hν1 hx j
  · exact gamma_odd_14 hν hν1 hx j
  · exact gamma_odd_20 hν hν1 hx j
  · exact gamma_odd_21 hν hν1 hx j
  · exact gamma_odd_22 hν hν1 hx j
  · exact gamma_odd_23 hν hν1 hx j
  · exact gamma_odd_24 hν hν1 hx j
  · exact gamma_odd_30 hν hν1 hx j
  · exact gamma_odd_31 hν hν1 hx j
  · exact gamma_odd_32 hν hν1 hx j
  · exact gamma_odd_33 hν hν1 hx j
  · exact gamma_odd_34 hν hν1 hx j
  · exact gamma_odd_40 hν hν1 hx j
  · exact gamma_odd_41 hν hν1 hx j
  · exact gamma_odd_42 hν hν1 hx j
  · exact gamma_odd_43 hν hν1 hx j
  · exact gamma_odd_44 hν hν1 hx j

theorem gammaSimple_value {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (a i j : I) :
    eval ν (gammaSimple ν a i j) x=Coordinate.christoffel D (metric ν) x a i j := by
  rw [← factoredGamma_value hν hν1 hx]
  unfold eval
  rw [gammaSimple_even hν hν1 hx,gammaSimple_odd hν hν1 hx]

end TruthMines.Results.BlackRingRigidity.RingModel
