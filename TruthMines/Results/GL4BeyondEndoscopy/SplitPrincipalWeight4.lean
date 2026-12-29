-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.SplitVietaChambers4

/-! # Exact modular half-density on the determinant-one root slice

The Borel half-density is the product of three ordinary powers once the
fourth root is constrained.  Its combination with the actual six-root
change of variables is exactly the fixed-determinant Vieta Jacobian. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped Classical BigOperators Matrix ENNReal Topology

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "V3" => Fin 3 → ℝ
local notation "V4" => Fin 4 → ℝ

def principalWeight4 (u : V3) : ℝ := |u 0|^2*|u 1|

theorem continuous_principalWeight4 : Continuous principalWeight4 := by
  exact ((continuous_apply 0).abs.pow 2).mul (continuous_apply 1).abs

/-- The actual Borel half-density on both determinant components. -/
theorem splitBorelModulusSqrt4_eq (ε : ℝ) (hε : |ε| = 1) (u : V3) (hu : u ∈ splitRootDomain4) :
    borelModulusSqrt4 (u 0) (u 1) (u 2) (splitFourthRoot4 ε u) =
      |u 0|^3*|u 1|^2*|u 2| := by
  let a := |u 0|
  let b := |u 1|
  let c := |u 2|
  let d := |splitFourthRoot4 ε u|
  have ha : 0 < a := abs_pos.mpr hu.1
  have hb : 0 < b := abs_pos.mpr hu.2.1
  have hc : 0 < c := abs_pos.mpr hu.2.2
  have hd : d = (a*b*c)⁻¹ := by
    simp only [d,splitFourthRoot4,abs_mul,abs_inv,hε,one_mul,splitRootProduct4,a,b,c]
  have hdpos : 0 < d := by rw [hd]; positivity
  change a^((3:ℝ)/2)*b^((1:ℝ)/2)*c^(-(1:ℝ)/2)*d^(-(3:ℝ)/2) =
    a^3*b^2*c
  have hdR : d^(-(3:ℝ)/2) = (a*b*c)^((3:ℝ)/2) := by
    rw [show -(3:ℝ)/2 = -(3/2) by ring,Real.rpow_neg hdpos.le,hd,
      Real.inv_rpow (mul_nonneg (mul_nonneg ha.le hb.le) hc.le),inv_inv]
  rw [hdR,Real.mul_rpow (mul_nonneg ha.le hb.le) hc.le,Real.mul_rpow ha.le hb.le]
  calc
    _ = (a^((3:ℝ)/2)*a^((3:ℝ)/2))*(b^((1:ℝ)/2)*b^((3:ℝ)/2))*
        (c^(-(1:ℝ)/2)*c^((3:ℝ)/2)) := by ac_rfl
    _ = _ := by
      rw [← Real.rpow_add ha,← Real.rpow_add hb,← Real.rpow_add hc,
        show (3:ℝ)/2+3/2 = 3 by norm_num,
        show (1:ℝ)/2+3/2 = 2 by norm_num,
        show -(1:ℝ)/2+3/2 = 1 by norm_num,
        Real.rpow_one,Real.rpow_ofNat a 3,Real.rpow_two b]

theorem splitPrincipalWeight4_eq (ε : ℝ) (hε : |ε| = 1) (u : V3) (hu : u ∈ splitRootDomain4) :
    borelModulusSqrt4 (u 0) (u 1) (u 2) (splitFourthRoot4 ε u) / |splitRootProduct4 u| =
      principalWeight4 u := by
  rw [splitBorelModulusSqrt4_eq ε hε u hu,splitRootProduct4,abs_mul,abs_mul,principalWeight4]
  field_simp [abs_ne_zero.mpr hu.1,abs_ne_zero.mpr hu.2.1,abs_ne_zero.mpr hu.2.2]

private theorem abs_rootRatio_sub4 (t : V4) (i j : Fin 4) (hi : t i ≠ 0) :
    |1-rootRatio4 t i j| = |t i-t j| / |t i| := by
  rw [rootRatio4,show 1-t j/t i = (t i-t j)/t i by field_simp,abs_div]

theorem splitRootJacobian4_eq (ε : ℝ) (u : V3) (hu : u ∈ splitRootDomain4) :
    unipotentRootJacobian4 (splitRoots4 ε u) =
      |splitVandermonde4 (splitRoots4 ε u)| / (|u 0|^3*|u 1|^2*|u 2|) := by
  let t := splitRoots4 ε u
  have h0 : t 0 ≠ 0 := hu.1
  have h1 : t 1 ≠ 0 := hu.2.1
  have h2 : t 2 ≠ 0 := hu.2.2
  rw [unipotentRootJacobian4,abs_rootRatio_sub4 _ _ _ h0,abs_rootRatio_sub4 _ _ _ h0,
    abs_rootRatio_sub4 _ _ _ h0,abs_rootRatio_sub4 _ _ _ h1,abs_rootRatio_sub4 _ _ _ h1,
    abs_rootRatio_sub4 _ _ _ h2,splitVandermonde4]
  repeat rw [abs_mul]
  change |t 0-t 1|/|t 0| *(|t 0-t 2|/|t 0|)*(|t 0-t 3|/|t 0|)*
    (|t 1-t 2|/|t 1|)*(|t 1-t 3|/|t 1|)*(|t 2-t 3|/|t 2|) =
    |t 0-t 1| *|t 0-t 2| *|t 0-t 3| *|t 1-t 2| *|t 1-t 3| *|t 2-t 3| /
      (|t 0|^3*|t 1|^2*|t 2|)
  field_simp [abs_ne_zero.mpr h0,abs_ne_zero.mpr h1,abs_ne_zero.mpr h2]

/-- The product of the half-density weight and the unipotent Jacobian
is exactly the absolute determinant of the actual Vieta derivative. -/
theorem splitVieta4_abs_det_eq_weight (ε : ℝ) (u : V3) (hu : u ∈ splitRootDomain4) :
    |(splitVietaDerivative4 ε u).det| =
      principalWeight4 u * unipotentRootJacobian4 (splitRoots4 ε u) := by
  rw [splitVietaDerivative4_det ε u hu,abs_div,splitRootJacobian4_eq ε u hu,
    principalWeight4,splitRootProduct4,abs_mul,abs_mul]
  field_simp [abs_ne_zero.mpr hu.1,abs_ne_zero.mpr hu.2.1,abs_ne_zero.mpr hu.2.2]

end TruthMines.Results.GL4BeyondEndoscopy
