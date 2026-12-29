module

public import TruthMines.Results.FiveBody.History

/-!
# Size of the backward alternatives

Write V = r²⁰. The exterior cutoffs D = r and δ = 1/r are powers
V^(1/20) and V^(-1/20) respectively. The spin limit grows as r¹⁹
and the targeting error as r², uniformly on bounded time horizons.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace System

variable {T Y r R U H d : ℝ} (m : Masses)

lemma outer_scale (hr : 1 ≤ r) : outerAccel m r (1/r) ≤ 5*m.total*r^2 := by
  have ht := m.total_pos
  have hp : 0 < r := by linarith
  have h : 1 ≤ r^2 := one_le_pow₀ hr
  unfold outerAccel
  calc
    _ ≤ m.total*r^2 + 4*m.total*r^2 := by
      rw [div_pow,one_pow,one_div, div_inv_eq_mul]
      apply add_le_add (le_of_eq rfl)
      exact (div_le_self (by positivity) h).trans (le_mul_of_one_le_right (by positivity) h)
    _ = _ := by ring

def errorCoeff (m : Masses) (T Y d : ℝ) :=
  Y + T^2 * (5*m.total + 4*m.total/d^2) + 1

lemma error_scale (hr : 1 ≤ r) (hy : 0 ≤ Y) :
    traceError m T Y d r (1/r) ≤ errorCoeff m T Y d * r^2 := by
  have hm := m.total_pos
  have hr' : 0 < r := by linarith
  have h : 1 ≤ r^2 := one_le_pow₀ hr
  have hu : r ≤ r^2 := by nlinarith
  unfold traceError errorCoeff
  calc
    _ ≤ Y*r^2 + T^2 * (5*m.total*r^2 + 4*m.total/d^2*r^2) + r^2 :=
      add_le_add (add_le_add (le_mul_of_one_le_right hy h)
        (mul_le_mul_of_nonneg_left (add_le_add (outer_scale m hr)
          (le_mul_of_one_le_right (by positivity) h)) (sq_nonneg _))) hu
    _ = _ := by ring

def speedCoeff (m : Masses) (T U : ℝ) := U + T*(10*m.total)

lemma speed_scale (hr : 1 ≤ r) (ht : 0 ≤ T) :
    U*r^20 + T * (outerAccel m r (1/r) + outerAccel m r (1/r)) ≤
      speedCoeff m T U * r^20 := by
  have hm := m.total_pos
  have h := (outer_scale m hr).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hr (by decide : 2 ≤ 20)) (by positivity))
  calc
    _ ≤ U*r^20 + T*(5*m.total*r^20 + 5*m.total*r^20) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add h h) ht)
    _ = _ := by unfold speedCoeff; ring

def spinCoeff (m : Masses) (T R U H : ℝ) :=
  max H (speedCoeff m T U) + T * ((R + T*speedCoeff m T U)*(8*m.total))

lemma spin_scale (hr : 1 ≤ r) (ht : 0 ≤ T) (hh : 0 ≤ H) (hu : 0 ≤ U) (hR : 0 ≤ R) :
    spinLimit m T r (1/r) (R*r^20) (U*r^20) H ≤ spinCoeff m T R U H * r^19 := by
  have hm := m.total_pos
  have hp : 0 < r := by linarith
  have hv : 0 ≤ speedCoeff m T U := by unfold speedCoeff; positivity
  have hs := speed_scale (U := U) m hr ht
  have h₁ : H ≤ max H (speedCoeff m T U) * r^19 :=
    (le_mul_of_one_le_right hh (one_le_pow₀ hr)).trans (by gcongr; exact le_max_left _ _)
  have h₂ : (1/r)*(speedCoeff m T U*r^20) ≤ max H (speedCoeff m T U) * r^19 := by
    rw [show (1/r)*(speedCoeff m T U*r^20) = speedCoeff m T U*r^19 by field_simp]
    gcongr
    exact le_max_right _ _
  unfold spinLimit spinCoeff
  dsimp only
  rw [add_mul (max H _)]
  refine add_le_add (max_le h₁ ((mul_le_mul_of_nonneg_left hs (by positivity)).trans h₂)) ?_
  calc
    _ ≤ T*((R*r^20 + T*(speedCoeff m T U*r^20))*(8*m.total/r^2)) := by gcongr
    _ = T*((R+T*speedCoeff m T U)*(8*m.total))*r^18 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by decide)) (by positivity)

end System
end TruthMines.FiveBody
