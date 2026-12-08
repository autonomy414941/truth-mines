module

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
public import TruthMines.HeilbronnTriangle.Geometry
public import TruthMines.HeilbronnTriangle.Certificate

/-! # The exact fourteen-point Heilbronn lower bound of Beyleveld and Chappell -/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.HeilbronnTriangle

def areaPolynomial (t : ℝ) : ℝ := 320*t^3 + 768*t^2 - 60*t + 1

/-- The smallest positive root of the cubic for the minimum triangle area. -/
noncomputable def recordArea : ℝ := sInf {t | 0 < t ∧ areaPolynomial t = 0}

/-- The isolating interval specified in the exact coordinate certificate contains a real root. -/
theorem exists_parameter :
    ∃ a : ℝ, (7/100 ≤ a ∧ a ≤ 8/100) ∧ 8*a^3 - 12*a^2 - 12*a + 1 = 0 := by
  let f (a : ℝ) := 8*a^3 - 12*a^2 - 12*a + 1
  have h := intermediate_value_Icc' (show (7/100 : ℝ) ≤ 8/100 by norm_num)
    (show ContinuousOn f _ by fun_prop)
  exact h (show 0 ∈ Set.Icc (f (8/100)) (f (7/100)) by norm_num [f, Set.mem_Icc])

private theorem decreasing : StrictAntiOn areaPolynomial (Set.Icc 0 (3/100)) := by
  intro x hx y hy hxy
  have hxx := mul_le_mul hx.2 hx.2 hx.1 (by norm_num : (0:ℝ) ≤ 3/100)
  have hyy := mul_le_mul hy.2 hy.2 hy.1 (by norm_num : (0:ℝ) ≤ 3/100)
  have hprod := mul_le_mul hx.2 hy.2 hy.1 (by norm_num : (0:ℝ) ≤ 3/100)
  have h : 0 < 60 - 768*(x+y) - 320*(x^2 + x*y + y^2) := by
    nlinarith only [hx.2, hy.2, hxx, hyy, hprod]
  unfold areaPolynomial
  linarith only [mul_pos (sub_pos.mpr hxy) h]

private theorem target_isLeast (a : ℝ) (ha : 7/100 ≤ a ∧ a ≤ 8/100)
    (hp : 8*a^3 - 12*a^2 - 12*a + 1 = 0) :
    IsLeast {t | 0 < t ∧ areaPolynomial t = 0} (target a) ∧ target a ≤ 3/100 := by
  have hasq := mul_le_mul ha.2 ha.2 (by linarith [ha.1] : 0 ≤ a) (by norm_num : (0:ℝ) ≤ 8/100)
  have hpos : 0 < target a := by unfold target; nlinarith only [ha.2, hasq]
  have hhi : target a ≤ 3/100 := by unfold target; nlinarith [ha.1, sq_nonneg a]
  have hz : areaPolynomial (target a) = 0 := by
    unfold target areaPolynomial
    linear_combination -((1 + 156*a + 240*a^2 + 64*a^3)/25) * hp
  refine ⟨⟨⟨hpos, hz⟩, ?_⟩, hhi⟩
  rintro t ⟨ht, hzero⟩
  by_contra! hlt
  have h := decreasing ⟨ht.le, hlt.le.trans hhi⟩ ⟨hpos.le, hhi⟩ hlt
  linarith

theorem recordArea_isLeast : IsLeast {t | 0 < t ∧ areaPolynomial t = 0} recordArea := by
  obtain ⟨a, ha, hp⟩ := exists_parameter
  have h := (target_isLeast a ha hp).1
  rwa [recordArea, h.csInf_eq]

theorem recordArea_bounds :
    24303979620992486 / 10^18 < recordArea ∧ recordArea < 24303979620992487 / 10^18 := by
  obtain ⟨a, ha, hp⟩ := exists_parameter
  obtain ⟨ht, hhi⟩ := target_isLeast a ha hp
  rw [recordArea, ht.csInf_eq]
  have hroot : areaPolynomial (target a) = 0 := ht.1.2
  have hm : target a ∈ Set.Icc 0 (3/100) := ⟨ht.1.1.le, hhi⟩
  constructor
  · have h := decreasing.lt_iff_gt hm (by norm_num [Set.mem_Icc] :
        (24303979620992486 / 10^18 : ℝ) ∈ Set.Icc 0 (3/100))
    apply h.mp
    rw [hroot]
    norm_num [areaPolynomial]
  · have h := decreasing.lt_iff_gt (by norm_num [Set.mem_Icc] :
        (24303979620992487 / 10^18 : ℝ) ∈ Set.Icc 0 (3/100)) hm
    apply h.mp
    rw [hroot]
    norm_num [areaPolynomial]

theorem exists_configuration_minimum :
    ∃ S : Finset Plane, S.card = 14 ∧ ↑S ⊆ unitSquare ∧ IsLeast (triangleAreas S) recordArea := by
  obtain ⟨a, ha, hp⟩ := exists_parameter
  have ht := (target_isLeast a ha hp).1
  let f (i : Fin 14) : Plane := WithLp.toLp 2 ![(point a i).1, (point a i).2]
  have harea (i j k : Fin 14) :
      triangleArea (f i) (f j) (f k) = |det (point a i) (point a j) (point a k)| / 2 := by
    rw [triangleArea_eq_det]
    rfl
  rw [recordArea, ht.csInf_eq]
  apply realizes_minimum_of_ordered_triples (by decide) f _ ht.1.1
  · intro i j k hij hjk
    rw [harea]
    exact area_lower a ha hp i j k hij hjk
  · obtain ⟨i, j, k, hij, hjk, he⟩ := area_attained a ha hp
    exact ⟨i, j, k, hij, hjk, (harea i j k).trans he⟩
  · intro i d
    have h := point_mem_square a ha hp i
    fin_cases d
    · exact h.1
    · exact h.2

/-- Exact algebraic lower bound for the unit-square Heilbronn number at fourteen points. -/
theorem recordArea_le_heilbronnNumber : recordArea ≤ heilbronnNumber 14 := by
  obtain ⟨S, hcard, hs, hv⟩ := exists_configuration_minimum
  simpa only [hcard] using minimum_le_heilbronnNumber hs hv

end TruthMines.HeilbronnTriangle
