import TruthMines.FanSubfieldObstruction.GlynnLift

/-!
# A subfield obstruction already on the affine nine points

After quotienting by the five coordinate functions, the affine heights of
an arc cannot be proportional to a vector over the order-nine subfield.
Each of the 29 witnesses
is a dependence of six projected points; the same dependence survives the lift
whenever its scalar product with the heights vanishes.
-/

namespace TruthMines.FanSubfieldObstruction

open Finset Matrix TruthMines.ArcMatrixKernelRigidity

private def witness : Fin 29 → (Fin 6 → Fin 9) × (Fin 6 → Fin 9)
  | ⟨0, _⟩ => (![0, 1, 2, 3, 4, 6], ![1, 3, 4, 7, 1, 8])
  | ⟨1, _⟩ => (![0, 1, 2, 3, 5, 6], ![1, 8, 7, 3, 1, 4])
  | ⟨2, _⟩ => (![0, 1, 2, 4, 5, 6], ![1, 7, 5, 4, 6, 1])
  | ⟨3, _⟩ => (![0, 1, 3, 4, 5, 6], ![1, 6, 6, 8, 5, 7])
  | ⟨4, _⟩ => (![0, 2, 3, 4, 5, 6], ![1, 8, 8, 3, 7, 6])
  | ⟨5, _⟩ => (![1, 2, 3, 4, 5, 6], ![1, 5, 3, 8, 4, 3])
  | ⟨6, _⟩ => (![0, 1, 2, 3, 4, 7], ![1, 8, 6, 8, 7, 3])
  | ⟨7, _⟩ => (![0, 1, 2, 3, 5, 7], ![1, 4, 2, 7, 6, 4])
  | ⟨8, _⟩ => (![0, 1, 2, 3, 6, 7], ![1, 7, 8, 4, 3, 1])
  | ⟨9, _⟩ => (![0, 1, 2, 4, 5, 7], ![1, 5, 8, 6, 5, 2])
  | ⟨10, _⟩ => (![0, 1, 3, 4, 5, 7], ![1, 7, 3, 1, 4, 8])
  | ⟨11, _⟩ => (![0, 1, 3, 4, 6, 7], ![1, 2, 1, 2, 1, 2])
  | ⟨12, _⟩ => (![0, 1, 2, 4, 6, 7], ![1, 6, 7, 5, 6, 8])
  | ⟨13, _⟩ => (![1, 2, 3, 4, 5, 7], ![1, 6, 5, 6, 8, 7])
  | ⟨14, _⟩ => (![1, 2, 3, 4, 6, 7], ![1, 1, 4, 7, 6, 5])
  | ⟨15, _⟩ => (![0, 2, 3, 4, 6, 7], ![1, 1, 5, 6, 7, 4])
  | ⟨16, _⟩ => (![0, 1, 2, 3, 4, 8], ![1, 2, 8, 3, 5, 8])
  | ⟨17, _⟩ => (![0, 1, 2, 3, 5, 8], ![1, 7, 6, 6, 8, 5])
  | ⟨18, _⟩ => (![0, 1, 2, 3, 6, 8], ![1, 4, 3, 8, 7, 1])
  | ⟨19, _⟩ => (![0, 1, 2, 3, 7, 8], ![1, 5, 7, 1, 6, 4])
  | ⟨20, _⟩ => (![0, 1, 2, 4, 6, 8], ![1, 8, 2, 8, 3, 5])
  | ⟨21, _⟩ => (![0, 1, 3, 4, 6, 8], ![1, 7, 2, 6, 4, 4])
  | ⟨22, _⟩ => (![0, 1, 2, 4, 5, 8], ![1, 3, 7, 7, 4, 2])
  | ⟨23, _⟩ => (![0, 1, 2, 4, 7, 8], ![1, 7, 3, 2, 4, 7])
  | ⟨24, _⟩ => (![0, 1, 3, 4, 5, 8], ![1, 5, 8, 4, 3, 3])
  | ⟨25, _⟩ => (![0, 1, 3, 4, 7, 8], ![1, 6, 4, 3, 5, 5])
  | ⟨26, _⟩ => (![0, 2, 3, 4, 5, 8], ![1, 3, 7, 8, 1, 4])
  | ⟨27, _⟩ => (![0, 2, 3, 4, 6, 8], ![1, 7, 4, 4, 2, 6])
  | _ => (![0, 1, 2, 3, 4, 5], ![1, 1, 1, 2, 2, 2])

private def wt (s : Fin 29) (i : Fin 6) : F9 := fin9ToF9 ((witness s).2 i)
private def pt (s : Fin 29) (i : Fin 6) : Fin 9 := (witness s).1 i

private theorem labels_inj : ∀ s : Fin 29, Function.Injective (pt s) := by decide
private theorem wt_first : ∀ s : Fin 29, wt s 0 = 1 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem base_relation : ∀ (s : Fin 29) (j : Fin 5),
    ∑ i : Fin 6, wt s i * glynnTen (pt s i).castSucc j = 0 := by decide

private def chartCoeff (s : Fin 29) (j : Fin 4) : F9 :=
  ∑ i : Fin 6, if (pt s i).val = 5+j.val then wt s i else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chart_cover : ∀ a b c : Fin 9, ∃ s : Fin 29,
    chartCoeff s 0 + chartCoeff s 1 * fin9ToF9 a +
      chartCoeff s 2 * fin9ToF9 b + chartCoeff s 3 * fin9ToF9 c = 0 := by decide

private theorem enum_surjective : Function.Surjective fin9ToF9 := by
  intro ⟨a,b⟩
  revert a b
  decide

private def residual (j : Fin 4) (k : Fin 9) : F9 :=
  fin9ToF9 (![![2,2,2,1,1,1,0,0,0], ![7,4,2,3,7,0,1,0,0],
    ![6,5,2,5,8,0,0,1,0], ![7,5,1,4,6,0,0,0,1]] j k)

private def coefficient (s : Fin 29) (k : Fin 9) : F9 :=
  ∑ i : Fin 6, if pt s i = k then wt s i else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factor : ∀ (s : Fin 29) (k : Fin 9),
    coefficient s k = ∑ j, chartCoeff s j * residual j k := by decide

private theorem residual_cover (v : Fin 4 → F9) :
    ∃ s, (∑ j, chartCoeff s j * v j) = 0 := by
  by_cases hz : v 0 = 0
  · refine ⟨28, ?_⟩
    have h : chartCoeff 28 1 = 0 ∧ chartCoeff 28 2 = 0 ∧ chartCoeff 28 3 = 0 := by decide
    simp [Fin.sum_univ_succ, hz, h.1, h.2.1, h.2.2]
  · obtain ⟨a,ha⟩ := enum_surjective (v 1 / v 0)
    obtain ⟨b,hb⟩ := enum_surjective (v 2 / v 0)
    obtain ⟨c,hc⟩ := enum_surjective (v 3 / v 0)
    obtain ⟨s,hs⟩ := chart_cover a b c
    rw [ha,hb,hc] at hs
    field_simp [hz] at hs
    refine ⟨s, ?_⟩
    simp only [Fin.sum_univ_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Fin.sum_univ_zero, add_zero]
    change chartCoeff s 0 * v 0 + (chartCoeff s 1 * v 1 + (chartCoeff s 2 * v 2 + chartCoeff s 3 * v 3)) = 0
    linear_combination hs

/-- In every extension, a lift fails a six-point minor if the first nine
heights are defined over the base field up to scale and addition of any
coordinate function. The tenth height is arbitrary. -/
theorem glynn_affine_nine_forbid_rational_ratios {K : Type*} [Field K]
    (φ : F9 →+* K) (h : Fin 10 → K) (l : Fin 5 → K) (scale : K) (g : Fin 9 → F9)
    (hh : ∀ i : Fin 9, h i.castSucc =
      (∑ j : Fin 5, l j * φ (glynnTen i.castSucc j)) + scale * φ (g i)) :
    ¬ IsArc (glynnLift φ h) := by
  obtain ⟨s,hs⟩ := residual_cover (fun j => ∑ k, residual j k * g k)
  have hchart : (∑ i, wt s i * g (pt s i)) = 0 := by
    calc
      _ = ∑ k, coefficient s k * g k := by
        simp only [coefficient, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        simp [ite_mul]
      _ = _ := by
        simp only [factor, sum_mul]
        rw [sum_comm]
        simpa only [mul_sum, mul_assoc] using hs
  let lab : Fin 6 → Fin 11 := fun i => (pt s i).castSucc.succ
  have hinj : Function.Injective lab := by
    intro i j hij
    exact labels_inj s (Fin.castSucc_inj.mp (Fin.succ_inj.mp hij))
  let M : Matrix (Fin 6) (Fin 6) K := Matrix.of (fun i => glynnLift φ h (lab i))
  let w : Fin 6 → K := fun i => φ (wt s i)
  have hbase (j : Fin 5) : (∑ i : Fin 6, w i * φ (glynnTen (pt s i).castSucc j)) = 0 := by
    simpa [w] using congrArg φ (base_relation s j)
  have hz : Matrix.vecMul w M = 0 := by
    funext j
    cases j using Fin.cases with
    | zero =>
      change (∑ i, w i * h (pt s i).castSucc) = 0
      simp only [hh, mul_add, mul_sum]
      rw [sum_add_distrib, sum_comm]
      have ht (j : Fin 5) : (∑ i : Fin 6, w i * (l j * φ (glynnTen (pt s i).castSucc j))) = 0 := by
        simp_rw [mul_left_comm (w _) (l j), ← mul_sum, hbase, mul_zero]
      simp_rw [ht]
      simp only [sum_const_zero, zero_add]
      simp_rw [mul_left_comm (w _) scale, ← mul_sum]
      simp [w, ← map_mul, ← map_sum, hchart]
    | succ j => exact hbase j
  intro ha
  have hm : M.det ≠ 0 := ha lab hinj
  have he := congrArg (fun z => Matrix.vecMul z M⁻¹) hz
  have hw : w = 0 := by
    simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm)] using he
  have hfirst := congrFun hw 0
  simp [w, wt_first] at hfirst

end TruthMines.FanSubfieldObstruction
