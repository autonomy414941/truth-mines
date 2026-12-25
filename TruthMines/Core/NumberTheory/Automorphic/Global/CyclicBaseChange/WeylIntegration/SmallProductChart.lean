/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.SmallUnitHaar
public import TruthMines.Core.MeasureTheory.WeilIntegration

/-!
# Product coordinates for a closed subgroup quotient

An adapted linear decomposition gives a genuine product chart in a
small group neighborhood. The first factor consists exactly of the
small elements of the closed subgroup. The chart pushes the product
of restricted additive Haar measures to a normalized restriction of
the actual multiplicative Haar measure.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal Classical

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

variable {k A V W : Type*} [NontriviallyNormedField k]
variable [NormedRing A] [NormedAlgebra k A] [CompleteSpace A]
variable [NormedAddCommGroup V] [NormedSpace k V]
variable [NormedAddCommGroup W] [NormedSpace k W]
variable [IsUltrametricDist (V × W)] [CompleteSpace V] [CompleteSpace W]
variable [ProperSpace V] [ProperSpace W]
variable (e : (V × W) ≃L[k] A)

omit [CompleteSpace A] [IsUltrametricDist (V × W)] [CompleteSpace V] [CompleteSpace W] [ProperSpace V] [ProperSpace W] in
theorem smallUnitBallData_exists (ε : ℝ) (hε : 0 < ε) :
    ∃ r>0, r≤ε ∧ SmallUnitBallData e r := by
  let M := 1+‖e.toContinuousLinearMap‖+coordMulBound e
  have hC : 0≤coordMulBound e := by unfold coordMulBound; positivity
  have hM : 0<M := by dsimp [M]; positivity
  let r := min ε (1/(2*M))
  have hr : 0<r := lt_min hε (by positivity)
  have hr' : r≤1/(2*M) := min_le_right _ _
  have hbound : M*r≤1/2 := by
    have hh := mul_le_mul_of_nonneg_left hr' hM.le
    calc
      M*r ≤ M*(1/(2*M)) := hh
      _ = 1/2 := by field_simp
  refine ⟨r,hr,min_le_left _ _,⟨hr,?_,?_⟩⟩
  · have hle : ‖e.toContinuousLinearMap‖≤M := by dsimp [M]; linarith [norm_nonneg e.toContinuousLinearMap]
    exact ((mul_le_mul_of_nonneg_right hle hr.le).trans hbound).trans_lt (by norm_num)
  · have hle : coordMulBound e≤M := by dsimp [M]; linarith [norm_nonneg e.toContinuousLinearMap]
    exact (mul_le_mul_of_nonneg_right hle hr.le).trans hbound

/-- Multiplication of the two actual unit factors in adapted coordinates. -/
def coordinateProduct (p : V × W) : V × W :=
  p + coordMul e (p.1,0) (0,p.2)

omit [CompleteSpace A] [IsUltrametricDist (V × W)] [CompleteSpace V] [CompleteSpace W] [ProperSpace V] [ProperSpace W] in
theorem coordinateProduct_zero : coordinateProduct e 0 = 0 := by
  change (0:V×W)+coordMul e 0 0=0
  simp [coordMul]

omit [CompleteSpace A] [CompleteSpace V] [CompleteSpace W] [ProperSpace V] [ProperSpace W] in
theorem coordinateProduct_approximates {r : ℝ} (h : SmallUnitBallData e r) :
    ApproximatesLinearOn (coordinateProduct e) (ContinuousLinearMap.id k (V × W))
      (closedBall 0 r) (1/2) := by
  intro p hp q hq
  change ‖coordinateProduct e p-coordinateProduct e q-(p-q)‖ ≤ (↑(1/2 : ℝ≥0):ℝ)*‖p-q‖
  have he : coordinateProduct e p-coordinateProduct e q-(p-q) =
      coordMul e (p.1-q.1,0) (0,p.2) + coordMul e (q.1,0) (0,p.2-q.2) := by
    unfold coordinateProduct coordMul
    have h₁ : (p.1-q.1,(0:W)) = (p.1,0)-(q.1,0) := by simp
    have h₂ : ((0:V),p.2-q.2) = (0,p.2)-(0,q.2) := by simp
    rw [h₁,h₂]
    simp only [map_sub,sub_mul,mul_sub]
    abel
  rw [he]
  have hnorm_p : ‖p‖≤r := by simpa [mem_closedBall,dist_zero_right] using hp
  have hnorm_q : ‖q‖≤r := by simpa [mem_closedBall,dist_zero_right] using hq
  have hp₂ : ‖((0:V),p.2)‖≤r := by
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    exact (le_max_right _ _).trans hnorm_p
  have hq₁ : ‖(q.1,(0:W))‖≤r := by
    rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    exact (le_max_left _ _).trans hnorm_q
  have hsub₁ : ‖(p.1-q.1,(0:W))‖≤‖p-q‖ := by
    rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),Prod.norm_def]
    exact le_max_left _ _
  have hsub₂ : ‖((0:V),p.2-q.2)‖≤‖p-q‖ := by
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),Prod.norm_def]
    exact le_max_right _ _
  have hC : 0≤coordMulBound e := by unfold coordMulBound; positivity
  have hCr : 0≤coordMulBound e*r := mul_nonneg hC h.pos.le
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  apply max_le
  · refine (norm_coordMul_le e _ _).trans ?_
    calc
      _ ≤ (coordMulBound e * ‖p-q‖)*r := by gcongr
      _ = (coordMulBound e*r)*‖p-q‖ := by ring
      _ ≤ (↑(1/2:ℝ≥0):ℝ)*‖p-q‖ := by
        simp only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
        exact mul_le_mul_of_nonneg_right h.mulSmall (norm_nonneg _)
  · refine (norm_coordMul_le e _ _).trans ?_
    calc
      _ ≤ (coordMulBound e*r)*‖p-q‖ := by gcongr
      _ ≤ (↑(1/2:ℝ≥0):ℝ)*‖p-q‖ := by
        simp only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
        exact mul_le_mul_of_nonneg_right h.mulSmall (norm_nonneg _)

omit [CompleteSpace A] [ProperSpace V] [ProperSpace W] in
theorem coordinateProduct_ball_bijective {r : ℝ} (h : SmallUnitBallData e r) :
    (∀ p ∈ closedBall 0 r, ∀ q ∈ closedBall 0 r,
        dist (coordinateProduct e p) (coordinateProduct e q) = dist p q) ∧
      Set.BijOn (coordinateProduct e) (closedBall 0 r) (closedBall 0 r) := by
  have ha := coordinateProduct_approximates e h
  have hi (p) (hp : p ∈ closedBall 0 r) (q) (hq : q ∈ closedBall 0 r) :=
    dist_eq_of_approximates_id ha (by norm_num) hp hq
  refine ⟨hi,?_,?_,?_⟩
  · intro p hp
    rwa [mem_closedBall,← coordinateProduct_zero e,hi p hp 0 (mem_closedBall_self h.pos.le)]
  · intro p hp q hq hEq
    exact dist_eq_zero.mp (by rw [← hi p hp q hq,hEq,dist_self])
  · simpa only [coordinateProduct_zero e] using
      surjOn_closedBall_of_approximates_id h.pos.le (by norm_num) ha

omit [IsUltrametricDist (V × W)] [CompleteSpace V] [CompleteSpace W] [ProperSpace V] [ProperSpace W] in
theorem unitCoord_product {r : ℝ} (h : SmallUnitBallData e r)
    {p : V×W} (hp : p ∈ closedBall 0 r) :
    unitCoord e (coordUnit e (p.1,0) * coordUnit e (0,p.2)) =
      coordinateProduct e p := by
  have hp' : p.1 ∈ closedBall (0:V) r ∧ p.2 ∈ closedBall (0:W) r := by
    rwa [show (0:V×W)=(0,0) from rfl,← closedBall_prod_same] at hp
  have h₁ : (p.1,(0:W)) ∈ closedBall (0:V×W) r := by
    rw [show (0:V×W)=(0,0) from rfl,← closedBall_prod_same]
    exact ⟨hp'.1,mem_closedBall_self h.pos.le⟩
  have h₂ : ((0:V),p.2) ∈ closedBall (0:V×W) r := by
    rw [show (0:V×W)=(0,0) from rfl,← closedBall_prod_same]
    exact ⟨mem_closedBall_self h.pos.le,hp'.2⟩
  rw [unitCoord_mul,unitCoord_coordUnit e h h₁,unitCoord_coordUnit e h h₂]
  simp [coordLeft,coordinateProduct]

variable [SecondCountableTopology V] [SecondCountableTopology W]
variable [MeasurableSpace V] [BorelSpace V] [MeasurableSpace W] [BorelSpace W]
variable [MeasurableSpace A] [BorelSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]

omit [IsUltrametricDist (V × W)] [CompleteSpace V] [CompleteSpace W] [ProperSpace V] [ProperSpace W] in
omit [SecondCountableTopology V] [MeasurableSpace A] [BorelSpace A] in
theorem measurable_coordUnit : Measurable (coordUnit e) := by
  let S := (fun p : V×W => 1+e p) ⁻¹' {a : A | IsUnit a}
  have hS : IsOpen S := Units.isOpen.preimage (continuous_const.add e.continuous)
  have hc : ContinuousOn (coordUnit e) S := by
    apply Units.isOpenEmbedding_val.isEmbedding.continuousOn_iff.mpr
    have hcont : Continuous (fun p : V×W => 1+e p) := continuous_const.add e.continuous
    apply hcont.continuousOn.congr
    intro p hp
    change IsUnit (1+e p) at hp
    exact (by rw [Function.comp_apply,coordUnit,dite_eq_left hp,IsUnit.unit_spec])
  have hm := hc.measurable_piecewise (g:=fun _=> (1:Aˣ)) continuous_const.continuousOn hS.measurableSet
  have he : S.piecewise (coordUnit e) (fun _ => (1:Aˣ)) = coordUnit e := by
    funext p
    by_cases hp : p∈S
    · exact Set.piecewise_eq_of_mem _ _ _ hp
    · rw [Set.piecewise_eq_of_notMem _ _ _ hp,coordUnit]
      change ¬IsUnit (1+e p) at hp
      rw [dite_eq_right hp]
  rwa [he] at hm

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration
