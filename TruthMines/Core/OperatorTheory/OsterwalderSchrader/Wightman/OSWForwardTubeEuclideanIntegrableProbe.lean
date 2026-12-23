module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeEuclideanGrowthProbe
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeCollisionSupportProbe

@[expose] public section

noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology ContDiff SchwartzMap FourierTransform BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWPointJetsComplex OSWActualTemporalBoundary BorchersSchwartzProbe
open OSWForwardTubeEuclideanDensity OSWForwardTubeEuclideanGrowth OSWForwardTubeCollisionTaylor
open OSWForwardTubeCollisionSupport

namespace OSWForwardTubeEuclideanIntegrable

theorem wickEuclideanDensity_zero {W : ScalarFamily} {k : ℕ} {X : Tuples (k+1)}
    (hX : X∉nonCollision (k+1)) : wickEuclideanDensity W X=0 := by
  rw [wickEuclideanDensity,dite_eq_right hX]

theorem wickEuclideanDensity_measurable {F W : ScalarFamily} {K : TemperedSchwingerTimeTube F}
    (h : CorrectedScalarOSAxioms F) (hW : IsAbsoluteWickBoundary K W) (hInv : WInvariant W) (k : ℕ) :
    Measurable (wickEuclideanDensity (k:=k) W) := by
  classical
  have hP := (wickEuclideanDensity_continuousOn (k:=k) h hW hInv).measurable_piecewise
    (g:=fun _=>0) continuousOn_const (nonCollision_open _).measurableSet
  have e : (nonCollision (k+1)).piecewise (wickEuclideanDensity W) (fun _=>0)=wickEuclideanDensity W := by
    funext X
    by_cases hX : X∈nonCollision (k+1)
    · exact piecewise_eq_of_mem _ _ _ hX
    · rw [piecewise_eq_of_notMem _ _ _ hX,wickEuclideanDensity_zero hX]
  rwa [e] at hP

/-- Every original collision-flat Schwartz test suppresses all
diagonal singularities of the same actual Euclidean Wick density,
and has sufficient decay in all center and relative coordinates. -/
theorem wickEuclideanDensity_flat_weighted {F W : ScalarFamily} {K : TemperedSchwingerTimeTube F}
    (h : CorrectedScalarOSAxioms F) (hW : IsAbsoluteWickBoundary K W) (hInv : WInvariant W)
    {k : ℕ} (f : Test (k+1)) (hf : CollisionFlat f) (p : ℕ) :
    ∃ A : ℝ,0≤A ∧ ∀ X : Tuples (k+1),
      (1+‖X‖)^p*‖wickEuclideanDensity W X*f X‖≤A := by
  obtain ⟨m,C,hC,hK⟩ := wickEuclideanDensity_growth h hW hInv k
  obtain ⟨E,hE,T⟩ := weighted_flat_Taylor f (2*m+p) m
  let B := (2:ℝ)^(2*m+p-1)*
    (SchwartzMap.seminorm ℂ 0 0 f+SchwartzMap.seminorm ℂ (2*m+p) 0 f)
  have hB0 : 0≤SchwartzMap.seminorm ℂ 0 0 f := apply_nonneg _ _
  have hB1 : 0≤SchwartzMap.seminorm ℂ (2*m+p) 0 f := apply_nonneg _ _
  have hB : 0≤B := by dsimp [B]; positivity
  refine ⟨C*(E+B),by positivity,fun X=>?_⟩
  by_cases hX : X∈nonCollision (k+1)
  · have hs := depth_pos X hX
    have hs₁ := depth_le_one X
    have hF : (1+‖X‖)^(2*m+p)*‖f X‖≤(E+B)*(depth X)^(m+1) := by
      rcases depth_cases X with hσ|⟨ij,hij⟩
      · have h0 : ‖f X‖≤SchwartzMap.seminorm ℂ 0 0 f := by
          simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 0 0 f X
        have h1 : ‖X‖^(2*m+p)*‖f X‖≤SchwartzMap.seminorm ℂ (2*m+p) 0 f := by
          simpa only [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ (2*m+p) 0 f X
        rw [hσ,one_pow,mul_one]
        refine ((mul_le_mul_of_nonneg_right (add_pow_le zero_le_one (norm_nonneg X) (2*m+p)) (norm_nonneg _)).trans ?_).trans
          (le_add_of_nonneg_left hE)
        rw [one_pow,mul_assoc,add_mul,one_mul]
        exact mul_le_mul_of_nonneg_left (add_le_add h0 h1) (by positivity)
      · let Y := collapseSlot X ij.val.1 ij.val.2
        have hn : ‖X-Y‖≤depth X := (norm_sub_collapse_le X _ _).trans_eq hij.symm
        exact ((T X Y (hn.trans hs₁) (hf Y (collapseSlot_collides X ij.property)).2).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn _) hE)).trans
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (by positivity))
    have hp : 0≤C*(depth X)⁻¹^m := by positivity
    calc
      _ = (1+‖X‖)^p*(‖wickEuclideanDensity W X‖*‖f X‖) := by rw [norm_mul]
      _ ≤ (1+‖X‖)^p*((C*(1+‖X‖)^(2*m)*(depth X)⁻¹^m)*‖f X‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hK X hX) (norm_nonneg _)) (by positivity)
      _ = (C*(depth X)⁻¹^m)*((1+‖X‖)^(2*m+p)*‖f X‖) := by rw [pow_add]; ring
      _ ≤ (C*(depth X)⁻¹^m)*((E+B)*(depth X)^(m+1)) := mul_le_mul_of_nonneg_left hF hp
      _ = C*(E+B)*depth X := by
        rw [pow_succ,show (C*(depth X)⁻¹^m)*((E+B)*(depth X^m*depth X))=
          C*(E+B)*((depth X)⁻¹^m*depth X^m)*depth X by ring,
          ←mul_pow,inv_mul_cancel₀ hs.ne',one_pow,mul_one]
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hs₁
  · rw [wickEuclideanDensity_zero hX,zero_mul,norm_zero,mul_zero]
    positivity

theorem wickEuclideanDensity_integrable {F W : ScalarFamily} {K : TemperedSchwingerTimeTube F}
    (h : CorrectedScalarOSAxioms F) (hW : IsAbsoluteWickBoundary K W) (hInv : WInvariant W)
    {k : ℕ} (f : Test (k+1)) (hf : CollisionFlat f) :
    Integrable (fun X=>wickEuclideanDensity W X*f X) := by
  letI : (volume : Measure Euclidean4).IsAddHaarMeasure := by
    rw [←(EuclideanSpace.basisFun (Fin 4) ℝ).addHaar_eq_volume]
    infer_instance
  let μ : Measure (Tuples (k+1)) := volume
  letI : μ.IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  letI : μ.HasTemperateGrowth := inferInstance
  let g (X : Tuples (k+1)) := wickEuclideanDensity W X*f X
  obtain ⟨A,_,hA⟩ := wickEuclideanDensity_flat_weighted h hW hInv f hf 0
  obtain ⟨B,_,hB⟩ := wickEuclideanDensity_flat_weighted h hW hInv f hf μ.integrablePower
  have hg : AEStronglyMeasurable g μ :=
    ((wickEuclideanDensity_measurable h hW hInv k).mul f.continuous.measurable).aestronglyMeasurable
  have H := integrable_of_le_of_pow_mul_le (C₁:=A) (C₂:=B) (k:=0)
    (show ∀ X,‖g X‖≤A by simpa only [pow_zero,one_mul] using hA)
    (fun X=>by simpa only [zero_add] using
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg X) (show ‖X‖≤1+‖X‖ by linarith) μ.integrablePower)
        (norm_nonneg (g X))).trans (hB X)) hg
  exact (integrable_norm_iff hg).mp (by simpa only [pow_zero,one_mul] using H)

end OSWForwardTubeEuclideanIntegrable
