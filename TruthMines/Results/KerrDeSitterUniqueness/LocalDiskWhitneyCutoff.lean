/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskWhitneyChain

/-! # Genuine scaled smooth interior cutoff

Use one fixed unit-scale bump and scale it about an arbitrary center.
The integral of its true squared gradient is invariant under this
planar affine change of variables.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

def whitneyUnitCutoff:ContDiffBump (0:Plane):=
  ⟨3,7/2,by norm_num,by norm_num⟩

def whitneyCutoff (c:Plane)(R:ℝ)(z:Plane):ℝ :=
  whitneyUnitCutoff (R⁻¹ • (z-c))

def whitneyCutoffEnergy : ℝ :=
  ∫ z:Plane,gradSq (whitneyUnitCutoff:Plane→ℝ) z

theorem whitneyCutoffEnergy_nonneg : 0≤whitneyCutoffEnergy := by
  unfold whitneyCutoffEnergy gradSq
  exact integral_nonneg fun _=>Finset.sum_nonneg fun _ _=>sq_nonneg _

theorem whitneyCutoff_smooth (c:Plane)(R:ℝ):ContDiff ℝ ∞ (whitneyCutoff c R):=
  whitneyUnitCutoff.contDiff.comp
    ((show ContDiff ℝ ∞ (fun _:Plane=>R⁻¹) from contDiff_const).smul
      (contDiff_id.sub (show ContDiff ℝ ∞ (fun _:Plane=>c) from contDiff_const)))

theorem whitneyCutoff_one (c:Plane){R:ℝ}(hR:0<R){z:Plane}(hz:z∈ball c (3*R)):
    whitneyCutoff c R z=1:=by
  apply whitneyUnitCutoff.one_of_mem_closedBall
  rw [mem_closedBall,dist_zero_right]
  change ‖R⁻¹ • (z-c)‖≤3
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)]
  have hz':‖z-c‖<3*R:=by simpa [mem_ball,dist_eq_norm] using hz
  have h:=mul_le_mul_of_nonneg_left hz'.le (inv_nonneg.mpr hR.le)
  convert h using 1
  field_simp [hR.ne']

theorem whitneyCutoff_support (c:Plane){R:ℝ}(hR:0<R):
    tsupport (whitneyCutoff c R)⊆closedBall c ((7/2)*R):=by
  apply closure_minimal ?_ isClosed_closedBall
  intro z hz
  by_contra h
  have hnorm: (7/2)*R<‖z-c‖:=by
    simpa [mem_closedBall,dist_eq_norm,not_le] using h
  have hnot:R⁻¹ • (z-c)∉tsupport whitneyUnitCutoff:=by
    rw [whitneyUnitCutoff.tsupport_eq]
    rw [mem_closedBall,dist_zero_right]
    change ¬‖R⁻¹ • (z-c)‖≤7/2
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)]
    have hh:=mul_lt_mul_of_pos_left hnorm (inv_pos.mpr hR)
    have hcancel:R⁻¹*((7/2)*R)=7/2:=by field_simp [hR.ne']
    rw [hcancel] at hh
    exact not_le_of_gt hh
  exact hnot (subset_tsupport (whitneyUnitCutoff:Plane→ℝ) hz)

private theorem whitneyCutoff_fderiv (c:Plane){R:ℝ}(hR:0<R)(x:Plane):
    fderiv ℝ (whitneyCutoff c R) (R • x+c)=R⁻¹ • fderiv ℝ (whitneyUnitCutoff:Plane→ℝ) x:=by
  let a:Plane→Plane:=fun z=>R⁻¹ • (z-c)
  have hax:a (R • x+c)=x:=by
    dsimp [a]
    rw [add_sub_cancel_right,smul_smul,inv_mul_cancel₀ hR.ne',one_smul]
  have ha:HasFDerivAt a (R⁻¹ • ContinuousLinearMap.id ℝ Plane) (R • x+c):=
    ((hasFDerivAt_id (R • x+c)).sub_const c).const_smul R⁻¹
  have hχ:ContDiff ℝ ∞ (whitneyUnitCutoff:Plane→ℝ):=whitneyUnitCutoff.contDiff
  have h:=((hχ.differentiable (by simp) (a (R • x+c))).hasFDerivAt).comp _ ha
  change fderiv ℝ ((whitneyUnitCutoff:Plane→ℝ) ∘ a) (R • x+c)=_
  rw [h.fderiv,hax]
  ext y
  simp

/-- The cutoff Dirichlet integral is genuinely independent of the
center and radius, using dimension two in the Haar change. -/
theorem whitneyCutoff_energy (c:Plane){R:ℝ}(hR:0<R):
    (∫ z:Plane,gradSq (whitneyCutoff c R) z)=whitneyCutoffEnergy:=by
  simp_rw [←gradientMagnitude_sq_eq_gradSq]
  unfold whitneyCutoffEnergy
  simp_rw [←gradientMagnitude_sq_eq_gradSq]
  unfold gradientMagnitude
  have h:=Measure.integral_comp_smul (μ:=(volume:Measure Plane))
    (fun z=>‖fderiv ℝ (whitneyCutoff c R) (z+c)‖^2) R
  have ht: (∫ z:Plane,‖fderiv ℝ (whitneyCutoff c R) (z+c)‖^2)=
      ∫ z:Plane,‖fderiv ℝ (whitneyCutoff c R) z‖^2:=
    (measurePreserving_add_right (volume:Measure Plane) c).integral_comp
      (Homeomorph.addRight c).measurableEmbedding (fun z:Plane=>‖fderiv ℝ (whitneyCutoff c R) z‖^2)
  rw [show Module.finrank ℝ Plane=2 by simp,abs_of_nonneg (inv_nonneg.mpr (sq_nonneg R)),
    smul_eq_mul,ht] at h
  simp_rw [whitneyCutoff_fderiv c hR,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),mul_pow,
    integral_const_mul,inv_pow] at h
  exact ((mul_right_inj' (inv_ne_zero (pow_ne_zero 2 hR.ne'))).1 h).symm

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
