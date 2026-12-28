module

public import TruthMines.Results.TrappedSurfaceVisibility.SchwarzschildTortoise
public import TruthMines.Results.TrappedSurfaceVisibility.SchwarzschildStereographic
public import TruthMines.Results.TrappedSurfaceVisibility.SchwarzschildAngularConnection

/-!
# Genuine exterior double-null coordinate strips

The actual coordinate map is obtained by inverting the tortoise
coordinate; its angular factor is the genuine stereographic metric.
The exact pullback and uniform bounds hold on all the stipulated boxes.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Bundle
open scoped Topology ContDiff Manifold
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.TrappedSurfaceVisibility.Schwarzschild

local notation "I₄" => 𝓘(ℝ,V₄)
local notation "I₂" => 𝓘(ℝ,V₂)
abbrev Strip := ℝ × ℝ × V₂
local notation "Istrip" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (ModelWithCorners.prod 𝓘(ℝ,ℝ) I₂)

/-- Inverse tortoise radius at retarded/advanced coordinates (u,v). -/
def stripRadius (z : Strip) : ℝ := exteriorRadius ((z.2.1-z.1)/2)

theorem stripRadius_pos (z : Strip) : 0<stripRadius z :=
  lt_trans zero_lt_one (exteriorRadius_gt_one _)

def stripRaw (z : Strip) : V₄ :=
  (z.2.1-stripRadius z) • EuclideanSpace.single 0 1+
    stripRadius z • spatialInsert (stereoRaw z.2.2)

theorem stripRaw_eq (z : Strip) :
    stripRaw z = eventsRaw (z.2.1-stripRadius z) (stripRadius z) (stereo z.2.2) := rfl

/-- The actual double-null coordinate map into the punctured manifold. -/
def stripMap (z : Strip) : domain :=
  sphereAt (z.2.1-stripRadius z) (stripRadius z) (stripRadius_pos z) (stereo z.2.2)

theorem stripMap_radius (z : Strip) : radius (stripMap z).val=stripRadius z :=
  radial_point_radius _ _ _ (stripRadius_pos z)

theorem stripRadius_smooth : ContDiff ℝ ∞ stripRadius := by
  unfold stripRadius
  apply exteriorRadius_smooth.comp
  exact ((contDiff_fst.comp contDiff_snd).sub contDiff_fst).div_const 2

theorem stripRaw_smooth : ContDiff ℝ ∞ stripRaw := by
  unfold stripRaw
  exact ((contDiff_fst.comp contDiff_snd).sub stripRadius_smooth).smul contDiff_const |>.add
    (stripRadius_smooth.smul (spatialInsert.contDiff.comp (stereoRaw_smooth.comp (contDiff_snd.comp contDiff_snd))))

private theorem domain_lift_smoothAt {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {f : M→domain} {p : M}
    (hf : ContMDiffAt I I₄ ∞ (fun q => (f q).val) p) : ContMDiffAt I I₄ ∞ f p := by
  rw [contMDiffAt_iff] at hf ⊢
  refine ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hf.1,?_⟩
  simpa [Function.comp_def,extChartAt,TopologicalSpace.Opens.chartAt_eq] using hf.2

theorem stripMap_smooth : ContMDiff Istrip I₄ ∞ stripMap := by
  intro z
  apply domain_lift_smoothAt
  have h : ContMDiff 𝓘(ℝ,Strip) I₄ ∞ stripRaw := stripRaw_smooth.contMDiff
  have h' : ContMDiff Istrip I₄ ∞ stripRaw := by
    simpa +instances only [modelWithCornersSelf_prod,← chartedSpaceSelf_prod] using h
  exact h'.contMDiffAt

/-- Directional derivative of the inverse tortoise radius. -/
def stripRadiusRate (z w : Strip) : ℝ :=
    ((stripRadius z-1)/stripRadius z)*((w.2.1-w.1)/2)

theorem stripRadius_line_deriv (z w : Strip) :
    HasDerivAt (fun s : ℝ=>stripRadius (z+s • w)) (stripRadiusRate z w) 0 := by
  have hlin : HasDerivAt (fun s : ℝ=>((z+s • w).2.1-(z+s • w).1)/2)
      ((w.2.1-w.1)/2) 0 := by
    have h₁ := ((hasDerivAt_id (0:ℝ)).mul_const w.1).const_add z.1
    have h₂ := ((hasDerivAt_id (0:ℝ)).mul_const w.2.1).const_add z.2.1
    simpa [id_eq,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] using (h₂.sub h₁).div_const 2
  have h := exteriorRadius_hasDeriv ((z.2.1-z.1)/2)
  have h' : HasDerivAt exteriorRadius
      ((exteriorRadius ((z.2.1-z.1)/2)-1)/exteriorRadius ((z.2.1-z.1)/2))
      (((z+(0:ℝ) • w).2.1-(z+(0:ℝ) • w).1)/2) := by simpa only [zero_smul,add_zero] using h
  exact h'.comp 0 hlin

/-- True differential of the coordinate map, split in the time,
radial and angular directions. -/
def stripRate (z w : Strip) : V₄ :=
  (w.2.1-stripRadiusRate z w) • EuclideanSpace.single 0 1+
  stripRadiusRate z w • spatialInsert (stereoRaw z.2.2)+
  stripRadius z • spatialInsert (fderiv ℝ stereoRaw z.2.2 w.2.2)

theorem stripRaw_deriv (z w : Strip) : fderiv ℝ stripRaw z w=stripRate z w := by
  have hl : HasDerivAt (fun s : ℝ=>z+s • w) w 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add z
  have hd : HasFDerivAt stripRaw (fderiv ℝ stripRaw z) (z+(0:ℝ) • w) := by
    simpa only [zero_smul,add_zero] using (stripRaw_smooth.contDiffAt.differentiableAt
      (by simp : (∞ : ℕ∞ω)≠0)).hasFDerivAt
  have hD := hd.comp_hasDerivAt 0 hl
  have hr := stripRadius_line_deriv z w
  have hv : HasDerivAt (fun s : ℝ=>(z+s • w).2.1) w.2.1 0 := by
    simpa [Prod.smul_snd,Prod.smul_fst,smul_eq_mul,id_eq] using
      ((hasDerivAt_id (0:ℝ)).mul_const w.2.1).const_add z.2.1
  have ha : HasDerivAt (fun s : ℝ=>(z+s • w).2.2) w.2.2 0 := by
    simpa [Prod.smul_snd,id_eq] using
      ((hasDerivAt_id (0:ℝ)).smul_const w.2.2).const_add z.2.2
  have hs : HasFDerivAt stereoRaw (fderiv ℝ stereoRaw z.2.2) ((z+(0:ℝ) • w).2.2) := by
    simpa only [zero_smul,add_zero] using (stereoRaw_smooth.contDiffAt.differentiableAt
      (by simp : (∞ : ℕ∞ω)≠0)).hasFDerivAt
  have hS := spatialInsert.hasFDerivAt.comp_hasDerivAt 0 (hs.comp_hasDerivAt 0 ha)
  have h := ((hv.sub hr).smul_const (EuclideanSpace.single 0 (1:ℝ))).add (hr.smul hS)
  have e : HasDerivAt (fun s : ℝ=>stripRaw (z+s • w)) (stripRate z w) 0 := by
    convert h using 1
    · funext s; simp [stripRaw,Function.comp_apply,Pi.smul_apply,Pi.add_apply]
    · simp only [stripRate,Function.comp_apply,zero_smul,add_zero]
      abel
  exact hD.unique e

theorem stripMap_mfderiv (z w : Strip) :
    mfderiv Istrip I₄ stripMap z w=stripRate z w := by
  have h := mfderiv_comp z
    ((TruthMines.Results.StationaryKillingPrehorizonExclusion.openSpacetime4_sub_val_smooth domain).mdifferentiableAt (by simp))
    (stripMap_smooth.mdifferentiableAt (by simp))
  rw [coordinate_val_deriv] at h
  change mfderiv Istrip I₄ stripRaw z = _ at h
  have he := congrArg (fun m : Strip→L[ℝ] V₄=>m w) h
  change mfderiv Istrip I₄ stripRaw z w = mfderiv Istrip I₄ stripMap z w at he
  rw [← he]
  have hExt (x : Strip) : (⇑(extChartAt Istrip x).symm : Strip→Strip) = id := by
    rw [extChartAt_prod,extChartAt_prod,extChartAt_model_space_eq_id,
      extChartAt_model_space_eq_id,extChartAt_model_space_eq_id]
    funext q
    rfl
  have hm : HasMFDerivAt Istrip I₄ stripRaw z (fderiv ℝ stripRaw z) := by
    refine ⟨stripRaw_smooth.continuous.continuousAt,?_⟩
    have hrange : range Istrip = (univ : Set Strip) := by
      rw [← modelWithCornersSelf_prod,← modelWithCornersSelf_prod]
      simp
    simp only [writtenInExtChartAt,hExt,extChartAt_model_space_eq_id,PartialEquiv.refl_symm,
      PartialEquiv.refl_coe,Function.id_comp,Function.comp_id,hrange]
    exact (stripRaw_smooth.contDiffAt.differentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)).hasFDerivAt.hasFDerivWithinAt
  rw [hm.mfderiv]
  exact stripRaw_deriv z w

theorem stripRate_time (z w : Strip) : stripRate z w 0 = w.2.1-stripRadiusRate z w := by
  simp [stripRate,spatialInsert_zero,PiLp.single_apply]

theorem stripRate_radial (z w : Strip) :
    radialCovector (stripMap z).val (stripRate z w)=stripRadiusRate z w := by
  unfold stripRate
  rw [map_add,map_add,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  have h₀ : radialCovector (stripMap z).val (EuclideanSpace.single 0 1)=0 := by
    simp [radialCovector_apply,PiLp.single_apply]
  have h₁ : radialCovector (stripMap z).val (spatialInsert (stereoRaw z.2.2))=1 := by
    rw [radialCovector_apply]
    simp only [stripMap,radial_point_dir,spatialInsert_succ,stereo,← pow_two,stereoRaw_sq]
  have h₂ : radialCovector (stripMap z).val
      (spatialInsert (fderiv ℝ stereoRaw z.2.2 w.2.2))=0 := by
    rw [radialCovector_apply]
    simpa only [stripMap,radial_point_dir,spatialInsert_succ,stereo] using
      stereo_derivative_orthogonal z.2.2 w.2.2
  rw [h₀,h₁,h₂]
  ring

theorem stripRate_spatial_pair (z w v : Strip) :
    spatialDot (stripRate z w) (stripRate z v) =
      stripRadiusRate z w*stripRadiusRate z v +
      (stripRadius z)^2*(4/(stereoDen z.2.2)^2)*
        (w.2.2 0*v.2.2 0+w.2.2 1*v.2.2 1) := by
  have hs₀ := stereoRaw_sq z.2.2
  have hs₁ := stereo_derivative_orthogonal z.2.2 w.2.2
  have hs₂ := stereo_derivative_orthogonal z.2.2 v.2.2
  have hs₃ := stereo_derivative_pair z.2.2 w.2.2 v.2.2
  rw [Fin.sum_univ_three] at hs₀ hs₁ hs₂ hs₃
  unfold spatialDot
  rw [Fin.sum_univ_three]
  simp only [stripRate,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,PiLp.single_apply,
    Fin.succ_ne_zero,if_false,mul_zero,zero_add,spatialInsert_succ]
  linear_combination (stripRadiusRate z w*stripRadiusRate z v)*hs₀+
    (stripRadius z*stripRadiusRate z v)*hs₁+
    (stripRadius z*stripRadiusRate z w)*hs₂+
    (stripRadius z)^2*hs₃

/-- Exterior lapse in the convention −2 Ω²(du dv+dv du). -/
def stripLapse (z : Strip) : ℝ := Real.sqrt (1-(stripRadius z)⁻¹)/2

def stripGamma (z : Strip) : Matrix (Fin 2) (Fin 2) ℝ :=
  ((stripRadius z)^2*(4/(stereoDen z.2.2)^2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

theorem stripLapse_sq (z : Strip) : (stripLapse z)^2=(1-(stripRadius z)⁻¹)/4 := by
  unfold stripLapse
  rw [div_pow,Real.sq_sqrt]
  · norm_num
  · have h := exteriorRadius_gt_one ((z.2.1-z.1)/2)
    have h' : (stripRadius z)⁻¹ ≤ 1 := (inv_le_one₀ (stripRadius_pos z)).2 h.le
    linarith

theorem stripGamma_pair (z : Strip) (a b : V₂) :
    (∑ i : Fin 2, ∑ j : Fin 2, stripGamma z i j*a i*b j) =
    (stripRadius z)^2*(4/(stereoDen z.2.2)^2)*(a 0*b 0+a 1*b 1) := by
  simp [stripGamma,Fin.sum_univ_two,Matrix.smul_apply,Matrix.one_apply]
  ring

/-- Actual physical pullback metric in the strip coordinates. -/
theorem strip_pullback (z w v : Strip) :
    metric.form (stripMap z) (mfderiv Istrip I₄ stripMap z w) (mfderiv Istrip I₄ stripMap z v) =
      -2*(stripLapse z)^2*(w.1*v.2.1+w.2.1*v.1)+
      ∑ i : Fin 2,∑ j : Fin 2,stripGamma z i j*w.2.2 i*v.2.2 j := by
  rw [stripMap_mfderiv,stripMap_mfderiv,metric_eval,metricForm_eval,stripMap_radius]
  rw [stripRate_time,stripRate_time,stripRate_radial,stripRate_radial,← spatialDot,stripRate_spatial_pair,
    stripLapse_sq,stripGamma_pair]
  unfold stripRadiusRate
  field_simp [(stripRadius_pos z).ne']
  ring

end TruthMines.Results.TrappedSurfaceVisibility.Schwarzschild
