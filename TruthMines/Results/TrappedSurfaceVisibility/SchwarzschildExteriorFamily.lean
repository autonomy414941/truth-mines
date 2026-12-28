module

public import TruthMines.Results.TrappedSurfaceVisibility.SchwarzschildDoubleNull
public import TruthMines.Results.TrappedSurfaceVisibility.SchwarzschildIncomingSheet

/-!
# The complete Cauchy-anchored uniform exterior strip family

This is an actual family of maps of the exterior ingoing manifold.
Every compact set is left by the initial round spheres. Every
retarded outer cut is covered by its full compact incoming null sheet.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.TrappedSurfaceVisibility.Schwarzschild

local notation "I₄" => 𝓘(ℝ,V₄)
local notation "I₂" => 𝓘(ℝ,V₂)
local notation "Istrip" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (ModelWithCorners.prod 𝓘(ℝ,ℝ) I₂)

def stripLower (n : ℕ) : ℝ := -Real.sqrt (stripR n)
def stripUpper (n : ℕ) : ℝ := Real.sqrt (stripR n)

theorem stripLower_tendsto : Tendsto stripLower atTop atBot := by
  unfold stripLower
  exact tendsto_neg_atTop_atBot.comp (Real.tendsto_sqrt_atTop.comp stripR_tendsto)

theorem stripUpper_tendsto : Tendsto stripUpper atTop atTop :=
  Real.tendsto_sqrt_atTop.comp stripR_tendsto

private theorem strip_radial_bounds (n : ℕ) {z : Strip}
    (hz : z∈exteriorStripBox (stripLower n) (stripUpper n) (stripR n) 1) :
    2<stripRadius z ∧ 3*stripR n/16≤stripRadius z ∧ stripRadius z≤9*stripR n/8 :=
  exteriorRadius_bounds (by linarith [(stripR_bounds n).1]) hz.1 hz.2.1

theorem strip_lapse_lower (n : ℕ) {z : Strip}
    (hz : z∈exteriorStripBox (stripLower n) (stripUpper n) (stripR n) 1) :
    1/4≤stripLapse z := by
  have hr := strip_radial_bounds n hz
  have hi : (stripRadius z)⁻¹ ≤ 1/2 := by
    rw [inv_eq_one_div]
    exact (div_le_div_iff₀ (stripRadius_pos z) (by norm_num : 0<(2:ℝ))).2 (by linarith)
  have hsq := stripLapse_sq z
  have hnon : 0≤stripLapse z := by unfold stripLapse; positivity
  by_contra! h
  nlinarith [mul_nonneg (show 0≤(1/4:ℝ)-stripLapse z by linarith)
    (show 0≤(1/4:ℝ)+stripLapse z by linarith)]

theorem strip_gamma_symm (z : Strip) : (stripGamma z).IsSymm := by
  ext i j
  simp [stripGamma,Matrix.one_apply,eq_comm]

theorem strip_gamma_bounds (n : ℕ) {z : Strip}
    (hz : z∈exteriorStripBox (stripLower n) (stripUpper n) (stripR n) 1) (ξ : V₂) :
    (1/32:ℝ)*(stripR n)^2*‖ξ‖^2≤∑ i : Fin 2,∑ j : Fin 2,stripGamma z i j*ξ i*ξ j ∧
    (∑ i : Fin 2,∑ j : Fin 2,stripGamma z i j*ξ i*ξ j)≤6*(stripR n)^2*‖ξ‖^2 := by
  rw [stripGamma_pair]
  have hr := strip_radial_bounds n hz
  have hd := stereoDen_bounds hz.2.2
  have hR : 0<stripR n := by linarith [(stripR_bounds n).1]
  have hs : ‖ξ‖^2=ξ 0*ξ 0+ξ 1*ξ 1 := by
    rw [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _)]
    simp [Fin.sum_univ_two,Real.norm_eq_abs,sq_abs,pow_two]
  rw [← hs]
  have hA : stripRadius z ^ 2 * (4/(stereoDen z.2.2)^2) ≥ (1/32:ℝ)*(stripR n)^2 := by
    have hi : 1≤4/(stereoDen z.2.2)^2 := by
      apply (le_div_iff₀ (sq_pos_of_pos (stereoDen_pos _))).2
      nlinarith [mul_nonneg (show 0≤2-stereoDen z.2.2 by linarith [hd.2])
        (show 0≤2+stereoDen z.2.2 by linarith [hd.1])]
    have hrr : (3*stripR n/16)^2≤(stripRadius z)^2 := by
      nlinarith [mul_nonneg (show 0≤stripRadius z-3*stripR n/16 by linarith [hr.2.1])
        (show 0≤stripRadius z+3*stripR n/16 by linarith [stripRadius_pos z])]
    have hm := mul_le_mul_of_nonneg_left hi (sq_nonneg (stripRadius z))
    nlinarith [sq_nonneg (stripR n)]
  have hB : stripRadius z^2*(4/(stereoDen z.2.2)^2) ≤ 6*(stripR n)^2 := by
    have hi : 4/(stereoDen z.2.2)^2≤4 := by
      apply (div_le_iff₀ (sq_pos_of_pos (stereoDen_pos _))).2
      nlinarith [mul_nonneg (show 0≤stereoDen z.2.2-1 by linarith [hd.1])
        (show 0≤stereoDen z.2.2+1 by linarith [hd.1])]
    have hrr : stripRadius z^2≤(9*stripR n/8)^2 := by
      nlinarith [mul_nonneg (show 0≤9*stripR n/8-stripRadius z by linarith [hr.2.2])
        (show 0≤9*stripR n/8+stripRadius z by linarith [stripRadius_pos z])]
    have hm := mul_le_mul_of_nonneg_left hi (sq_nonneg (stripRadius z))
    nlinarith [sq_nonneg (stripR n)]
  exact ⟨mul_le_mul_of_nonneg_right hA (sq_nonneg _),mul_le_mul_of_nonneg_right hB (sq_nonneg _)⟩

theorem strip_dv_future (z : Strip) :
    let X := mfderiv Istrip I₄ stripMap z (0,1,0)
    X≠0 ∧ metric.FutureCausalAt (orientation.field (stripMap z)) X := by
  dsimp only
  let X := mfderiv Istrip I₄ stripMap z (0,1,0)
  have hnull : metric.form (stripMap z) X X=0 := by
    unfold X
    rw [strip_pullback,stripGamma_pair]
    simp
  have ht : EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 4) X>0 := by
    unfold X
    rw [stripMap_mfderiv]
    change 0<stripRate z (0,1,0) 0
    rw [stripRate_time]
    unfold stripRadiusRate
    change 0<1-((stripRadius z-1)/stripRadius z)*((1-0)/2)
    have hr := stripRadius_pos z
    have hi : (stripRadius z-1)/stripRadius z < 1 :=
      (div_lt_iff₀ hr).2 (by linarith)
    nlinarith
  have h := (futureCausal_nonzero_iff (stripMap z) X).2 ⟨by rw [← metric_eval,hnull],ht⟩
  exact ⟨h.2,h.1⟩

theorem strip_outer_inj (n : ℕ) (u : ℝ) :
    Function.Injective (fun ϑ : V₂=>stripMap (u,2*stripR n,ϑ)) := by
  intro y z h
  let r := exteriorRadius ((2*stripR n-u)/2)
  have hr : 0<r := lt_trans zero_lt_one (exteriorRadius_gt_one _)
  have h' : sphereAt (2*stripR n-r) r hr (stereo y)=sphereAt (2*stripR n-r) r hr (stereo z) := h
  have he := sphereAt_injective (2*stripR n-r) r hr h'
  exact stereoRaw_injective (congrArg Subtype.val he)

theorem cauchySheet_anchor_radius (n : ℕ) (u : ℝ)
    (hu : u∈Icc (stripLower n) (stripUpper n)) (y : Sphere) :
    radius ((cauchySheet n u hu).Φ (y,0)).val=anchorRadius n := by
  change radius (incoming (2*stripR n) (anchorRadius n) (y,0)).val=anchorRadius n
  have hr : 0<anchorRadius n-0 := by linarith [anchorRadius_ge n]
  rw [incoming_eq _ _ (y,0) hr]
  exact (radial_point_radius _ _ _ hr).trans (sub_zero _)

theorem cauchySheet_end_eq (n : ℕ) (u : ℝ)
    (hu : u∈Icc (stripLower n) (stripUpper n)) (θ : V₂) :
    (cauchySheet n u hu).endCut (stereo θ)=stripMap (u,2*stripR n,θ) := by
  let r := exteriorRadius ((2*stripR n-u)/2)
  have h : 0<anchorRadius n-(anchorRadius n-r) := by
    rw [show anchorRadius n-(anchorRadius n-r)=r by ring]
    exact lt_trans zero_lt_one (exteriorRadius_gt_one _)
  change incoming (2*stripR n) (anchorRadius n) (stereo θ,anchorRadius n-r)=_
  rw [incoming_eq _ _ _ h]
  apply Subtype.ext
  change eventsRaw (2*stripR n-(anchorRadius n-(anchorRadius n-r)))
    (anchorRadius n-(anchorRadius n-r)) (stereo θ) =
      eventsRaw (2*stripR n-r) r (stereo θ)
  rw [show anchorRadius n-(anchorRadius n-r)=r by ring]

/-- Full, S-independent exterior family in the exact statement. -/
def exteriorFamily : CauchyExteriorStripFamily metric orientation connection cauchySection Sphere where
  r_ang := 1
  c_lapse := 1/4
  c_met := 1/32
  C_met := 6
  C_shift := 0
  hr_ang := by norm_num
  hc_lapse := by norm_num
  hc_met := by norm_num
  hC_met := by norm_num
  hC_shift := by norm_num
  u_minus := stripLower
  u_plus := stripUpper
  R := stripR
  hu := fun n=>by unfold stripLower stripUpper; linarith [Real.sqrt_nonneg (stripR n)]
  hR := fun n=>by linarith [(stripR_bounds n).1]
  tendsto_R := stripR_tendsto
  U_strip := fun _=>univ
  isOpen_U_strip := fun _=>isOpen_univ
  box_sub := fun _=>subset_univ _
  χ := fun _=>stripMap
  smooth_χ := fun _=>stripMap_smooth.contMDiffOn
  Ω := fun _=>stripLapse
  b := fun _ _=>0
  γ := fun _=>stripGamma
  pullback_metric := by
    intro n z _ w v
    simpa using strip_pullback z w v
  future_dv := fun _ z _=>strip_dv_future z
  lapse_lower := fun n _ h=>strip_lapse_lower n h
  gamma_symm := fun _ z _=>strip_gamma_symm z
  gamma_bounds := fun n _ h ξ=>strip_gamma_bounds n h ξ
  shift_bound := fun _ _ _=>by simp
  inj_outer_cut := fun n u _=>(strip_outer_inj n u).injOn
  incoming_sheet := by
    intro K hK
    obtain ⟨C,hC⟩ := hK.bddAbove_image
      (radius_continuous.comp (continuous_subtype_val : Continuous (Subtype.val : domain→V₄))).continuousOn
    filter_upwards [anchorRadius_tendsto.eventually (eventually_gt_atTop C)] with n hn
    intro u hu
    refine ⟨cauchySheet n u hu,?_,?_⟩
    · intro y hy
      have h := hC (mem_image_of_mem (fun p : domain=>radius p.val) hy)
      rw [cauchySheet_anchor_radius n u hu y] at h
      linarith
    · rintro _ ⟨θ,_,rfl⟩
      exact ⟨stereo θ,cauchySheet_end_eq n u hu θ⟩

end TruthMines.Results.TrappedSurfaceVisibility.Schwarzschild
