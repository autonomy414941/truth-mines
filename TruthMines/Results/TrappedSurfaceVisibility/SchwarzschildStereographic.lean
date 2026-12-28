module

public import TruthMines.Results.TrappedSurfaceVisibility.SchwarzschildSphere

/-!
# Actual spherical stereographic chart and its exact conformal metric

The round angular cut uses the literal two-dimensional stereographic
parametrization of the unit sphere, with an explicit positive Gram
factor. All metric bounds below are therefore physical induced
coordinate estimates rather than assumed angular constants.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped ContDiff

namespace TruthMines.Results.TrappedSurfaceVisibility.Schwarzschild

/-- Positive stereographic denominator. -/
def stereoDen (z : V₂) : ℝ := 1+z 0^2+z 1^2

theorem stereoDen_pos (z : V₂) : 0<stereoDen z := by
  unfold stereoDen
  positivity

def stereoRaw (z : V₂) : V₃ :=
  WithLp.toLp 2 ![2*z 0/stereoDen z,2*z 1/stereoDen z,(2-stereoDen z)/stereoDen z]

theorem stereoRaw_sq (z : V₂) : ∑ i : Fin 3, (stereoRaw z i)^2=1 := by
  rw [Fin.sum_univ_three]
  simp [stereoRaw]
  field_simp [(stereoDen_pos z).ne']
  unfold stereoDen
  ring

theorem stereoRaw_norm (z : V₂) : ‖stereoRaw z‖=1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs,sq_abs,stereoRaw_sq,Real.sqrt_one]

/-- The genuine sphere point covered by a stereographic coordinate. -/
def stereo (z : V₂) : Sphere := ⟨stereoRaw z,by simpa [Metric.mem_sphere,dist_zero_right] using stereoRaw_norm z⟩

theorem stereoRaw_smooth : ContDiff ℝ ∞ stereoRaw := by
  unfold stereoRaw
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3=>ℝ)).symm.contDiff.comp
  apply contDiff_pi.2
  have hd : ContDiff ℝ ∞ stereoDen := by
    unfold stereoDen
    exact (contDiff_const.add ((EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).contDiff.pow 2)).add
      ((EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).contDiff.pow 2)
  intro i; fin_cases i
  · exact (contDiff_const.mul (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).contDiff).div hd
      (fun z=>(stereoDen_pos z).ne')
  · exact (contDiff_const.mul (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).contDiff).div hd
      (fun z=>(stereoDen_pos z).ne')
  · exact (contDiff_const.sub hd).div hd (fun z=>(stereoDen_pos z).ne')

theorem stereoRaw_injective : Function.Injective stereoRaw := by
  intro y z h
  have h₂ := congrArg (fun v : V₃=>v 2) h
  change (2-stereoDen y)/stereoDen y=(2-stereoDen z)/stereoDen z at h₂
  have hd : stereoDen y=stereoDen z := by
    field_simp [(stereoDen_pos y).ne',(stereoDen_pos z).ne'] at h₂
    linarith [h₂]
  ext i
  fin_cases i
  · have h₀ := congrArg (fun v : V₃=>v 0) h
    change 2*y 0/stereoDen y=2*z 0/stereoDen z at h₀
    rw [hd] at h₀
    field_simp [(stereoDen_pos z).ne'] at h₀
    exact h₀
  · have h₁ := congrArg (fun v : V₃=>v 1) h
    change 2*y 1/stereoDen y=2*z 1/stereoDen z at h₁
    rw [hd] at h₁
    field_simp [(stereoDen_pos z).ne'] at h₁
    exact h₁

/-- Derivative of the denominator in the direction w. -/
def stereoDenRate (z w : V₂) : ℝ := 2*(z 0*w 0+z 1*w 1)

theorem stereoDen_line_hasDeriv (z w : V₂) :
    HasDerivAt (fun s : ℝ=>stereoDen (z+s • w)) (stereoDenRate z w) 0 := by
  have hl : HasDerivAt (fun s : ℝ=>z+s • w) w 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add z
  have h₀ := (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).hasFDerivAt.comp_hasDerivAt (0:ℝ) hl
  have h₁ := (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).hasFDerivAt.comp_hasDerivAt (0:ℝ) hl
  have h := ((h₀.pow 2).const_add 1).add (h₁.pow 2)
  convert h using 1
  · funext s
    simp [stereoDen,Pi.add_apply,Function.comp_apply,PiLp.proj_apply]
  · simp [stereoDenRate,PiLp.proj_apply]
    ring

/-- Exact coordinate derivatives in all three Cartesian directions. -/
theorem stereo_derivative_coords (z w : V₂) :
    let D := fderiv ℝ stereoRaw z w
    D 0 = (2*w 0*stereoDen z-2*z 0*stereoDenRate z w)/(stereoDen z)^2 ∧
    D 1 = (2*w 1*stereoDen z-2*z 1*stereoDenRate z w)/(stereoDen z)^2 ∧
    D 2 = -2*stereoDenRate z w/(stereoDen z)^2 := by
  dsimp
  let D := fderiv ℝ stereoRaw z w
  have hl : HasDerivAt (fun s : ℝ=>z+s • w) w 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add z
  have he : HasFDerivAt stereoRaw (fderiv ℝ stereoRaw z) (z+(0:ℝ) • w) := by
    simpa only [zero_smul,add_zero] using (stereoRaw_smooth.contDiffAt.differentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)).hasFDerivAt
  have hD := he.comp_hasDerivAt 0 hl
  have hd := stereoDen_line_hasDeriv z w
  have hne : stereoDen (z+(0:ℝ) • w)≠0 := (stereoDen_pos _).ne'
  have h₀ := (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).hasFDerivAt.comp_hasDerivAt (0:ℝ) hl
  have h₁ := (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).hasFDerivAt.comp_hasDerivAt (0:ℝ) hl
  have q₀ := (h₀.const_mul 2).div hd hne
  have q₁ := (h₁.const_mul 2).div hd hne
  have q₂ := ((hasDerivAt_const (0:ℝ) (2:ℝ)).sub hd).div hd hne
  have d₀ := (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 3)).hasFDerivAt.comp_hasDerivAt (0:ℝ) hD
  have d₁ := (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 3)).hasFDerivAt.comp_hasDerivAt (0:ℝ) hD
  have d₂ := (EuclideanSpace.proj (𝕜:=ℝ) (2:Fin 3)).hasFDerivAt.comp_hasDerivAt (0:ℝ) hD
  have he₀ : (fun s : ℝ => (stereoRaw (z+s • w)) 0) =
      (fun s=>2*(z+s • w) 0/stereoDen (z+s • w)) := rfl
  have he₁ : (fun s : ℝ => (stereoRaw (z+s • w)) 1) =
      (fun s=>2*(z+s • w) 1/stereoDen (z+s • w)) := rfl
  have he₂ : (fun s : ℝ => (stereoRaw (z+s • w)) 2) =
      (fun s=>(2-stereoDen (z+s • w))/stereoDen (z+s • w)) := rfl
  change HasDerivAt (fun s : ℝ => (stereoRaw (z+s • w)) 0) (D 0) 0 at d₀
  change HasDerivAt (fun s : ℝ => (stereoRaw (z+s • w)) 1) (D 1) 0 at d₁
  change HasDerivAt (fun s : ℝ => (stereoRaw (z+s • w)) 2) (D 2) 0 at d₂
  rw [he₀] at d₀
  rw [he₁] at d₁
  rw [he₂] at d₂
  have e₀ := d₀.unique q₀
  have e₁ := d₁.unique q₁
  have e₂ := d₂.unique q₂
  simp only [Pi.mul_apply,Pi.sub_apply,Function.comp_apply,PiLp.proj_apply,zero_smul,add_zero] at e₀ e₁ e₂
  refine ⟨e₀,e₁,?_⟩
  rw [e₂]
  congr 1
  ring

/-- Unit radial direction is orthogonal to the actual coordinate derivative. -/
theorem stereo_derivative_orthogonal (z w : V₂) :
    ∑ i : Fin 3,stereoRaw z i*fderiv ℝ stereoRaw z w i=0 := by
  obtain ⟨h₀,h₁,h₂⟩ := stereo_derivative_coords z w
  rw [Fin.sum_univ_three,h₀,h₁,h₂]
  simp [stereoRaw]
  field_simp [(stereoDen_pos z).ne']
  unfold stereoDen stereoDenRate
  ring

/-- The exact conformal factor of the round spherical metric. -/
theorem stereo_derivative_pair (z w v : V₂) :
    ∑ i : Fin 3,fderiv ℝ stereoRaw z w i*fderiv ℝ stereoRaw z v i =
      (4/(stereoDen z)^2)*(w 0*v 0+w 1*v 1) := by
  obtain ⟨hw₀,hw₁,hw₂⟩ := stereo_derivative_coords z w
  obtain ⟨hv₀,hv₁,hv₂⟩ := stereo_derivative_coords z v
  rw [Fin.sum_univ_three,hw₀,hw₁,hw₂,hv₀,hv₁,hv₂]
  field_simp [(stereoDen_pos z).ne']
  unfold stereoDen stereoDenRate
  ring

theorem stereoDen_bounds {z : V₂} (hz : z∈Metric.closedBall 0 1) :
    1≤stereoDen z ∧ stereoDen z≤2 := by
  have hn : ‖z‖≤1 := by simpa [Metric.mem_closedBall,dist_zero_right] using hz
  have hsq : ‖z‖^2 = z 0^2+z 1^2 := by
    rw [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _)]
    simp [Fin.sum_univ_two,Real.norm_eq_abs,sq_abs]
  unfold stereoDen
  constructor
  · nlinarith [sq_nonneg (z 0),sq_nonneg (z 1)]
  · nlinarith [norm_nonneg z,hsq]

end TruthMines.Results.TrappedSurfaceVisibility.Schwarzschild
