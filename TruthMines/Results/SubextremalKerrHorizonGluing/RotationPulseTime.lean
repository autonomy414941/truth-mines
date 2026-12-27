module

public import TruthMines.Results.SubextremalKerrHorizonGluing.RotationMemoryIntegral

/-!
# Physical compact rotation pulses and their exact time integrals

The rescaled time derivative and change of variables cancel exactly.
Four disjoint pulse windows with exponential starting weights
therefore realize the pure antisymmetric memory of the actual
angular metric.
-/
@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation

open TruthMines.BlackHoleUniqueness Pulse Collar

def localTime (o τ : ℝ) (z : Vec4) := (z 1-o)/τ

def localRho (A : Pt2→ℝ) (o τ : ℝ) (z : Vec4) :=
  pulseRho (A (angle z)) (localTime o τ z)

def localPhase (o τ σ δ : ℝ) (z : Vec4) :=
  σ*turnPhase (localTime o τ z)+δ

lemma localRho_smooth {A : Pt2→ℝ} (hA : ContDiff ℝ smoothOrder A) (o τ : ℝ) :
    ContDiff ℝ smoothOrder (localRho A o τ) := by
  have ht : ContDiff ℝ smoothOrder (localTime o τ) :=
    ((coordCLM4 1).contDiff.sub contDiff_const).div_const τ
  have h₁ : ContDiff ℝ smoothOrder (fun z=>A (angle z)) := contDiff_liftPt2_4 hA
  have h₂ : ContDiff ℝ smoothOrder amplitudeCut := by simpa [smoothOrder] using amplitudeCut_smooth
  unfold localRho pulseRho
  exact Real.contDiff_arsinh.comp (h₁.mul (h₂.comp ht))

lemma localPhase_smooth (o τ σ δ : ℝ) : ContDiff ℝ smoothOrder (localPhase o τ σ δ) := by
  have ht : ContDiff ℝ smoothOrder (localTime o τ) :=
    ((coordCLM4 1).contDiff.sub contDiff_const).div_const τ
  have h : ContDiff ℝ smoothOrder turnPhase := by simpa [smoothOrder] using turnPhase_smooth
  exact (contDiff_const.mul (h.comp ht)).add contDiff_const

lemma time_at_cut {τ : ℝ} (hτ : τ≠0) (o t : ℝ) (p : Pt2) :
    localTime o τ (cutPoint p (o+τ*t))=t := by
  simp [localTime,cutPoint]
  field_simp [hτ]

lemma angle_at_cut (p : Pt2) (t : ℝ) : angle (cutPoint p t)=p := by
  ext <;> simp [angle,cutPoint]

lemma localRho_at_cut (A : Pt2→ℝ) {τ : ℝ} (hτ : τ≠0) (o t : ℝ) (p : Pt2) :
    localRho A o τ (cutPoint p (o+τ*t))=pulseRho (A p) t := by
  rw [localRho,time_at_cut hτ,angle_at_cut]

lemma localPhase_at_cut {τ : ℝ} (hτ : τ≠0) (o σ δ t : ℝ) (p : Pt2) :
    localPhase o τ σ δ (cutPoint p (o+τ*t))=σ*turnPhase t+δ := by
  rw [localPhase,time_at_cut hτ]

lemma localTime_shift {τ : ℝ} (hτ : τ≠0) (o t u : ℝ) (p : Pt2) :
    localTime o τ (cutPoint p (o+τ*t)+u•basisVec4 1)=t+u/τ := by
  simp [localTime,cutPoint,basisVec4_apply]
  field_simp [hτ]
  ring

lemma angle_time_shift (p : Pt2) (t u : ℝ) :
    angle (cutPoint p t+u•basisVec4 1)=p := by
  ext <;> simp [angle,cutPoint,basisVec4_apply]

lemma localRho_deriv {A : Pt2→ℝ} (hA : ContDiff ℝ smoothOrder A)
    {τ : ℝ} (hτ : τ≠0) (o t : ℝ) (p : Pt2) :
    pderiv4 1 (localRho A o τ) (cutPoint p (o+τ*t))=deriv (pulseRho (A p)) t/τ := by
  have hd := pderiv4_hasDerivAt ((localRho_smooth hA o τ).differentiable
    (by simp [smoothOrder]) (cutPoint p (o+τ*t))) 1
  have h₀ : HasDerivAt (fun u : ℝ=>t+u/τ) (1/τ) 0 :=
    ((hasDerivAt_id (0:ℝ)).div_const τ).const_add t
  have h₁ : HasDerivAt (pulseRho (A p)) (deriv (pulseRho (A p)) t) (t+0/τ) := by
    simpa using ((pulseRho_smooth (A p)).differentiable (by simp) t).hasDerivAt
  have h₂ := h₁.comp (0:ℝ) h₀
  have he : (fun u : ℝ=>localRho A o τ (cutPoint p (o+τ*t)+u•basisVec4 1))=
      pulseRho (A p) ∘ fun u=>t+u/τ := by
    funext u
    rw [localRho,localTime_shift hτ,angle_time_shift]
    rfl
  rw [he] at hd
  have hh := hd.unique h₂
  rw [hh]
  ring

lemma localPhase_deriv {τ : ℝ} (hτ : τ≠0) (o σ δ t : ℝ) (p : Pt2) :
    pderiv4 1 (localPhase o τ σ δ) (cutPoint p (o+τ*t))=
      deriv (fun u=>σ*turnPhase u+δ) t/τ := by
  let f := fun u=>σ*turnPhase u+δ
  have hf : ContDiff ℝ ∞ f := (contDiff_const.mul turnPhase_smooth).add contDiff_const
  have hd := pderiv4_hasDerivAt ((localPhase_smooth o τ σ δ).differentiable
    (by simp [smoothOrder]) (cutPoint p (o+τ*t))) 1
  have h₀ : HasDerivAt (fun u : ℝ=>t+u/τ) (1/τ) 0 :=
    ((hasDerivAt_id (0:ℝ)).div_const τ).const_add t
  have h₁ : HasDerivAt f (deriv f t) (t+0/τ) := by
    simpa using (hf.differentiable (by simp) t).hasDerivAt
  have h₂ := h₁.comp (0:ℝ) h₀
  have he : (fun u : ℝ=>localPhase o τ σ δ (cutPoint p (o+τ*t)+u•basisVec4 1))=
      f ∘ fun u=>t+u/τ := by funext u; rw [localPhase,localTime_shift hτ]; rfl
  rw [he] at hd
  have hh := hd.unique h₂
  change _=deriv f t/τ
  rw [hh]
  ring

lemma velocity_scale (r θ a d c : ℝ) (i j : Fin 2) :
    logarithmicVelocity r θ (c*a) (c*d) i j=c*logarithmicVelocity r θ a d i j := by
  fin_cases i <;> fin_cases j <;> simp [logarithmicVelocity,shapeVelocity,shape] <;> ring

theorem localVelocity_rescale {A : Pt2→ℝ} (hA : ContDiff ℝ smoothOrder A)
    {τ : ℝ} (hτ : τ≠0) (o σ δ t : ℝ) (p : Pt2) (i j : Fin 2) :
    velocity (localRho A o τ) (localPhase o τ σ δ) i j (cutPoint p (o+τ*t))=
      (1/τ)*logarithmicVelocity (pulseRho (A p) t) (σ*turnPhase t+δ)
        (deriv (pulseRho (A p)) t) (deriv (fun u=>σ*turnPhase u+δ) t) i j := by
  rw [velocity,localRho_at_cut _ hτ,localPhase_at_cut hτ,localRho_deriv hA hτ,localPhase_deriv hτ]
  simp only [div_eq_mul_inv,one_mul,mul_comm (deriv (pulseRho (A p)) t),
    mul_comm (deriv (fun u=>σ*turnPhase u+δ) t)]
  exact velocity_scale _ _ _ _ _ _ _

theorem localMemory_rescale {A : Pt2→ℝ} (hA : ContDiff ℝ smoothOrder A)
    {τ : ℝ} (hτ : τ≠0) (o σ δ : ℝ) (p : Pt2) (i j : Fin 2) :
    memory o (o+τ) (velocity (localRho A o τ) (localPhase o τ σ δ) i j) p=
      Real.exp o*expReading τ (fun t=>logarithmicVelocity (pulseRho (A p) t)
        (σ*turnPhase t+δ) (deriv (pulseRho (A p)) t) (deriv (fun u=>σ*turnPhase u+δ) t) i j) := by
  let f := fun u : ℝ=>Real.exp u*velocity (localRho A o τ) (localPhase o τ σ δ) i j (cutPoint p u)
  have h := intervalIntegral.integral_comp_mul_add (a:=(0:ℝ)) (b:=1) (f:=f) hτ o
  simp only [mul_zero,zero_add,mul_one,smul_eq_mul] at h
  rw [add_comm τ o] at h
  have hh := congrArg (fun x : ℝ=>τ*x) h
  simp only [← mul_assoc,mul_inv_cancel₀ hτ,one_mul] at hh
  change (∫ u in o..o+τ,f u)=_
  rw [← hh,← intervalIntegral.integral_const_mul,expReading,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  have hv := localVelocity_rescale hA hτ o σ δ t p i j
  change τ*(Real.exp (τ*t+o)*velocity (localRho A o τ) (localPhase o τ σ δ) i j
    (cutPoint p (τ*t+o)))=_
  rw [add_comm (τ*t) o,hv,Real.exp_add]
  field_simp [hτ]

end TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation
