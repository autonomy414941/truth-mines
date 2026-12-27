module

public import TruthMines.Results.SubextremalKerrHorizonGluing.RotationPulseTime
public import TruthMines.Results.SubextremalKerrHorizonGluing.PathRestriction

/-!
# The scalar part of rotating-pulse work

The phase is independent of angle in the source chart. The strain
term is therefore a smooth coefficient of the single amplitude
differential. Its time integral is the derivative of an explicit
smooth scalar primitive, leaving the antisymmetric memory as the
only non-gradient component.
-/
@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation

open TruthMines.BlackHoleUniqueness Parametric

lemma integral01_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E×ℝ→ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun x=>∫ t in (0:ℝ)..1,F (x,t)) := by
  let Q := paths hF.continuous
  have hQ : ContDiff ℝ ∞ Q := paths_smooth hF
  have h : ContDiff ℝ ∞ (fun r : Path ℝ=>evaluate (F:=ℝ) last (primitive r)) :=
    (evaluate (F:=ℝ) last).contDiff.comp (primitive (Y:=ℝ)).contDiff
  have he : (evaluate (F:=ℝ) last ∘ primitive (Y:=ℝ)) ∘ Q=fun x=>∫ t in (0:ℝ)..1,F (x,t) := by
    funext x
    change (∫ t in (0:ℝ)..1,Q x (time t))=_
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    change F (x,(time t:ℝ))=_
    rw [coe_time ht]
  rw [← he]
  exact h.comp hQ

lemma scalarPrimitive_smooth {F : ℝ→ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun x=>∫ t in (0:ℝ)..x,F t) := by
  have hc : ContDiff ℝ ∞ (fun x : ℝ×ℝ=>F (x.1*x.2)) :=
    hF.comp (contDiff_fst.mul contDiff_snd)
  have h := contDiff_id.mul (integral01_smooth hc)
  have he (x : ℝ) : x*(∫ t in (0:ℝ)..1,F (x*t))=∫ t in (0:ℝ)..x,F t := by
    by_cases hx : x=0
    · simp [hx]
    · have hsub := intervalIntegral.integral_comp_mul_left (a:=(0:ℝ)) (b:=1) F hx
      simp only [mul_zero,mul_one,smul_eq_mul] at hsub
      rw [hsub,← mul_assoc,mul_inv_cancel₀ hx,one_mul]
  convert h using 1
  funext x
  exact (he x).symm

def strainCoeff (x t : ℝ) :=
  pderivX (fun q=>pulseRho q.1 q.2) (x,t)*deriv (pulseRho x) t

lemma pulseProfile_smooth : ContDiff ℝ smoothOrder (fun q : ℝ×ℝ=>pulseRho q.1 q.2) :=
  Real.contDiff_arsinh.comp (contDiff_fst.mul (amplitudeCut_smooth.comp contDiff_snd))

lemma strainCoeff_smooth : ContDiff ℝ ∞ (fun q : ℝ×ℝ=>strainCoeff q.1 q.2) := by
  have h₁ := contDiff_smooth_pderivX pulseProfile_smooth
  have h₂ := contDiff_smooth_pderivY pulseProfile_smooth
  have he : (fun q : ℝ×ℝ=>strainCoeff q.1 q.2)=
      fun q=>pderivX (fun q=>pulseRho q.1 q.2) q*pderivY (fun q=>pulseRho q.1 q.2) q := by
    funext q
    unfold strainCoeff
    rw [← (hasDerivAt_pderivY (x:=q.1) (y:=q.2)
      (pulseProfile_smooth.differentiable (by simp [smoothOrder]) q)).deriv]
  rw [he]
  exact h₁.mul h₂

def strainReading (τ x : ℝ) := ∫ t in (0:ℝ)..1,Real.exp (τ*t)*strainCoeff x t

lemma strainReading_smooth (τ : ℝ) : ContDiff ℝ ∞ (strainReading τ) := by
  have h : ContDiff ℝ ∞ (fun q : ℝ×ℝ=>Real.exp (τ*q.2)) := by fun_prop
  exact integral01_smooth (h.mul strainCoeff_smooth)

def strainPotential (τ x : ℝ) := ∫ u in (0:ℝ)..x,strainReading τ u

lemma strainPotential_smooth (τ : ℝ) : ContDiff ℝ ∞ (strainPotential τ) :=
  scalarPrimitive_smooth (strainReading_smooth τ)

lemma strainPotential_deriv (τ x : ℝ) : HasDerivAt (strainPotential τ) (strainReading τ x) x := by
  have h := (strainReading_smooth τ).continuous
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _) (h.stronglyMeasurableAtFilter _ _) h.continuousAt

lemma amplitude_pderivX {A : Pt2→ℝ} (hA : ContDiff ℝ smoothOrder A) (t : ℝ) (p : Pt2) :
    pderivX (fun q=>pulseRho (A q) t) p=
      pderivX (fun q=>pulseRho q.1 q.2) (A p,t)*pderivX A p := by
  have h := hasDerivAt_pderivX (x:=A p) (y:=t)
    (pulseProfile_smooth.differentiable (by simp [smoothOrder]) (A p,t))
  have h' := hasDerivAt_pderivX (x:=p.1) (y:=p.2) (hA.differentiable (by simp [smoothOrder]) p)
  have h₀ : DifferentiableAt ℝ (fun q=>pulseRho (A q) t) p :=
    h.differentiableAt.comp p (hA.differentiable (by simp [smoothOrder]) p)
  have hd := h.comp p.1 h'
  exact (hasDerivAt_pderivX h₀).unique hd

lemma amplitude_pderivY {A : Pt2→ℝ} (hA : ContDiff ℝ smoothOrder A) (t : ℝ) (p : Pt2) :
    pderivY (fun q=>pulseRho (A q) t) p=
      pderivX (fun q=>pulseRho q.1 q.2) (A p,t)*pderivY A p := by
  have h := hasDerivAt_pderivX (x:=A p) (y:=t)
    (pulseProfile_smooth.differentiable (by simp [smoothOrder]) (A p,t))
  have h' := hasDerivAt_pderivY (x:=p.1) (y:=p.2) (hA.differentiable (by simp [smoothOrder]) p)
  have h₀ : DifferentiableAt ℝ (fun q=>pulseRho (A q) t) p :=
    h.differentiableAt.comp p (hA.differentiable (by simp [smoothOrder]) p)
  have hd := h.comp p.2 h'
  exact (hasDerivAt_pderivY h₀).unique hd

lemma strain_angle_x {A : Pt2→ℝ} (hA : ContDiff ℝ smoothOrder A)
    {τ : ℝ} (hτ : τ≠0) (o σ δ t : ℝ) (p : Pt2) :
    angularWork (localRho A o τ) (localPhase o τ σ δ) 2 (cutPoint p (o+τ*t))=
      strainCoeff (A p) t/τ*pderivX A p := by
  have hr := (localRho_smooth hA o τ).differentiable (by simp [smoothOrder]) (cutPoint p (o+τ*t))
  have hc := (localPhase_smooth o τ σ δ).differentiable (by simp [smoothOrder]) (cutPoint p (o+τ*t))
  unfold angularWork
  rw [← cutPoint_pderivX p _ hr,← cutPoint_pderivX p _ hc]
  simp_rw [localRho_at_cut _ hτ,localPhase_at_cut hτ]
  rw [amplitude_pderivX hA,localRho_deriv hA hτ,pderivX_const]
  unfold strainCoeff
  ring

lemma strain_angle_y {A : Pt2→ℝ} (hA : ContDiff ℝ smoothOrder A)
    {τ : ℝ} (hτ : τ≠0) (o σ δ t : ℝ) (p : Pt2) :
    angularWork (localRho A o τ) (localPhase o τ σ δ) 3 (cutPoint p (o+τ*t))=
      strainCoeff (A p) t/τ*pderivY A p := by
  have hr := (localRho_smooth hA o τ).differentiable (by simp [smoothOrder]) (cutPoint p (o+τ*t))
  have hc := (localPhase_smooth o τ σ δ).differentiable (by simp [smoothOrder]) (cutPoint p (o+τ*t))
  unfold angularWork
  rw [← cutPoint_pderivY p _ hr,← cutPoint_pderivY p _ hc]
  simp_rw [localRho_at_cut _ hτ,localPhase_at_cut hτ]
  rw [amplitude_pderivY hA,localRho_deriv hA hτ,pderivY_const]
  unfold strainCoeff
  ring

lemma strainPotential_angle_x {A : Pt2→ℝ} (hA : ContDiff ℝ smoothOrder A) (τ : ℝ) (p : Pt2) :
    pderivX (fun q=>strainPotential τ (A q)) p=strainReading τ (A p)*pderivX A p :=
  (hasDerivAt_pderivX ((strainPotential_deriv τ (A p)).differentiableAt.comp p
    (hA.differentiable (by simp [smoothOrder]) p))).unique
      ((strainPotential_deriv τ (A p)).comp p.1
        (hasDerivAt_pderivX (hA.differentiable (by simp [smoothOrder]) p)))

lemma strainPotential_angle_y {A : Pt2→ℝ} (hA : ContDiff ℝ smoothOrder A) (τ : ℝ) (p : Pt2) :
    pderivY (fun q=>strainPotential τ (A q)) p=strainReading τ (A p)*pderivY A p :=
  (hasDerivAt_pderivY ((strainPotential_deriv τ (A p)).differentiableAt.comp p
    (hA.differentiable (by simp [smoothOrder]) p))).unique
      ((strainPotential_deriv τ (A p)).comp p.2
        (hasDerivAt_pderivY (hA.differentiable (by simp [smoothOrder]) p)))

theorem strainMemory_exact {A : Pt2→ℝ} (hA : ContDiff ℝ smoothOrder A)
    {τ : ℝ} (hτ : τ≠0) (o σ δ : ℝ) (p : Pt2) (i : Fin 4) (hi : i=2 ∨ i=3) :
    memory o (o+τ) (angularWork (localRho A o τ) (localPhase o τ σ δ) i) p=
      Real.exp o*(if i=2 then pderivX (fun q=>strainPotential τ (A q)) p
        else pderivY (fun q=>strainPotential τ (A q)) p) := by
  let f := fun u : ℝ=>Real.exp u*angularWork (localRho A o τ) (localPhase o τ σ δ) i (cutPoint p u)
  have h := intervalIntegral.integral_comp_mul_add (a:=(0:ℝ)) (b:=1) (f:=f) hτ o
  simp only [mul_zero,zero_add,mul_one,smul_eq_mul] at h
  rw [add_comm τ o] at h
  have hh := congrArg (fun x : ℝ=>τ*x) h
  simp only [← mul_assoc,mul_inv_cancel₀ hτ,one_mul] at hh
  change (∫ u in o..o+τ,f u)=_
  rw [← hh,← intervalIntegral.integral_const_mul]
  rcases hi with rfl|rfl
  · simp only [↓reduceIte,strainPotential_angle_x hA]
    rw [strainReading,← intervalIntegral.integral_mul_const,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [f]
    rw [add_comm (τ*t) o,strain_angle_x hA hτ,Real.exp_add]
    field_simp [hτ]
  · simp only [show (3:Fin 4)≠2 by decide,↓reduceIte,strainPotential_angle_y hA]
    rw [strainReading,← intervalIntegral.integral_mul_const,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [f]
    rw [add_comm (τ*t) o,strain_angle_y hA hτ,Real.exp_add]
    field_simp [hτ]

end TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation
