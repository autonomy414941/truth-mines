module

public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrPulseRadius

/-!
# Exact nonlinear seed for the vacuum transport hierarchy

The angular metric includes the true solved optical radius. The
physical Raychaudhuri constraint and the positivity hypotheses hold
for all sufficiently small Sobolev controls, before imposing any
transverse endpoint equations.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff TruthMines.SubextremalKerrHorizonGluing.Correction

namespace TruthMines.SubextremalKerrHorizonGluing.Correction

open Superposition TruthMines.BlackHoleUniqueness Collar Pulse Optics

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (b : ℝ) (hb : |b|<1) (s : ℕ) (c : Bool)
variable (R : X →L[ℝ] Potentials (s+8))

def pulseMetric (x : Correction.State X s) (i : Fin 3) (z : Vec4) :=
  (pulseRadius b hb s c R x z 0)^2*pulseAngular b hb s c R x i z

lemma rawArea_lower :
    Lower (Collar.center c) (area
      (fun x : Correction.State X s=>rawAngular b hb s c R x 0)
      (fun x=>rawAngular b hb s c R x 1) (fun x=>rawAngular b hb s c R x 2)) := by
  have h₁ := rawAngular_rep (X:=X) b hb s c R 0
  have h₂ := rawAngular_rep (X:=X) b hb s c R 1
  have h₃ := rawAngular_rep (X:=X) b hb s c R 2
  obtain ⟨d,hd,hm⟩ := referenceDet_margin b c
  apply ((h₁.mul h₃).sub h₂.squared).lower_of_base (by norm_num [Collar.center]) hd
  intro z hz
  exact (hm z hz).trans_eq (rawArea_zero (X:=X) b hb s c R z).symm

lemma pulseAngular_det :
    ∀ᶠ x : Correction.State X s in 𝓝 0,
      ∀ z∈cylH4 (1/2) (3/2),
        pulseAngular b hb s c R x 0 z*pulseAngular b hb s c R x 2 z-
          (pulseAngular b hb s c R x 1 z)^2=referenceDet b z := by
  filter_upwards [near_iff.mp (rawArea_lower (X:=X) b hb s c R).pos] with x hp
  intro z hz
  have hp' : 0<rawAngular b hb s c R x 0 z*rawAngular b hb s c R x 2 z-
      (rawAngular b hb s c R x 1 z)^2 := by
    simpa only [area,rawAngular_proj] using hp _ (Patch.project (P:=Collar.center c) hz)
  exact normalizeAngular_det (unitKerrHorDet_pos b (angle z)) hp'

lemma pulseAngular_det_deriv :
    ∀ᶠ x : Correction.State X s in 𝓝 0,
      ∀ z∈cylH4 (1/2) (3/2),
        pulseAngular b hb s c R x 2 z*pderiv4 1 (pulseAngular b hb s c R x 0) z+
        pulseAngular b hb s c R x 0 z*pderiv4 1 (pulseAngular b hb s c R x 2) z-
        2*pulseAngular b hb s c R x 1 z*pderiv4 1 (pulseAngular b hb s c R x 1) z=0 := by
  have hh := pulseCoeff (X:=X) b hb s c R
  filter_upwards [pulseAngular_det (X:=X) b hb s c R,
    hh.xx.smooth (k:=1) (by omega),hh.xy.smooth (k:=1) (by omega),
    hh.yy.smooth (k:=1) (by omega)] with x he h₁ h₂ h₃
  intro z hz
  let l := pulseAngular b hb s c R x 0
  let m := pulseAngular b hb s c R x 1
  let n := pulseAngular b hb s c R x 2
  have hl : DifferentiableAt ℝ l z := by
    have hu : ContDiffOn ℝ 1 l (cylH4 (1/2) (3/2)) := by
      simpa [pulseAngular_proj,Collar.center,l] using h₁
    exact (hu.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz)).differentiableAt (by simp)
  have hm : DifferentiableAt ℝ m z := by
    have hu : ContDiffOn ℝ 1 m (cylH4 (1/2) (3/2)) := by
      simpa [pulseAngular_proj,Collar.center,m] using h₂
    exact (hu.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz)).differentiableAt (by simp)
  have hn : DifferentiableAt ℝ n z := by
    have hu : ContDiffOn ℝ 1 n (cylH4 (1/2) (3/2)) := by
      simpa [pulseAngular_proj,Collar.center,n] using h₃
    exact (hu.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz)).differentiableAt (by simp)
  have he' : (fun v=>l v*n v-m v*m v)=ᶠ[𝓝 z] liftPt2_4 (unitKerrHorDet b) := by
    filter_upwards [(isOpen_cylH4 _ _).mem_nhds hz] with v hv
    simpa only [pow_two,l,m,n,referenceDet,liftPt2_4,angle] using he v hv
  have h := pderiv4_eq_of_eventuallyEq he' 1
  rw [pderiv4_one_liftPt2_4,pderiv4_sub (hl.fun_mul hn) (hm.fun_mul hm),
    pderiv4_mul hl hn,pderiv4_mul hm hm] at h
  change n z*pderiv4 1 l z+l z*pderiv4 1 n z-2*m z*pderiv4 1 m z=0
  linear_combination h

lemma pulseMetric_rep (i : Fin 3) :
    Rep (Collar.center c) (s+1) (fun (x : Correction.State X s) z=>pulseMetric b hb s c R x i z) := by
  have hr := ((pulseRadius_rep (X:=X) b hb s c R) 0).squared
  have h := pulseCoeff (X:=X) b hb s c R
  fin_cases i
  · exact hr.mul h.xx
  · exact hr.mul h.xy
  · exact hr.mul h.yy

theorem pulseMetric_seed :
    Seed (Collar.center c) (s+1)
      (pulseLapse b hb s c : Correction.State X s→Vec4→ℝ)
      (fun x=>pulseMetric b hb s c R x 0)
      (fun x=>pulseMetric b hb s c R x 1)
      (fun x=>pulseMetric b hb s c R x 2) := by
  have hr := pulseRadius_lower (X:=X) b hb s c R
  have h := pulseAngular_seed (X:=X) b hb s c R
  refine ⟨h.lapse,Order.of_rep (pulseMetric_rep b hb s c R 0) le_rfl (by omega),
    Order.of_rep (pulseMetric_rep b hb s c R 1) le_rfl (by omega),
    Order.of_rep (pulseMetric_rep b hb s c R 2) le_rfl (by omega),h.pos,hr.sq.mul h.elliptic,?_⟩
  apply ((hr.sq.sq).mul h.det).congr
  exact Eventually.of_forall fun q=>by
    simp only [area,pulseMetric]
    ring

/-- The actual curvature equation for the controlled metric, not an
extra condition on an unspecified experimental family. -/
theorem pulseMetric_ray :
    ∀ᶠ x : Correction.State X s in 𝓝 0,
      ∀ z∈cylH4 (1/2) (3/2),z 0=0 →
      ricci4 (jetDoubleNullMetric4 (stage0JetData4 (pulseLapse b hb s c x)
        (pulseMetric b hb s c R x 0) (pulseMetric b hb s c R x 1)
        (pulseMetric b hb s c R x 2))) z 1 1=0 := by
  have h := pulseCoeff (X:=X) b hb s c R
  filter_upwards [pulseRadius_solution (X:=X) b hb s c R,
    near_iff.mp (pulseRadius_lower (X:=X) b hb s c R).pos,
    h.lapse.smooth (k:=2) (by omega),h.xx.smooth (k:=2) (by omega),
    h.xy.smooth (k:=2) (by omega),h.yy.smooth (k:=2) (by omega),
    near_iff.mp h.pos.pos,near_iff.mp h.elliptic.pos,near_iff.mp h.det.pos,
    pulseAngular_det_deriv (X:=X) b hb s c R] with x hy hY hΩ h₁ h₂ h₃ hΩp hLp hdet hdv
  have hΩ' : ContDiffOn ℝ 2 (pulseLapse b hb s c x) (cylH4 (1/2) (3/2)) := by
    simpa [pulseLapse_proj,Collar.center] using hΩ
  have hl : ContDiffOn ℝ 2 (pulseAngular b hb s c R x 0) (cylH4 (1/2) (3/2)) := by
    simpa [pulseAngular_proj,Collar.center] using h₁
  have hm : ContDiffOn ℝ 2 (pulseAngular b hb s c R x 1) (cylH4 (1/2) (3/2)) := by
    simpa [pulseAngular_proj,Collar.center] using h₂
  have hn : ContDiffOn ℝ 2 (pulseAngular b hb s c R x 2) (cylH4 (1/2) (3/2)) := by
    simpa [pulseAngular_proj,Collar.center] using h₃
  have hpΩ (z : Vec4) (hz : z∈cylH4 (1/2) (3/2)) : 0<pulseLapse b hb s c x z := by
    simpa only [pulseLapse_proj] using hΩp _ (Patch.project (P:=Collar.center c) hz)
  have hpY (z : Vec4) (hz : z∈cylH4 (1/2) (3/2)) : 0<pulseRadius b hb s c R x z 0 := by
    rw [← hy.projected z]
    exact hY _ (Patch.project (P:=Collar.center c) hz)
  have hpL (z : Vec4) (hz : z∈cylH4 (1/2) (3/2)) : 0<pulseAngular b hb s c R x 0 z := by
    simpa only [pulseAngular_proj] using hLp _ (Patch.project (P:=Collar.center c) hz)
  have hpD (z : Vec4) (hz : z∈cylH4 (1/2) (3/2)) :
      0<pulseAngular b hb s c R x 0 z*pulseAngular b hb s c R x 2 z-(pulseAngular b hb s c R x 1 z)^2 := by
    simpa only [area,pulseAngular_proj] using hdet _ (Patch.project (P:=Collar.center c) hz)
  intro z hz hz0
  exact hy.ray (by omega) hΩ' hl hm hn hpΩ hpY hpL hpD (fun w hw _=>hdv w hw) hz hz0

end TruthMines.SubextremalKerrHorizonGluing.Correction
