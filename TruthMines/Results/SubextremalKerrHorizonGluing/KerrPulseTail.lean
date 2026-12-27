module

public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrReferenceFlow

/-!
# The true shear-free terminal Kerr collar

The pulses have strict compact support. The backward area solution
is thus exactly stationary throughout the terminal interval, not
merely up to first order in a perturbation parameter.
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

lemma pulseAngular_off (x : Correction.State X s) (i : Fin 3) {z : Vec4}
    (hz : (1/16:ℝ) < |z 1-1|) :
    pulseAngular b hb s c R x i z=referenceComponent b i (angle z) := by
  have he (j : Fin 3) : rawAngular b hb s c R x j z=rawAngular b hb s c R 0 j z := by
    rw [rawAngular_zero]
    simp only [rawAngular,(Waveform.first _).off _ hz,(Waveform.second _).off _ hz,
      (Waveform.reference _).off _ hz,zero_mul,add_zero]
  unfold pulseAngular
  rw [he 0,he 1,he 2]
  exact pulseAngular_zero b hb s c R i z

lemma pulseLapse_off (x : Correction.State X s) {z : Vec4}
    (hz : (1/16:ℝ) < |z 1-1|) :
    pulseLapse b hb s c x z=kerrExpWeight b (1/2) z := by
  rw [← pulseLapse_zero (X:=X) b hb s c z]
  simp only [pulseLapse,(Waveform.first _).off _ hz,mul_zero,zero_mul,add_zero]

private lemma right_off {z : Vec4} (hz : z∈cylH4 (9/8) (3/2)) :
    (1/16:ℝ) < |z 1-1| := by
  have h := hz.1.1
  exact lt_of_lt_of_le (by linarith : (1/16:ℝ)<z 1-1) (le_abs_self _)

private lemma right_subset : cylH4 (9/8) (3/2)⊆strip := by
  intro z hz
  exact ⟨⟨lt_trans (by norm_num) hz.1.1,hz.1.2⟩,hz.2⟩

lemma pulseAngular_right_deriv (x : Correction.State X s) (i : Fin 3) {z : Vec4}
    (hz : z∈cylH4 (9/8) (3/2)) :
    pderiv4 1 (pulseAngular b hb s c R x i) z=0 := by
  have he : pulseAngular b hb s c R x i=ᶠ[𝓝 z] liftPt2_4 (referenceComponent b i) := by
    filter_upwards [(isOpen_cylH4 _ _).mem_nhds hz] with q hq
    exact pulseAngular_off b hb s c R x i (right_off hq)
  rw [pderiv4_eq_of_eventuallyEq he,pderiv4_one_liftPt2_4]

theorem pulseRadius_right :
    ∀ᶠ x : Correction.State X s in 𝓝 0,∀ z∈cylH4 (9/8) (3/2),
      pulseRadius b hb s c R x z=![1,0] := by
  have h := pulseCoeff (X:=X) b hb s c R
  filter_upwards [pulseRadius_solution (X:=X) b hb s c R,
    h.lapse.smooth (k:=1) (by omega),h.xx.smooth (k:=1) (by omega),
    h.xy.smooth (k:=1) (by omega),h.yy.smooth (k:=1) (by omega),
    near_iff.mp h.pos.pos,near_iff.mp h.det.pos] with x hy hΩ h₁ h₂ h₃ hΩp hdet
  have hΩ' : ContDiffOn ℝ ((1:ℕ):WithTop ℕ∞) (pulseLapse b hb s c x) strip := by
    simpa only [pulseLapse_proj,Collar.center] using hΩ
  have hl : ContDiffOn ℝ ((1:ℕ):WithTop ℕ∞) (pulseAngular b hb s c R x 0) strip := by
    simpa only [pulseAngular_proj,Collar.center] using h₁
  have hm : ContDiffOn ℝ ((1:ℕ):WithTop ℕ∞) (pulseAngular b hb s c R x 1) strip := by
    simpa only [pulseAngular_proj,Collar.center] using h₂
  have hn : ContDiffOn ℝ ((1:ℕ):WithTop ℕ∞) (pulseAngular b hb s c R x 2) strip := by
    simpa only [pulseAngular_proj,Collar.center] using h₃
  have hpΩ (z : Vec4) (hz : z∈strip) : 0<pulseLapse b hb s c x z := by
    simpa only [pulseLapse_proj] using hΩp _ (Patch.project (P:=Collar.center c) hz)
  have hpD (z : Vec4) (hz : z∈strip) :
      0<pulseAngular b hb s c R x 0 z*pulseAngular b hb s c R x 2 z-(pulseAngular b hb s c R x 1 z)^2 := by
    simpa only [area,pulseAngular_proj] using hdet _ (Patch.project (P:=Collar.center c) hz)
  have hA := ((radiusMatrix_reg (r:=0) hΩ' hl hm hn hpΩ hpD).continuousOn).mono right_subset
  intro z hz
  apply hy.stationary (by omega) (by norm_num : (5/4:ℝ)∈Ioo (9/8) (3/2))
    right_subset hA ?_ 1 (fun _ _ _ _=>rfl) hz
  intro w hw _
  simp [shearCoefficient,sphereMetricVShearSq4,pulseAngular_right_deriv b hb s c R x _ hw]

theorem pulseFlow_right {B : Correction.State X s→VacuumJetInitialData4}
    (h : Incoming s c B) {a : ℝ} (ha : a∈Ioo (1/2:ℝ) (3/2)) (hs : 24≤s+1) :
    ∀ᶠ x in 𝓝 0,∀ z∈cylH4 (9/8) (3/2),
      let J := pulseFlow b hb s c R B a x
      J.Ω₀ z=(unitKerrVacJet b hb c).Ω₀ z ∧
      J.g22 z=(unitKerrVacJet b hb c).g22 z ∧
      J.g23 z=(unitKerrVacJet b hb c).g23 z ∧
      J.g33 z=(unitKerrVacJet b hb c).g33 z := by
  filter_upwards [(pulseFlow_spec b hb s c R h ha 3 le_rfl hs).2,
    pulseRadius_right (X:=X) b hb s c R] with x hx hy z hz
  have hz' : projH4 z∈cylH4 (9/8) (3/2) := projH4_mem_cylH4.mpr hz
  obtain ⟨h0,h1,h2,h3⟩ := hx.seed z
  obtain ⟨g1,g2,g3⟩ := unitKerrVacJet_g_eq b hb c z
  simp only [pulseInitial,pulseLapse_off b hb s c x (right_off hz'),kerrExpWeight_projH4] at h0
  simp only [pulseInitial,pulseMetric,hy _ hz',pulseAngular_off b hb s c R x _ (right_off hz'),
    referenceComponent,angle,projH4_two,projH4_three] at h1 h2 h3
  exact ⟨h0.trans (unitKerrVacJet_Ω₀_eq b hb c z).symm,by simpa [g1] using h1,
    by simpa [g2] using h2,by simpa [g3] using h3⟩

end TruthMines.SubextremalKerrHorizonGluing.Correction
