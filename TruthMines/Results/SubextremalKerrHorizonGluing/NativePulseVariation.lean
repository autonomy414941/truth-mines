module
public import TruthMines.Results.SubextremalKerrHorizonGluing.NativeHistory
public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrShiftSupport
public import TruthMines.Results.SubextremalKerrHorizonGluing.TerminalSlopes

/-! Optical first variations and the true native vacuum experiments. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction.EntranceSetup

open Superposition Collar OpticalFields Optics Polarization Rotation AreaJunction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : ℝ} {hb : |b|<1} {s : ℕ} {R : X→L[ℝ] Potentials (s+8)}
    {a : State X s→ℝ} {M₁ a₁ r₁ vK μ : ℝ}
variable (E : EntranceSetup (X:=X) b hb s R a M₁ a₁ r₁ vK)
variable (D : RayFields.Connectors E.native.rays E.tail (s+1) μ E.σ)
variable (C : CentralControl (E.leftHistory D) (E.rightHistory D) s E.σ)

variable (hM : 0≤M₁) (ha₁ : |a₁|≤M₁) (hr₁ : kerrOuterHorizonRadius M₁ a₁<r₁)
    (hμ : 0<μ) (ha : ContDiff ℝ ∞ a) (ha0 : a 0=0) (hs : 24≤s+1)

include hM ha₁ hr₁ hμ ha ha0 hs

theorem nativeHistory_optics :
    ∀ᶠ x in 𝓝 0,∀ c,∀ z∈strip,
      (E.nativeHistory D C x c).Ω₀ z=pulseLapse b hb s c x z ∧
      ∀ i,metricOf (E.nativeHistory D C x c) i z=pulseMetric b hb s c R x i z := by
  filter_upwards [(E.affineHistory_spec D C hM ha₁ hr₁ hμ ha ha0 (k:=3) le_rfl hs).2,
    eventually_all.mpr (fun c=>affineRadius_native b hb s c R),
    eventually_all.mpr (fun c=>pulseMetric_proj (X:=X) b hb s c R)] with x hx hRad hProj c z hz
  let κ:=unitKerrKappa b
  let f:=killingTime κ
  let w:=generatorChange f z
  let A:=E.affineHistory D C x c
  have he:=(hx.1 c).optical_same ((affineOptical_pair b hb s R).geo c) w
  have hL : A.Ω₀ w=affineLapse b hb s c x w := he.1
  have hD : deriv f (z 1)=κ*f (z 1):=(hasDerivAt_killingTime κ (z 1)).deriv
  have hz' : projH4 z∈strip := projH4_mem_cylH4.mpr hz
  have hR := congrFun (hRad c (projH4 z) hz') 0
  change affineRadius b hb s c R x (generatorChange f (projH4 z)) 0=pulseRadius b hb s c R x (projH4 z) 0 at hR
  have hG (i : Fin 3) : (affineOptical b hb s R c).G i x w=pulseMetric b hb s c R x i z := by
    change affineMetric b hb s c R x i (projH4 w)=_
    rw [←hProj c i z,show projH4 w=generatorChange f (projH4 z) by simp [w,generatorChange_proj]]
    unfold affineMetric pulseMetric
    rw [hR,affineAngular_native]
  refine ⟨?_,fun i=>?_⟩
  · change Real.sqrt (deriv f (z 1))*A.Ω₀ w=pulseLapse b hb s c x z
    rw [hD,hL]
    exact affineLapse_native b hb s c x z
  · have e := (congrFun he.2 i).trans (hG i)
    fin_cases i <;> exact e

theorem native_experiment (w : State X s) (c : Bool) :
    Experiment (shots (E.nativeHistory D C) w c) (unitKerrVacJet b hb c) := by
  have h := E.nativeHistory_spec D C hM ha₁ hr₁ hμ ha ha0 (k:=3) le_rfl hs
  exact (h.1 c).experiment (by omega) (h.2.mono fun _ hx=>hx.1 c) le_rfl
    (E.nativeHistory_base D C hM ha₁ hr₁ hμ ha ha0 hs c) w

theorem native_metric_deriv (w : State X s) (c : Bool) (i : Fin 3) {z : Vec4} (hz : z∈strip) :
    HasDerivAt (fun t : ℝ=>metricOf (E.nativeHistory D C (t•w) c) i z)
      (angularDirection b hb s c R w i z) 0 := by
  apply (pulseMetric_deriv b hb s c R (by omega) w i hz).congr_of_eventuallyEq
  filter_upwards [(Collar.along w).eventually (E.nativeHistory_optics D C hM ha₁ hr₁ hμ ha ha0 hs)] with t ht
  exact (ht c z hz).2 i

theorem native_lapse_deriv (w : State X s) (c : Bool) {z : Vec4} (hz : z∈strip) :
    HasDerivAt (fun t : ℝ=>(E.nativeHistory D C (t•w) c).Ω₀ z)
      (Real.exp (unitKerrKappa b/2*(z 1-1))*
        ((1/2:ℝ)*Waveform.first (unitKerrKappa b) (z 1-1)*lapseAngular b hb s c w (angle z))) 0 := by
  apply (pulseLapse_deriv b hb s c w z).congr_of_eventuallyEq
  filter_upwards [(Collar.along w).eventually (E.nativeHistory_optics D C hM ha₁ hr₁ hμ ha ha0 hs)] with t ht
  exact (ht c z hz).1

theorem native_metric_variation (w : State X s) (c : Bool) (i : Fin 3) {z : Vec4} (hz : z∈strip) :
    variation (fun t=>metricOf (shots (E.nativeHistory D C) w c t) i) z=
      angularDirection b hb s c R w i z := by
  have e:=E.native_experiment D C hM ha₁ hr₁ hμ ha ha0 hs w c
  have h : SmoothStrip (fun t=>metricOf (shots (E.nativeHistory D C) w c t) i) := by
    fin_cases i
    · exact e.g22
    · exact e.g23
    · exact e.g33
  exact (variation_spec ((h z hz).differentiableAt (by norm_num))).unique
    (E.native_metric_deriv D C hM ha₁ hr₁ hμ ha ha0 hs w c i hz)

theorem native_lapse_variation (w : State X s) (c : Bool) {z : Vec4} (hz : z∈strip) :
    variation (fun t=>(shots (E.nativeHistory D C) w c t).Ω₀) z=
      Real.exp (unitKerrKappa b/2*(z 1-1))*
        ((1/2:ℝ)*Waveform.first (unitKerrKappa b) (z 1-1)*lapseAngular b hb s c w (angle z)) := by
  have e:=E.native_experiment D C hM ha₁ hr₁ hμ ha ha0 hs w c
  exact (variation_spec ((e.lapse z hz).differentiableAt (by norm_num))).unique
    (E.native_lapse_deriv D C hM ha₁ hr₁ hμ ha ha0 hs w c hz)

end TruthMines.SubextremalKerrHorizonGluing.Correction.EntranceSetup
