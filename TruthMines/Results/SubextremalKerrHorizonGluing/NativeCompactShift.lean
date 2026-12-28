module

public import TruthMines.Results.SubextremalKerrHorizonGluing.NativeHistory
public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrShiftSupport
public import TruthMines.Results.SubextremalKerrHorizonGluing.TerminalSlopes

/-!
# Localizing the torsion response
-/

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

/-! ## Optical first variations and the true native vacuum experiments -/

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

/-! ## Compact torsion response for the true pulse family, with its fixed terminal shift -/

theorem native_compactSeed (w : State X s) (c : Bool) :
    CompactSeedVariation (shots (E.nativeHistory D C) w c) := by
  let F:=shots (E.nativeHistory D C) w c
  have hx {z : Vec4} (hz : z∈strip) :
      variation (fun t=>(F t).g22) z=angularDirection b hb s c R w 0 z :=
    E.native_metric_variation D C hM ha₁ hr₁ hμ ha ha0 hs w c 0 hz
  have hy {z : Vec4} (hz : z∈strip) :
      variation (fun t=>(F t).g23) z=angularDirection b hb s c R w 1 z :=
    E.native_metric_variation D C hM ha₁ hr₁ hμ ha ha0 hs w c 1 hz
  have hn {z : Vec4} (hz : z∈strip) :
      variation (fun t=>(F t).g33) z=angularDirection b hb s c R w 2 z :=
    E.native_metric_variation D C hM ha₁ hr₁ hμ ha ha0 hs w c 2 hz
  constructor
  · intro z hz
    obtain ⟨_,e1,e2,e3,_⟩ := (E.native_experiment D C hM ha₁ hr₁ hμ ha ha0 hs w c).initial z hz
    obtain ⟨f1,f2,f3⟩ := unitKerrVacJet_g_eq b hb c z
    change (F 0).g33 z*variation (fun t=>(F t).g22) z+
      (F 0).g22 z*variation (fun t=>(F t).g33) z-
      2*(F 0).g23 z*variation (fun t=>(F t).g23) z=0
    rw [hx hz,hy hz,hn hz,e1,e2,e3,f1,f2,f3]
    simpa [rawAngular_zero,referenceComponent,angle] using angularDirection_trace b hb s c R w hz
  · intro z hz hq
    change variation (fun t=>(F t).Ω₀) z=0 ∧ variation (fun t=>(F t).g22) z=0 ∧
      variation (fun t=>(F t).g23) z=0 ∧ variation (fun t=>(F t).g33) z=0
    rw [hx hz,hy hz,hn hz,angularDirection_off b hb s c R w _ _ hq,
      angularDirection_off b hb s c R w _ _ hq,angularDirection_off b hb s c R w _ _ hq]
    have he:=E.native_lapse_variation D C hM ha₁ hr₁ hμ ha ha0 hs w c hz
    change variation (fun t=>(F t).Ω₀) z=_ at he
    rw [he,(Waveform.first _).off _ hq]
    simp

theorem native_terminal_shift :
    ∀ᶠ x in 𝓝 0,∀ c,∀ p : Pt2,normSq2 p<4→
      (E.nativeHistory D C x c).b12 (rayPt p (5/4))=
        affineTerminal b*(unitKerrVacJet b hb c).b12 (rayPt p 1) ∧
      (E.nativeHistory D C x c).b13 (rayPt p (5/4))=
        affineTerminal b*(unitKerrVacJet b hb c).b13 (rayPt p 1) := by
  filter_upwards [E.affine_backward_shift D C hM ha₁ hr₁ hμ ha ha0 (k:=3) le_rfl hs,
    (backwardAffine_spec b hb s R (r:=3) le_rfl hs).2] with x hx hB c p hp
  let κ:=unitKerrKappa b
  let f:=killingTime κ
  let z:=rayPt p (5/4)
  let v:=rayPt p (affineTerminal b)
  have hv : v∈(affinePatch b c).face := by
    exact ⟨⟨affineTerminal_mem b hb c,by simpa [v,rayPt,normSq2] using hp⟩,by simp [v,rayPt]⟩
  have hMap : generatorChange f z=v := by ext i;fin_cases i <;> simp [z,v,rayPt,generatorChange,affineTerminal,κ,f]
  have hDer : deriv f (z 1)=κ*affineTerminal b := by
    rw [(hasDerivAt_killingTime κ _).deriv]
    simp [z,rayPt,affineTerminal,κ]
  obtain ⟨g1,g2⟩:=hx c v hv.1
  obtain ⟨e1,e2,_⟩:=(hB.1 c).start v hv (by simp [v,rayPt])
  change (backwardAffine b hb s R x c).b12 v=κ⁻¹*(unitKerrVacJet b hb c).b12 (rayPt (angle v) 1) at e1
  change (backwardAffine b hb s R x c).b13 v=κ⁻¹*(unitKerrVacJet b hb c).b13 (rayPt (angle v) 1) at e2
  have hangle : angle v=p := by ext <;> simp [v,rayPt,angle]
  rw [hangle] at e1 e2
  change deriv f (z 1)*(E.affineHistory D C x c).b12 (generatorChange f z)=_ ∧
    deriv f (z 1)*(E.affineHistory D C x c).b13 (generatorChange f z)=_
  rw [hMap,hDer,g1,g2,e1,e2]
  have hκ := (unitKerrKappa_pos hb).ne'
  constructor <;> field_simp [κ,hκ]

theorem native_shift (w : State X s) (c : Bool) {z : Vec4} (hz : z∈strip) (hz0 : z 0=0)
    (hq : (1/8:ℝ)≤|z 1-1|) :
    variation (fun t=>stage1P2 (shots (E.nativeHistory D C) w c t)) z=0 ∧
    variation (fun t=>stage1P3 (shots (E.nativeHistory D C) w c t)) z=0 := by
  let F:=shots (E.nativeHistory D C) w c
  have e:=E.native_experiment D C hM ha₁ hr₁ hμ ha ha0 hs w c
  have h:=E.native_compactSeed D C hM ha₁ hr₁ hμ ha ha0 hs w c
  apply e.compactShift h _ hz hz0 hq
  intro p hp
  let v:=rayPt p (5/4)
  have hv : v∈strip := ⟨by norm_num [v,rayPt],by simpa [v,rayPt,normSq2] using hp⟩
  have hquiet : (1/16:ℝ) < |v 1-1| := by norm_num [v,rayPt]
  obtain ⟨_,q1,q2,q3⟩:=h.quiet v hv hquiet
  have he := (Collar.along w).eventually (E.native_terminal_shift D C hM ha₁ hr₁ hμ ha ha0 hs)
  have b1 : variation (fun t=>(F t).b12) v=0 :=
    variation_fixed ((e.b12 v hv).of_le (by norm_num)) _ (he.mono fun _ ht=>(ht c p hp).1)
  have b2 : variation (fun t=>(F t).b13) v=0 :=
    variation_fixed ((e.b13 v hv).of_le (by norm_num)) _ (he.mono fun _ ht=>(ht c p hp).2)
  have hs1 : AtSmooth 1 (fun t=>(F t).g22) v := (e.g22 v hv).of_le (by norm_num)
  have hs2 : AtSmooth 1 (fun t=>(F t).g23) v := (e.g23 v hv).of_le (by norm_num)
  have hs3 : AtSmooth 1 (fun t=>(F t).g33) v := (e.g33 v hv).of_le (by norm_num)
  have hb1 : AtSmooth 1 (fun t=>(F t).b12) v := (e.b12 v hv).of_le (by norm_num)
  have hb2 : AtSmooth 1 (fun t=>(F t).b13) v := (e.b13 v hv).of_le (by norm_num)
  change variation (fun t=>stage1P2 (F t)) v=0 ∧ variation (fun t=>stage1P3 (F t)) v=0
  unfold stage1P2 stage1P3
  simp only [← zero_sub]
  rw [variation_minus (AtSmooth.const 0) ((hs1.times hb1).plus (hs2.times hb2)),
    variation_minus (AtSmooth.const 0) ((hs2.times hb1).plus (hs3.times hb2)),
    variation_plus (hs1.times hb1) (hs2.times hb2),variation_plus (hs2.times hb1) (hs3.times hb2),
    variation_times hs1 hb1,variation_times hs2 hb1,variation_times hs2 hb2,variation_times hs3 hb2,
    q1,q2,q3,b1,b2]
  simp [variation_const]

end TruthMines.SubextremalKerrHorizonGluing.Correction.EntranceSetup
