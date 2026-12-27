module
public import TruthMines.Results.SubextremalKerrHorizonGluing.PhysicalJoined

/-! Assemble both true metric two-jets on a single global physical characteristic bridge. -/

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

theorem assembled_physical_bridge {k : ℕ} (hk : 3≤k) {σ : ℝ} (hσ : 0<σ)
    {x : State X s} (hα : 0<a x) (hα' : a x<killingTime (unitKerrKappa b) 0)
    (hE : ∀ c,Einstein (⟨c,-4-D.δL/2,lateHi b (a x)⟩:Patch) k (E.joinedHistory D C x c))
    (hC : Compatible (-4-D.δL/2) (lateHi b (a x)) (E.joinedHistory D C x))
    (hJ : ∀ c,JetDataEqOn4 (cylH4 (39/2) (lateHi b (a x))) (E.joinedHistory D C x c) (E.lateHistory D C x c))
    (hEnd : ∀ c,Einstein (⟨c,1/4,5/4⟩:Patch) (k+11) (E.endHistory D C x c))
    {Φ₁ Φ₃ : Bool→Vec4→Vec4}
    (hS : MapsStartToBoyerLindquistSphere4 (-4) vK r₁ Φ₁)
    (hS' : MatchesMetricTwoJetAlong4 k (-4) (E.initialWidth D)
        (fun c=>jetDoubleNullMetric4 (E.entrancePhysical D C σ x c))
        (fun c=>kerrIngoingPolarMetric4 c M₁ a₁)
        (fun c=>jetDoubleNullDomain4 (-4-D.δL/2) (lateHi b (a x)) (E.entrancePhysical D C σ x c))
        (fun _=>kerrPositiveRadiusDomain4) Φ₁)
    (hT : MapsEndToSubextremalKerrHorizon4 1 (1/16) 1 (unitKerrSpin b) Φ₃)
    (hT' : MatchesMetricTwoJetAlong4 k 1 (1/16)
        (fun c=>jetDoubleNullMetric4 (E.endHistory D C x c))
        (fun c=>kerrIngoingPolarMetric4 c 1 (unitKerrSpin b))
        (fun c=>jetDoubleNullDomain4 (1/4) (5/4) (E.endHistory D C x c))
        (fun _=>kerrPositiveRadiusDomain4) Φ₃) :
    ∃ (v₁ v₃ δ : ℝ) (g : Bool→Sym2Field4) (U : Bool→Set Vec4) (Ψ₁ Ψ₃ : Bool→Vec4→Vec4),
      TruthMines.Results.SubextremalKerrHorizonGluing.CharacteristicVacuumBridge4 k v₁ v₃ g U ∧
      MatchesMetricTwoJetAlong4 k v₁ δ g (fun c=>kerrIngoingPolarMetric4 c M₁ a₁) U
        (fun _=>kerrPositiveRadiusDomain4) Ψ₁ ∧ MapsStartToBoyerLindquistSphere4 v₁ vK r₁ Ψ₁ ∧
      MatchesMetricTwoJetAlong4 k v₃ δ g (fun c=>kerrIngoingPolarMetric4 c σ (σ*unitKerrSpin b)) U
        (fun _=>kerrPositiveRadiusDomain4) Ψ₃ ∧ MapsEndToSubextremalKerrHorizon4 v₃ δ σ (σ*unitKerrSpin b) Ψ₃ := by
  let α:=a x
  let L:=physicalLo b α σ (-4-D.δL/2)
  let Uhi:=σ*(5/4)
  let e:=physicalOffset b α
  let v₁:=physicalLo b α σ (-4)
  let v₃:=σ
  let δ₁:=σ*E.initialWidth D
  let δ₃:=σ*(1/16)
  let δ:=min δ₁ δ₃
  let c₁:=α*endNormal b*E.entranceNormal D C
  let d:=σ⁻¹
  let J:=E.physicalHistory D C σ x
  let g (c : Bool):=jetDoubleNullMetric4 (J c)
  let U (c : Bool):=jetDoubleNullDomain4 L Uhi (J c)
  let Ψ₁ (c : Bool) (z : Vec4):=Φ₁ c (coordAffine c₁ d e z)
  let Ψ₃ (c : Bool) (z : Vec4):=massDilation4 σ (Φ₃ c (coordAffine 1 d 0 z))
  have hα0 := lateHi_large (hb:=hb) hα hα'
  have he : 79/4<e := by
    change 79/4<81/4-affineTime (unitKerrKappa b) α
    unfold lateHi at hα0
    linarith
  have hd : 0<d:=inv_pos.mpr hσ
  have hc₁ : 0<c₁:=mul_pos (mul_pos hα (endNormal_pos b)) (E.entranceNormal_pos D C)
  have hδ₁ : 0<δ₁:=mul_pos hσ (E.initialWidth_pos D)
  have hδ₃ : 0<δ₃:=mul_pos hσ (by norm_num)
  have hd₁ : d*δ₁=E.initialWidth D := by dsimp [d,δ₁];field_simp [hσ.ne']
  have hd₃ : d*δ₃=1/16 := by dsimp [d,δ₃];field_simp [hσ.ne']
  have hv₁ : d*v₁+e=(-4:ℝ):=physicalTime_lo hσ
  have hv₃ : d*v₃+0=1:=by dsimp [d,v₃];field_simp [hσ.ne'] <;> norm_num
  have hL : L<v₁:=mul_lt_mul_of_pos_left (by linarith [D.δLpos]) hσ
  have hv : v₁<v₃ := by
    change σ*(-4-e)<σ
    simpa only [mul_one] using mul_lt_mul_of_pos_left (show -4-e<1 by linarith) hσ
  have hU : v₃<Uhi:=by dsimp [v₃,Uhi];nlinarith
  obtain ⟨hP,hPC⟩:=E.physicalHistory_spec D C hk hσ hα hE hC
  have hD₁ : E.initialWidth D≤D.δL/8:=min_le_left _ _
  have hL₁ : L≤v₁-δ₁ := by
    change σ*(-4-D.δL/2-e)≤σ*(-4-e)-σ*E.initialWidth D
    rw [←mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith [D.δLpos]) hσ.le
  have hU₁ : v₁+δ₁≤Uhi := by
    change σ*(-4-e)+σ*E.initialWidth D≤σ*(5/4)
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [D.δLsmall]) hσ.le
  have hL₃ : L≤v₃-δ₃ := by
    change σ*(-4-D.δL/2-e)≤σ-σ*(1/16)
    rw [show σ-σ*(1/16)=σ*(1-1/16) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith [D.δLpos]) hσ.le
  have hU₃ : v₃+δ₃≤Uhi := by dsimp [v₃,δ₃,Uhi];nlinarith
  have hLate : physicalLo b α σ (39/2)≤v₃-δ₃ := by
    change σ*(39/2-e)≤σ-σ*(1/16)
    rw [show σ-σ*(1/16)=σ*(1-1/16) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) hσ.le
  have hOpen (c : Bool) : IsOpen (U c):=isOpen_jetDoubleNullDomain4 (hP c).cd
  have hcol {v t : ℝ} (hl : L≤v-t) (hu : v+t≤Uhi) (c : Bool) :
      {z : Vec4 | z 0=0 ∧ |z 1-v|<t ∧ (z 2)^2+(z 3)^2<4}⊆U c := by
    intro z hz
    have ha:=abs_lt.mp hz.2.1
    have hz' : z∈cylH4 L Uhi:=⟨⟨by linarith [ha.1],by linarith [ha.2]⟩,hz.2.2⟩
    exact mem_jetDoubleNullDomain4_of_zero hz' hz.1 ((hP c).xx z hz') ((hP c).det z hz')
  have hgt (M a : ℝ) (c : Bool) (i j : Fin 4) : ContDiffOn ℝ 2
      (fun z=>kerrIngoingPolarMetric4 c M a z i j) kerrPositiveRadiusDomain4 :=
    ((satisfiesEinsteinVacuum4_kerrIngoingPolarMetric4 c M a).smooth i j).of_le (by simp [smoothOrder])
  have hP0:=E.entrancePhysical_spec D C hk hσ hE
  have hSrc (c : Bool) (i j : Fin 4) : ContDiffOn ℝ 2
      (fun z=>jetDoubleNullMetric4 (E.entrancePhysical D C σ x c) z i j)
      (jetDoubleNullDomain4 (-4-D.δL/2) (lateHi b α) (E.entrancePhysical D C σ x c)) :=
    (contDiffOn_jetDoubleNullMetric4 ((hP0 c).cd.of_le (by omega : 2≤k)) i j).mono fun _ h=>h.1
  have hStartEq (c : Bool) : g c=pullbackSym2_4 (coordAffine c₁ d e)
      (jetDoubleNullMetric4 (E.entrancePhysical D C σ x c)) := by
    funext z
    unfold g J
    rw [E.physicalHistory_start D C hα c]
    exact (pullback_gaugeJet _ z hc₁.le (by unfold physicalTime;fun_prop)
      (by rw [physicalTime_deriv];exact hd.le)).symm
  have hStart := matchesMetricTwoJetAlong4_comp_coordAffine hc₁ hd hδ₁ hv₁ hd₁
    hS' hOpen (hcol hL₁ hU₁) hSrc (hgt M₁ a₁) hk
    (g_bridge:=g) (by intro c z _ _ _ j hj i m;rw [hStartEq c])
  have hMapStart:=mapsStart_comp_coordAffine (c:=c₁) hk hd hv₁ hS' hS
  have hTgt (c : Bool) (i j : Fin 4) : ContDiffOn ℝ 2
      (fun z=>jetDoubleNullMetric4 (E.endHistory D C x c) z i j)
      (jetDoubleNullDomain4 (1/4) (5/4) (E.endHistory D C x c)) :=
    (contDiffOn_jetDoubleNullMetric4 ((hEnd c).cd.of_le (by omega : 2≤k+11)) i j).mono fun _ h=>h.1
  have hMass:=matchesMetricTwoJetAlong4_mass hσ hk hT' hTgt
  let K (c : Bool):=lengthScaleJet σ (E.endHistory D C x c)
  have hMass' : MatchesMetricTwoJetAlong4 k 1 (1/16) (fun c=>jetDoubleNullMetric4 (K c))
      (fun c=>kerrIngoingPolarMetric4 c σ (σ*unitKerrSpin b))
      (fun c=>jetDoubleNullDomain4 (1/4) (5/4) (E.endHistory D C x c)) (fun _=>kerrPositiveRadiusDomain4)
      (fun c=>massDilation4 σ ∘ Φ₃ c) := by
    simpa only [K,lengthScaleJet_metric,mul_one] using hMass
  have hK (c : Bool) (i j : Fin 4) : ContDiffOn ℝ 2
      (fun z=>jetDoubleNullMetric4 (K c) z i j)
      (jetDoubleNullDomain4 (1/4) (5/4) (E.endHistory D C x c)) :=
    (contDiffOn_jetDoubleNullMetric4 (lengthScaleJet_cd ((hEnd c).cd.of_le (by omega : 2≤k+11))) i j).mono fun _ h=>h.1
  have hEndEq (c : Bool) (z : Vec4) (hz0 : z 0=0) (hz : |z 1-v₃|<δ₃) (hxy : (z 2)^2+(z 3)^2<4) (j : ℕ) (hj : j≤2) (i m : Fin 4) :
      iteratedFDeriv ℝ j (fun z=>g c z i m) z=
        iteratedFDeriv ℝ j (fun z=>pullbackSym2_4 (coordAffine 1 d 0) (jetDoubleNullMetric4 (K c)) z i m) z := by
    let W:=cylH4 (physicalLo b α σ (39/2)) Uhi
    have hzW : z∈W := ⟨⟨by linarith [(abs_lt.mp hz).1],by linarith [(abs_lt.mp hz).2]⟩,hxy⟩
    have heq := jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 (W:=W)
      (fun _ h=>projH4_mem_cylH4.mpr h) (E.physicalHistory_late_eq D C hσ hα hJ c)
    have hEv : (fun w=>g c w i m)=ᶠ[𝓝 z] (fun w=>pullbackSym2_4 (coordAffine 1 d 0) (jetDoubleNullMetric4 (K c)) w i m) := by
      filter_upwards [(isOpen_cylH4 _ _).mem_nhds hzW] with w hw
      have hpb:=pullback_gaugeJet (K c) w (c:=1) (f:=fun t=>d*t+0) zero_le_one (by fun_prop)
        (by rw [affineTime_deriv];exact hd.le)
      exact congrFun (congrFun ((heq w hw).trans hpb.symm) i) m
    exact (hEv.iteratedFDeriv ℝ j).eq_of_nhds
  have hFinal:=matchesMetricTwoJetAlong4_comp_coordAffine (c:=1) zero_lt_one hd hδ₃ hv₃ hd₃
    hMass' hOpen (hcol hL₃ hU₃) hK (hgt σ (σ*unitKerrSpin b)) hk hEndEq
  have hMapEnd:=mapsEnd_mass_coordAffine hk hσ hT' hT
  have hBridge:=hPC.bridge hP hL hv hU
  exact ⟨v₁,v₃,δ,g,U,Ψ₁,Ψ₃,hBridge,
    matchesMetricTwoJetAlong4_shrink hStart (lt_min hδ₁ hδ₃) (min_le_left _ _),hMapStart,
    matchesMetricTwoJetAlong4_shrink hFinal (lt_min hδ₁ hδ₃) (min_le_right _ _),
    fun c t x y ht hxy=>hMapEnd c t x y (ht.trans_le (min_le_right _ _)) hxy⟩

end TruthMines.SubextremalKerrHorizonGluing.Correction.EntranceSetup
