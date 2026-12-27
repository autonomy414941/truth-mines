module
public import TruthMines.Results.SubextremalKerrHorizonGluing.AffineQuietHistory

/-! Propagate quiet torsion through the affine zero cut using the genuine vacuum equation. -/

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

def truncStage (j : Fin 5) (J : DoubleNullJetData4) : DoubleNullJetData4 :=
  ![J.toStage0,J.toStage1,J.toStage2,J.toStage3,J.toStage4] j

def truncCount (j : Fin 5) : ℕ := ![4,6,9,10,12] j

include hM ha₁ hr₁ hμ ha ha0 hs

theorem affine_ricci_quiet (w : State X s) (c : Bool) (n : Fin 5)
    (h : ∀ i : Fin 19,i.val<truncCount n→ZeroVariation (quietAffine b)
      3 (fun t=>jetComponent (shots (E.affineHistory D C) w c t) i))
    {z : Vec4} (hz : z∈quietAffine b) (hz0 : z 0=0) (i j : Fin 4) :
    HasDerivAt (fun t=>ricci4 (jetDoubleNullMetric4 (truncStage n (shots (E.affineHistory D C) w c t))) z i j) 0 0 ∧
      ∀ k : Fin 4,HasDerivAt (fun t=>pderiv4 k
        (fun q=>ricci4 (jetDoubleNullMetric4 (truncStage n (shots (E.affineHistory D C) w c t))) q i j) z) 0 0 := by
  have e:=(E.affine_quietVac D C hM ha₁ hr₁ hμ ha ha0 hs w c).self_of_nhds
  fin_cases n
  · exact zeroJetRicci (zeroStage0 h) e.cd.toStage0 e.lapse hz hz0 (e.xx z hz) (e.det z hz) i j
  · exact zeroJetRicci (zeroStage1 h) e.cd.toStage1 e.lapse hz hz0 (e.xx z hz) (e.det z hz) i j
  · exact zeroJetRicci (zeroStage2 h) e.cd.toStage2 e.lapse hz hz0 (e.xx z hz) (e.det z hz) i j
  · exact zeroJetRicci (zeroStage3 h) e.cd.toStage3 e.lapse hz hz0 (e.xx z hz) (e.det z hz) i j
  · exact zeroJetRicci (zeroStage4 h) e.cd.toStage4 e.lapse hz hz0 (e.xx z hz) (e.det z hz) i j


theorem affine_optical_quiet (w : State X s) (c : Bool) :
    ∀ i : Fin 19,i.val<4→ZeroVariation (quietAffine b) 3
      (fun t=>jetComponent (shots (E.affineHistory D C) w c t) i) := by
  have h:=E.affine_quietSeed D C hM ha₁ hr₁ hμ ha ha0 hs w c
  intro i hi
  fin_cases i <;> norm_num at hi
  · exact h.Ω
  · exact h.xx
  · exact h.xy
  · exact h.yy

theorem affine_shift_smooth (w : State X s) (c : Bool) (i : Fin 2)
    {z : Vec4} (hz : z∈quietAffine b) :
    AtSmooth 4 (fun t=>shiftPair (shots (E.affineHistory D C) w c t) i) z := by
  let F:=shots (E.affineHistory D C) w c
  have h:=E.affine_smooth D C hM ha₁ hr₁ hμ ha ha0 hs w c
  have hz' := quietAffine_subset b hb c hz
  have h1 : AtSmooth 4 (fun t=>(F t).g22) z := h 1 hz'
  have h2 : AtSmooth 4 (fun t=>(F t).g23) z := h 2 hz'
  have h3 : AtSmooth 4 (fun t=>(F t).g33) z := h 3 hz'
  have hb1 : AtSmooth 4 (fun t=>(F t).b12) z := h 4 hz'
  have hb2 : AtSmooth 4 (fun t=>(F t).b13) z := h 5 hz'
  fin_cases i
  · exact ((h1.times hb1).plus (h2.times hb2)).neg
  · exact ((h2.times hb1).plus (h3.times hb2)).neg

theorem affine_shift_anchor (w : State X s) (c : Bool) (i : Fin 2) (p : Pt2) (hp : normSq2 p<4) :
    variation (fun t=>shiftPair (shots (E.affineHistory D C) w c t) i)
      (rayPt p (killingTime (unitKerrKappa b) (3/4)))=0 := by
  let κ:=unitKerrKappa b
  let f:=killingTime κ
  let z:=rayPt p (3/4)
  let q:=rayPt p (f (3/4))
  let F:=shots (E.affineHistory D C) w c
  let G:=shots (E.nativeHistory D C) w c
  have hz : z∈strip:=⟨by norm_num [z,rayPt],by simpa [z,rayPt,normSq2] using hp⟩
  have hq : q∈quietAffine b:=rayPt_mem hp ⟨lt_trans (by norm_num) (Real.exp_pos _),
    Real.exp_lt_exp.mpr (by have hκ:=unitKerrKappa_pos hb;dsimp [κ];nlinarith)⟩
  have hZ : z 0=0 := by simp [z,rayPt]
  have hq0 : (1/8:ℝ)≤|z 1-1| := by norm_num [z,rayPt]
  obtain ⟨hP2,hP3⟩:=E.native_shift D C hM ha₁ hr₁ hμ ha ha0 hs w c hz hZ hq0
  have hNative:=E.native_experiment D C hM ha₁ hr₁ hμ ha ha0 hs w c
  have hNS : AtSmooth 1 (fun t=>shiftPair (G t) i) z := by
    have h1 : AtSmooth 1 (fun t=>(G t).g22) z := (hNative.g22 z hz).of_le (by norm_num)
    have h2 : AtSmooth 1 (fun t=>(G t).g23) z := (hNative.g23 z hz).of_le (by norm_num)
    have h3 : AtSmooth 1 (fun t=>(G t).g33) z := (hNative.g33 z hz).of_le (by norm_num)
    have hb1 : AtSmooth 1 (fun t=>(G t).b12) z := (hNative.b12 z hz).of_le (by norm_num)
    have hb2 : AtSmooth 1 (fun t=>(G t).b13) z := (hNative.b13 z hz).of_le (by norm_num)
    fin_cases i
    · exact ((h1.times hb1).plus (h2.times hb2)).neg
    · exact ((h2.times hb1).plus (h3.times hb2)).neg
  have hNvar : variation (fun t=>shiftPair (G t) i) z=0 := by
    fin_cases i
    · exact hP2
    · exact hP3
  have hNd:=variation_spec hNS.pointDiff
  rw [hNvar] at hNd
  have hAd:=variation_spec ((E.affine_shift_smooth D C hM ha₁ hr₁ hμ ha ha0 hs w c i hq).differentiableAt (by norm_num))
  have hMap : generatorChange f z=q := by ext n;fin_cases n <;> simp [z,q,rayPt,generatorChange]
  have hf : deriv f (z 1)=κ*f (3/4) := by rw [(hasDerivAt_killingTime κ _).deriv];simp [z,rayPt,f]
  have hEq (t : ℝ) : shiftPair (G t) i z=κ*f (3/4)*shiftPair (F t) i q := by
    change shiftPair (generatorJet f (F t)) i z=_
    fin_cases i <;> simp [shiftPair,generatorJet,stage1P2,stage1P3,hMap,hf] <;> ring
  have hd : HasDerivAt (fun t=>shiftPair (G t) i z)
      (κ*f (3/4)*variation (fun t=>shiftPair (F t) i) q) 0 :=
    (hAd.const_mul (κ*f (3/4))).congr_of_eventuallyEq (Eventually.of_forall hEq)
  have hh:=hd.unique hNd
  exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (unitKerrKappa_pos hb).ne' (Real.exp_pos _).ne')

theorem affine_shift_quiet (w : State X s) (c : Bool) (i : Fin 2) :
    ZeroVariation (quietAffine b) 3 (fun t=>shiftPair (shots (E.affineHistory D C) w c t) i) := by
  let F:=shots (E.affineHistory D C) w c
  have e:=E.affine_quietVac D C hM ha₁ hr₁ hμ ha ha0 hs w c
  have h:=E.affine_quietSeed D C hM ha₁ hr₁ hμ ha ha0 hs w c
  have h0:=E.affine_optical_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w c
  have hS (z : Vec4) (hz : z∈quietAffine b):=E.affine_shift_smooth D C hM ha₁ hr₁ hμ ha ha0 hs w c i hz
  have hProj : ∀ᶠ t in 𝓝 0,∀ z∈quietAffine b,shiftPair (F t) i (projH4 z)=shiftPair (F t) i z := by
    filter_upwards [e] with t ht z hz
    obtain ⟨_,g1,g2,g3,b1,b2,_⟩:=ht.proj z hz
    change (F t).g22 (projH4 z)=(F t).g22 z at g1
    change (F t).g23 (projH4 z)=(F t).g23 z at g2
    change (F t).g33 (projH4 z)=(F t).g33 z at g3
    change (F t).b12 (projH4 z)=(F t).b12 z at b1
    change (F t).b13 (projH4 z)=(F t).b13 z at b2
    fin_cases i <;> simp [shiftPair,stage1P2,stage1P3,g1,g2,g3,b1,b2]
  apply quiet_propagate (ε:=killingTime (unitKerrKappa b) (3/4))
    (⟨lt_trans (by norm_num) (Real.exp_pos _),Real.exp_lt_exp.mpr (by have hκ:=unitKerrKappa_pos hb;nlinarith)⟩)
    hS hProj
  · intro z hz hz0
    have hΩ:=h.Ω.derivative hz
    have hR (j : Fin 4) := (E.affine_ricci_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w c 0 h0 hz hz0 1 j).1
    have hForce : HasDerivAt (fun t=>stage1ODE_F4 (F t).toStage0 z i) 0 0 := by
      fin_cases i
      · simpa [F,truncStage,DoubleNullJetData4.toStage0,stage1ODE_F4,projH4_eq_self hz0] using ((hΩ.pow 2).const_mul (-4)).fun_mul (hR 2)
      · simpa [F,truncStage,DoubleNullJetData4.toStage0,stage1ODE_F4,projH4_eq_self hz0] using ((hΩ.pow 2).const_mul (-4)).fun_mul (hR 3)
    have hHom := derivative_product_zero (h.drift.derivative hz) (h.drift_base hz)
      ((variation_spec ((hS z hz).differentiableAt (by norm_num))).differentiableAt)
    have hD : HasDerivAt (fun t=>stage1Drift4 (F t).Ω₀ (F t).g22 (F t).g23 (F t).g33 z * shiftPair (F t) i z + stage1ODE_F4 (F t).toStage0 z i) 0 0 := by simpa using hHom.fun_add hForce
    apply hD.congr_of_eventuallyEq
    filter_upwards [e] with t ht
    exact ht.shift_evolution le_rfl hz hz0 i
  · intro p hp
    exact E.affine_shift_anchor D C hM ha₁ hr₁ hμ ha ha0 hs w c i p hp

theorem affine_lower_quiet (w : State X s) (c : Bool) :
    ∀ i : Fin 19,i.val<6→ZeroVariation (quietAffine b) 3
      (fun t=>jetComponent (shots (E.affineHistory D C) w c t) i) := by
  let F:=shots (E.affineHistory D C) w c
  have h:=E.affine_quietSeed D C hM ha₁ hr₁ hμ ha ha0 hs w c
  have e:=E.affine_quietVac D C hM ha₁ hr₁ hμ ha ha0 hs w c
  have hp1:=E.affine_shift_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w c 0
  have hp2:=E.affine_shift_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w c 1
  have hΔ:=(h.xx.times h.yy).minus (h.xy.pow 2)
  have h1:=(((h.yy.times hp1).minus (h.xy.times hp2)).neg).quotient hΔ (fun z hz=>(h.det z hz).ne')
  have h2:=(((h.xx.times hp2).minus (h.xy.times hp1)).neg).quotient hΔ (fun z hz=>(h.det z hz).ne')
  have hb1 (z : Vec4) (hz : z∈quietAffine b) : AtSmooth 4 (fun t=>(F t).b12) z :=
    E.affine_smooth D C hM ha₁ hr₁ hμ ha ha0 hs w c 4 (quietAffine_subset b hb c hz)
  have hb2 (z : Vec4) (hz : z∈quietAffine b) : AtSmooth 4 (fun t=>(F t).b13) z :=
    E.affine_smooth D C hM ha₁ hr₁ hμ ha ha0 hs w c 5 (quietAffine_subset b hb c hz)
  have q1 : ZeroVariation (quietAffine b) 3 (fun t=>(F t).b12) := by
    refine ⟨hb1,fun z hz=>?_⟩
    apply (variation_spec ((hb1 z hz).differentiableAt (by norm_num))).unique
    apply (h1.derivative hz).congr_of_eventuallyEq
    filter_upwards [e] with t ht
    change (F t).b12 z=-((F t).g33 z*stage1P2 (F t) z-(F t).g23 z*stage1P3 (F t) z)/((F t).g22 z*(F t).g33 z-(F t).g23 z^2)
    have hd : (F t).g22 z*(F t).g33 z-(F t).g23 z^2≠0 := (ht.det z hz).ne'
    rw [eq_div_iff hd]
    unfold stage1P2 stage1P3
    ring
  have q2 : ZeroVariation (quietAffine b) 3 (fun t=>(F t).b13) := by
    refine ⟨hb2,fun z hz=>?_⟩
    apply (variation_spec ((hb2 z hz).differentiableAt (by norm_num))).unique
    apply (h2.derivative hz).congr_of_eventuallyEq
    filter_upwards [e] with t ht
    change (F t).b13 z=-((F t).g22 z*stage1P3 (F t) z-(F t).g23 z*stage1P2 (F t) z)/((F t).g22 z*(F t).g33 z-(F t).g23 z^2)
    have hd : (F t).g22 z*(F t).g33 z-(F t).g23 z^2≠0 := (ht.det z hz).ne'
    rw [eq_div_iff hd]
    unfold stage1P2 stage1P3
    ring
  intro i hi
  fin_cases i <;> norm_num at hi
  · exact h.Ω
  · exact h.xx
  · exact h.xy
  · exact h.yy
  · exact q1
  · exact q2

end TruthMines.SubextremalKerrHorizonGluing.Correction.EntranceSetup
