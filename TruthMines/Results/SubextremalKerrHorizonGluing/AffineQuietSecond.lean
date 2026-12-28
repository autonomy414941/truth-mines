module

public import TruthMines.Results.SubextremalKerrHorizonGluing.QuietTransport
public import TruthMines.Results.SubextremalKerrHorizonGluing.AffineQuietOptics
public import TruthMines.Results.SubextremalKerrHorizonGluing.CascadeEquations
public import TruthMines.Results.SubextremalKerrHorizonGluing.NativeCompactShift

/-!
# Vanishing of the first two transverse responses on the quiet interval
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

/-! ## The actual affine family has a stationary optical first variation on its early cylinder -/

section AffineQuietHistory

def quietPatch (b : ℝ) (c : Bool) : Patch := ⟨c,-1,killingTime (unitKerrKappa b) (15/16)⟩

include hM ha₁ hr₁ hμ ha ha0 hs

theorem affine_quietVac (w : State X s) (c : Bool) :
    ∀ᶠ t in 𝓝 0,Einstein (quietPatch b c) 3 (shots (E.affineHistory D C) w c t) := by
  filter_upwards [(Collar.along w).eventually (E.affineHistory_spec D C hM ha₁ hr₁ hμ ha ha0 (k:=3) le_rfl hs).2] with t ht
  exact (ht.1 c).toEinstein.restrict (quietAffine_subset b hb c)

theorem affine_quietSeed (w : State X s) (c : Bool) :
    QuietSeed (-1) (killingTime (unitKerrKappa b) (15/16)) (shots (E.affineHistory D C) w c) := by
  let F:=shots (E.affineHistory D C) w c
  let U:=quietAffine b
  have e:=(E.affine_quietVac D C hM ha₁ hr₁ hμ ha ha0 hs w c).self_of_nhds
  refine ⟨E.affine_lapse_quiet_variation D C hM ha₁ hr₁ hμ ha ha0 hs w c,
    E.affine_metric_quiet_variation D C hM ha₁ hr₁ hμ ha ha0 hs w c 0,
    E.affine_metric_quiet_variation D C hM ha₁ hr₁ hμ ha ha0 hs w c 1,
    E.affine_metric_quiet_variation D C hM ha₁ hr₁ hμ ha ha0 hs w c 2,
    e.lapse,e.xx,e.det,?_⟩
  have hA:=(E.affineHistory_spec D C hM ha₁ hr₁ hμ ha ha0 (k:=3) le_rfl hs).2.self_of_nhds
  have h0 : F 0=E.affineHistory D C 0 c := by simp [F,shots,Collar.ray]
  have hΩ (q : Vec4) : (F 0).Ω₀ q=1/Real.sqrt (unitKerrKappa b) := by
    rw [h0]
    exact ((hA.1 c).optical_same ((affineOptical_pair b hb s R).geo c) q).1.trans (affineLapse_zero b hb s c q)
  have hG (i : Fin 3) (q : Vec4) (hq : q∈U) : metricOf (F 0) i q=referenceComponent b i (angle q) := by
    rw [h0]
    have hg:=congrFun ((hA.1 c).optical_same ((affineOptical_pair b hb s R).geo c) q).2 i
    have hg' : metricOf (E.affineHistory D C 0 c) i q=affineMetric b hb s c R 0 i (projH4 q) := by fin_cases i<;>exact hg
    rw [hg',affineMetric_zero b hb s c R i (projH4_mem_cylH4.mpr (quietAffine_subset b hb c hq))]
    simp [angle]
  have hconst (f : Vec4→ℝ) (g : Pt2→ℝ) (h : ∀ q∈U,f q=liftPt2_4 g q) (z : Vec4) (hz : z∈U) :
      pderiv4 1 f z=0 := by
    rw [pderiv4_eq_of_eventuallyEq (by
      filter_upwards [(isOpen_cylH4 _ _).mem_nhds hz] with q hq using h q hq),pderiv4_one_liftPt2_4]
  intro z hz
  exact ⟨hconst _ (fun _=>1/Real.sqrt (unitKerrKappa b)) (fun q _=>hΩ q) z hz,
    hconst _ (referenceComponent b 0) (fun q hq=>hG 0 q hq) z hz,
    hconst _ (referenceComponent b 1) (fun q hq=>hG 1 q hq) z hz,
    hconst _ (referenceComponent b 2) (fun q hq=>hG 2 q hq) z hz⟩

theorem affine_quiet_proj (w : State X s) (c : Bool) (i : Fin 16) :
    ∀ᶠ t in 𝓝 0,∀ z∈quietAffine b,
      jetComponent (shots (E.affineHistory D C) w c t) i.castSucc.castSucc.castSucc (projH4 z)=
      jetComponent (shots (E.affineHistory D C) w c t) i.castSucc.castSucc.castSucc z := by
  filter_upwards [E.affine_quietVac D C hM ha₁ hr₁ hμ ha ha0 hs w c] with t ht z hz
  fin_cases i
  · exact (ht.proj z hz).1
  · exact (ht.proj z hz).2.1
  · exact (ht.proj z hz).2.2.1
  · exact (ht.proj z hz).2.2.2.1
  · exact (ht.proj z hz).2.2.2.2.1
  · exact (ht.proj z hz).2.2.2.2.2.1
  · exact (ht.proj z hz).2.2.2.2.2.2.1
  · exact (ht.proj z hz).2.2.2.2.2.2.2.1
  · exact (ht.proj z hz).2.2.2.2.2.2.2.2.1
  · exact (ht.proj z hz).2.2.2.2.2.2.2.2.2.1
  · exact (ht.proj z hz).2.2.2.2.2.2.2.2.2.2.1
  · exact (ht.proj z hz).2.2.2.2.2.2.2.2.2.2.2.1
  · exact (ht.proj z hz).2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (ht.proj z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (ht.proj z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (ht.proj z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1


theorem affine_initial_quiet (w : State X s) (hw : ∀ t : ℝ,a (t•w)=0) (c : Bool)
    (p : Pt2) (hp : normSq2 p<4) :
    ∀ᶠ t in 𝓝 0,
      (shots (E.affineHistory D C) w c t).k22 (rayPt p 0)=0 ∧
      (shots (E.affineHistory D C) w c t).k23 (rayPt p 0)=0 ∧
      (shots (E.affineHistory D C) w c t).k33 (rayPt p 0)=0 ∧
      (shots (E.affineHistory D C) w c t).w1 (rayPt p 0)=0 ∧
      (shots (E.affineHistory D C) w c t).h22 (rayPt p 0)=0 ∧
      (shots (E.affineHistory D C) w c t).h23 (rayPt p 0)=0 := by
  filter_upwards [(Collar.along w).eventually (E.affineHistory_spec D C hM ha₁ hr₁ hμ ha ha0 (k:=3) le_rfl hs).2] with t ht
  let z:=rayPt p 0
  have hz : z∈(affinePatch b c).face :=
    ⟨rayPt_mem hp ⟨by norm_num [affinePatch,affinePulsePatch],Real.exp_pos _⟩,by simp [z,rayPt]⟩
  obtain ⟨_,_,h1,h2,h3,h4,h5,h6,_⟩:=(ht.1 c).start z hz (by simp [z,rayPt,hw t])
  have e1 : (E.affineHistory D C (t•w) c).k22 z=a (t•w)*(E.fullHistory D C (t•w) c).k22 (rayPt (angle z) 20) := h1
  have e2 : (E.affineHistory D C (t•w) c).k23 z=a (t•w)*(E.fullHistory D C (t•w) c).k23 (rayPt (angle z) 20) := h2
  have e3 : (E.affineHistory D C (t•w) c).k33 z=a (t•w)*(E.fullHistory D C (t•w) c).k33 (rayPt (angle z) 20) := h3
  have e4 : (E.affineHistory D C (t•w) c).w1 z=a (t•w)*(E.fullHistory D C (t•w) c).w1 (rayPt (angle z) 20) := h4
  have e5 : (E.affineHistory D C (t•w) c).h22 z=a (t•w)^2*(E.fullHistory D C (t•w) c).h22 (rayPt (angle z) 20) := h5
  have e6 : (E.affineHistory D C (t•w) c).h23 z=a (t•w)^2*(E.fullHistory D C (t•w) c).h23 (rayPt (angle z) 20) := h6
  simp only [hw t,zero_mul,zero_pow (by norm_num : 2≠0)] at e1 e2 e3 e4 e5 e6
  exact ⟨e1,e2,e3,e4,e5,e6⟩

end AffineQuietHistory

/-! ## Propagate quiet torsion through the affine zero cut using the genuine vacuum equation -/

section AffineQuietShift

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

end AffineQuietShift

/-! ## First transverse metric and lapse responses propagate from the zero affine cut -/

section AffineQuietShear

include hM ha₁ hr₁ hμ ha ha0 hs

theorem affine_K_smooth (w : State X s) (c : Bool) (i : Fin 3) {z : Vec4} (hz : z∈quietAffine b) :
    AtSmooth 4 (fun t=>K (shots (E.affineHistory D C) w c t) i) z := by
  have h:=E.affine_smooth D C hM ha₁ hr₁ hμ ha ha0 hs w c
  have hz' := quietAffine_subset b hb c hz
  fin_cases i
  · exact h 6 hz'
  · exact h 7 hz'
  · exact h 8 hz'

theorem affine_K_quiet (w : State X s) (hw : ∀ t : ℝ,a (t•w)=0) (c : Bool) (i : Fin 3) :
    ZeroVariation (quietAffine b) 3 (fun t=>K (shots (E.affineHistory D C) w c t) i) := by
  let F:=shots (E.affineHistory D C) w c
  have e:=E.affine_quietVac D C hM ha₁ hr₁ hμ ha ha0 hs w c
  have h:=E.affine_quietSeed D C hM ha₁ hr₁ hμ ha ha0 hs w c
  have h1:=E.affine_lower_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w c
  have hS (i : Fin 3) (z : Vec4) (hz : z∈quietAffine b):=E.affine_K_smooth D C hM ha₁ hr₁ hμ ha ha0 hs w c i hz
  have hProj : ∀ᶠ t in 𝓝 0,∀ z∈quietAffine b,K (F t) i (projH4 z)=K (F t) i z := by
    filter_upwards [e] with t ht z hz
    obtain ⟨_,_,_,_,_,_,k1,k2,k3,_⟩:=ht.proj z hz
    fin_cases i
    · exact k1
    · exact k2
    · exact k3
  apply quiet_propagate (ε:=0) (⟨by norm_num,Real.exp_pos _⟩) (hS i) hProj
  · intro z hz hz0
    have hΩ:=h.Ω.derivative hz
    have hR (i j : Fin 4) := (E.affine_ricci_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w c 1 h1 hz hz0 i j).1
    have hForce : HasDerivAt (fun t=>stage2ODE_F4 (F t).toStage1 z i) 0 0 := by
      fin_cases i
      · simpa [F,truncStage,DoubleNullJetData4.toStage1,stage2ODE_F4,projH4_eq_self hz0] using ((hΩ.pow 2).const_mul (-2)).fun_mul (hR 2 2)
      · simpa [F,truncStage,DoubleNullJetData4.toStage1,stage2ODE_F4,projH4_eq_self hz0] using ((hΩ.pow 2).const_mul (-2)).fun_mul (hR 2 3)
      · simpa [F,truncStage,DoubleNullJetData4.toStage1,stage2ODE_F4,projH4_eq_self hz0] using ((hΩ.pow 2).const_mul (-2)).fun_mul (hR 3 3)
    have hHom (j : Fin 3) := derivative_product_zero ((h.matrix2 i j).derivative hz) (h.matrix2_base i j hz)
      (variation_spec ((hS j z hz).differentiableAt (by norm_num))).differentiableAt
    have hSum : HasDerivAt (fun t=>∑ j : Fin 3,stage2ODE_Mat4 (F t).g22 (F t).g23 (F t).g33 i j z*K (F t) j z) 0 0 := by
      simpa only [Fin.sum_univ_three,zero_add,F] using ((hHom 0).fun_add (hHom 1)).fun_add (hHom 2)
    have hD : HasDerivAt (fun t=>(∑ j : Fin 3,stage2ODE_Mat4 (F t).g22 (F t).g23 (F t).g33 i j z*K (F t) j z)+stage2ODE_F4 (F t).toStage1 z i) 0 0 := by
      simpa using hSum.fun_add hForce
    apply hD.congr_of_eventuallyEq
    filter_upwards [e] with t ht
    exact ht.curvature_evolution le_rfl hz hz0 i
  · intro p hp
    let z:=rayPt p 0
    have hz : z∈quietAffine b := rayPt_mem hp ⟨by norm_num,Real.exp_pos _⟩
    apply variation_fixed ((hS i z hz).lower (by norm_num)) 0
    filter_upwards [E.affine_initial_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w hw c p hp] with t ht
    fin_cases i
    · exact ht.1
    · exact ht.2.1
    · exact ht.2.2.1

theorem affine_stage2_quiet (w : State X s) (hw : ∀ t : ℝ,a (t•w)=0) (c : Bool) :
    ∀ i : Fin 19,i.val<9→ZeroVariation (quietAffine b) 3
      (fun t=>jetComponent (shots (E.affineHistory D C) w c t) i) := by
  have h1:=E.affine_lower_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w c
  have hK:=E.affine_K_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w hw c
  intro i hi
  by_cases h : i.val<6
  · exact h1 i h
  · fin_cases i <;> norm_num at h <;> norm_num at hi
    · exact hK 0
    · exact hK 1
    · exact hK 2

theorem affine_w1_quiet (w : State X s) (hw : ∀ t : ℝ,a (t•w)=0) (c : Bool) :
    ZeroVariation (quietAffine b) 3 (fun t=>(shots (E.affineHistory D C) w c t).w1) := by
  let F:=shots (E.affineHistory D C) w c
  have e:=E.affine_quietVac D C hM ha₁ hr₁ hμ ha ha0 hs w c
  have h2:=E.affine_stage2_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w hw c
  have hS (z : Vec4) (hz : z∈quietAffine b) : AtSmooth 4 (fun t=>(F t).w1) z :=
    E.affine_smooth D C hM ha₁ hr₁ hμ ha ha0 hs w c 9 (quietAffine_subset b hb c hz)
  apply quiet_propagate (ε:=0) (⟨by norm_num,Real.exp_pos _⟩) hS
    (E.affine_quiet_proj D C hM ha₁ hr₁ hμ ha ha0 hs w c 9)
  · intro z hz hz0
    have hR:=(E.affine_ricci_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w c 2 h2 hz hz0 0 1).1
    have hD : HasDerivAt (fun t=>(1/2:ℝ)*ricci4 (jetDoubleNullMetric4 (F t).toStage2) z 0 1) 0 0 := by
      have hR' : HasDerivAt (fun t=>ricci4 (jetDoubleNullMetric4 (F t).toStage2) z 0 1) 0 0 := hR
      simpa only [mul_zero] using hR'.const_mul (1/2:ℝ)
    apply hD.congr_of_eventuallyEq
    filter_upwards [e] with t ht
    exact ht.lapse_evolution le_rfl hz hz0
  · intro p hp
    let z:=rayPt p 0
    have hz : z∈quietAffine b := rayPt_mem hp ⟨by norm_num,Real.exp_pos _⟩
    apply variation_fixed ((hS z hz).lower (by norm_num)) 0
    filter_upwards [E.affine_initial_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w hw c p hp] with t ht
    exact ht.2.2.2.1

theorem affine_stage3_quiet (w : State X s) (hw : ∀ t : ℝ,a (t•w)=0) (c : Bool) :
    ∀ i : Fin 19,i.val<10→ZeroVariation (quietAffine b) 3
      (fun t=>jetComponent (shots (E.affineHistory D C) w c t) i) := by
  have h2:=E.affine_stage2_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w hw c
  have hW:=E.affine_w1_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w hw c
  intro i hi
  by_cases h : i.val<9
  · exact h2 i h
  · fin_cases i <;> norm_num at h <;> norm_num at hi
    exact hW

end AffineQuietShear

/-! ## The second angular response vanishes on the early affine cylinder -/

include hM ha₁ hr₁ hμ ha ha0 hs

theorem affine_b2_quiet (w : State X s) (hw : ∀ t : ℝ,a (t•w)=0) (c : Bool) :
    ZeroVariation (quietAffine b) 3 (fun t=>(shots (E.affineHistory D C) w c t).b22) ∧
    ZeroVariation (quietAffine b) 3 (fun t=>(shots (E.affineHistory D C) w c t).b23) := by
  let F:=shots (E.affineHistory D C) w c
  have e:=E.affine_quietVac D C hM ha₁ hr₁ hμ ha ha0 hs w c
  have h:=E.affine_quietSeed D C hM ha₁ hr₁ hμ ha ha0 hs w c
  have h3:=E.affine_stage3_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w hw c
  have hS1 (z : Vec4) (hz : z∈quietAffine b) : AtSmooth 4 (fun t=>(F t).b22) z :=
    E.affine_smooth D C hM ha₁ hr₁ hμ ha ha0 hs w c 10 (quietAffine_subset b hb c hz)
  have hS2 (z : Vec4) (hz : z∈quietAffine b) : AtSmooth 4 (fun t=>(F t).b23) z :=
    E.affine_smooth D C hM ha₁ hr₁ hμ ha ha0 hs w c 11 (quietAffine_subset b hb c hz)
  have hface (z : Vec4) (hz : z∈quietAffine b) (hz0 : z 0=0) :
      variation (fun t=>(F t).b22) z=0 ∧ variation (fun t=>(F t).b23) z=0 := by
    have hΩ:=h.Ω.derivative hz
    have hX:=h.xx.derivative hz
    have hY:=h.xy.derivative hz
    have hZ:=h.yy.derivative hz
    have hB1:=variation_spec ((hS1 z hz).differentiableAt (by norm_num))
    have hB2:=variation_spec ((hS2 z hz).differentiableAt (by norm_num))
    have hR1:=(E.affine_ricci_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w c 3 h3 hz hz0 0 2).1
    have hR2:=(E.affine_ricci_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w c 3 h3 hz hz0 0 3).1
    have hd1 : HasDerivAt (fun t=>-4*(F t).Ω₀ z^2*ricci4 (jetDoubleNullMetric4 (F t).toStage3) z 0 2) 0 0 := by
      simpa [F,truncStage] using ((hΩ.pow 2).const_mul (-4)).fun_mul hR1
    have hd2 : HasDerivAt (fun t=>-4*(F t).Ω₀ z^2*ricci4 (jetDoubleNullMetric4 (F t).toStage3) z 0 3) 0 0 := by
      simpa [F,truncStage] using ((hΩ.pow 2).const_mul (-4)).fun_mul hR2
    have he1 : HasDerivAt (fun t=>(F t).g22 z*(F t).b22 z+(F t).g23 z*(F t).b23 z) 0 0 :=
      hd1.congr_of_eventuallyEq (e.mono fun t ht=>(ht.shift2_algebra le_rfl hz hz0).1)
    have he2 : HasDerivAt (fun t=>(F t).g23 z*(F t).b22 z+(F t).g33 z*(F t).b23 z) 0 0 :=
      hd2.congr_of_eventuallyEq (e.mono fun t ht=>(ht.shift2_algebra le_rfl hz hz0).2)
    have H1 := ((hX.fun_mul hB1).fun_add (hY.fun_mul hB2)).unique he1
    have H2 := ((hY.fun_mul hB1).fun_add (hZ.fun_mul hB2)).unique he2
    simp only [zero_mul,zero_add] at H1 H2
    have h1 : ((F 0).g22 z*(F 0).g33 z-(F 0).g23 z^2)*variation (fun t=>(F t).b22) z=0 := by
      linear_combination (F 0).g33 z*H1-(F 0).g23 z*H2
    have h2 : ((F 0).g22 z*(F 0).g33 z-(F 0).g23 z^2)*variation (fun t=>(F t).b23) z=0 := by
      linear_combination (F 0).g22 z*H2-(F 0).g23 z*H1
    exact ⟨(mul_eq_zero.mp h1).resolve_left (h.det z hz).ne',(mul_eq_zero.mp h2).resolve_left (h.det z hz).ne'⟩
  constructor
  · refine ⟨hS1,fun z hz=>?_⟩
    have hz' : projH4 z∈quietAffine b:=projH4_mem_cylH4.mpr hz
    have hEq := (variation_spec ((hS1 z hz).differentiableAt (by norm_num))).unique
      ((variation_spec ((hS1 (projH4 z) hz').differentiableAt (by norm_num))).congr_of_eventuallyEq
        ((E.affine_quiet_proj D C hM ha₁ hr₁ hμ ha ha0 hs w c 10).mono fun _ ht=>(ht z hz).symm))
    exact hEq.trans (hface _ hz' (projH4_zero z)).1
  · refine ⟨hS2,fun z hz=>?_⟩
    have hz' : projH4 z∈quietAffine b:=projH4_mem_cylH4.mpr hz
    have hEq := (variation_spec ((hS2 z hz).differentiableAt (by norm_num))).unique
      ((variation_spec ((hS2 (projH4 z) hz').differentiableAt (by norm_num))).congr_of_eventuallyEq
        ((E.affine_quiet_proj D C hM ha₁ hr₁ hμ ha ha0 hs w c 11).mono fun _ ht=>(ht z hz).symm))
    exact hEq.trans (hface _ hz' (projH4_zero z)).2

theorem affine_stage4_quiet (w : State X s) (hw : ∀ t : ℝ,a (t•w)=0) (c : Bool) :
    ∀ i : Fin 19,i.val<12→ZeroVariation (quietAffine b) 3
      (fun t=>jetComponent (shots (E.affineHistory D C) w c t) i) := by
  have h3:=E.affine_stage3_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w hw c
  have hB:=E.affine_b2_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w hw c
  intro i hi
  by_cases h : i.val<10
  · exact h3 i h
  · fin_cases i <;> norm_num at h <;> norm_num at hi
    · exact hB.1
    · exact hB.2

theorem affine_H_smooth (w : State X s) (c : Bool) (i : Fin 2) {z : Vec4} (hz : z∈quietAffine b) :
    AtSmooth 4 (fun t=>curvaturePair (shots (E.affineHistory D C) w c t) i) z := by
  have h:=E.affine_smooth D C hM ha₁ hr₁ hμ ha ha0 hs w c
  have hz' := quietAffine_subset b hb c hz
  fin_cases i
  · exact h 12 hz'
  · exact h 13 hz'

theorem affine_H_quiet (w : State X s) (hw : ∀ t : ℝ,a (t•w)=0) (c : Bool) (i : Fin 2) :
    ZeroVariation (quietAffine b) 3 (fun t=>curvaturePair (shots (E.affineHistory D C) w c t) i) := by
  let F:=shots (E.affineHistory D C) w c
  have e:=E.affine_quietVac D C hM ha₁ hr₁ hμ ha ha0 hs w c
  have h:=E.affine_quietSeed D C hM ha₁ hr₁ hμ ha ha0 hs w c
  have h3:=E.affine_stage3_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w hw c
  have h4:=E.affine_stage4_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w hw c
  have hS (i : Fin 2) (z : Vec4) (hz : z∈quietAffine b):=E.affine_H_smooth D C hM ha₁ hr₁ hμ ha ha0 hs w c i hz
  have hProj : ∀ᶠ t in 𝓝 0,∀ z∈quietAffine b,curvaturePair (F t) i (projH4 z)=curvaturePair (F t) i z := by
    filter_upwards [e] with t ht z hz
    fin_cases i
    · exact (ht.proj z hz).2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact (ht.proj z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  apply quiet_propagate (ε:=0) (⟨by norm_num,Real.exp_pos _⟩) (hS i) hProj
  · intro z hz hz0
    have hΩ:=h.Ω.derivative hz
    have q1:=((h.xx.pd_closed (isOpen_cylH4 _ _) 1).derivative hz)
    have q2:=((h.xy.pd_closed (isOpen_cylH4 _ _) 1).derivative hz)
    have hτ:=(E.affine_ricci_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w c 3 h3 hz hz0 0 0).1
    have hR (i j : Fin 4) := (E.affine_ricci_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w c 4 h4 hz hz0 i j).2 0
    have hForce : HasDerivAt (fun t=>stage5ODE_F4 (F t).toStage3 (F t).toStage4 z i) 0 0 := by
      fin_cases i
      · simpa [F,truncStage,pd,one_div,DoubleNullJetData4.toStage3,DoubleNullJetData4.toStage4,stage5ODE_F4,stage4Tau2,projH4_eq_self hz0] using
          (((hΩ.pow 2).const_mul (-2)).fun_mul (hR 2 2)).fun_sub ((hτ.const_mul ((2:ℝ)⁻¹)).fun_mul q1)
      · have hh:=((((h.xy.derivative hz).const_mul 2).fun_mul q1).div (h.xx.derivative hz) (h.posXX z hz).ne')
        simpa [F,truncStage,pd,one_div,DoubleNullJetData4.toStage3,DoubleNullJetData4.toStage4,stage5ODE_F4,stage4Tau2,projH4_eq_self hz0] using
          (((hΩ.pow 2).const_mul (-2)).fun_mul (hR 2 3)).fun_add ((hτ.const_mul ((2:ℝ)⁻¹)).fun_mul (q2.fun_sub hh))
    have hHom (j : Fin 2) := derivative_product_zero ((h.matrix5 i j).derivative hz) (h.matrix5_base i j hz)
      (variation_spec ((hS j z hz).differentiableAt (by norm_num))).differentiableAt
    have hSum : HasDerivAt (fun t=>∑ j : Fin 2,stage5ODE_Mat4 (F t).g22 (F t).g23 (F t).g33 i j z*curvaturePair (F t) j z) 0 0 := by
      simpa only [Fin.sum_univ_two,zero_add,F] using (hHom 0).fun_add (hHom 1)
    have hD : HasDerivAt (fun t=>(∑ j : Fin 2,stage5ODE_Mat4 (F t).g22 (F t).g23 (F t).g33 i j z*curvaturePair (F t) j z)+stage5ODE_F4 (F t).toStage3 (F t).toStage4 z i) 0 0 := by
      simpa using hSum.fun_add hForce
    apply hD.congr_of_eventuallyEq
    filter_upwards [e] with t ht
    exact ht.angular_evolution le_rfl hz hz0 i
  · intro p hp
    let z:=rayPt p 0
    have hz : z∈quietAffine b := rayPt_mem hp ⟨by norm_num,Real.exp_pos _⟩
    apply variation_fixed ((hS i z hz).lower (by norm_num)) 0
    filter_upwards [E.affine_initial_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w hw c p hp] with t ht
    fin_cases i
    · exact ht.2.2.2.2.1
    · exact ht.2.2.2.2.2

theorem affine_H33_quiet (w : State X s) (hw : ∀ t : ℝ,a (t•w)=0) (c : Bool) :
    ZeroVariation (quietAffine b) 3 (fun t=>(shots (E.affineHistory D C) w c t).h33) := by
  let F:=shots (E.affineHistory D C) w c
  have e:=E.affine_quietVac D C hM ha₁ hr₁ hμ ha ha0 hs w c
  have h:=E.affine_quietSeed D C hM ha₁ hr₁ hμ ha ha0 hs w c
  have h3:=E.affine_stage3_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w hw c
  have hH:=E.affine_H_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w hw c
  have hS (z : Vec4) (hz : z∈quietAffine b) : AtSmooth 4 (fun t=>(F t).h33) z :=
    E.affine_smooth D C hM ha₁ hr₁ hμ ha ha0 hs w c 14 (quietAffine_subset b hb c hz)
  have hface (z : Vec4) (hz : z∈quietAffine b) (hz0 : z 0=0) :
      variation (fun t=>(F t).h33) z=0 := by
    have hR:=(E.affine_ricci_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w c 3 h3 hz hz0 0 0).1
    have hΔ:=((h.xx.times h.yy).minus (h.xy.pow 2)).derivative hz
    have h1:=(hH 0).derivative hz
    have h2:=(hH 1).derivative hz
    have he : HasDerivAt (fun t=>(2*((F t).g22 z*(F t).g33 z-(F t).g23 z^2)*
        ricci4 (jetDoubleNullMetric4 (F t).toStage3) z 0 0-(F t).g33 z*(F t).h22 z+
        2*(F t).g23 z*(F t).h23 z)/(F t).g22 z) 0 0 := by
      simpa [F,truncStage,curvaturePair] using (((((hΔ.const_mul 2).fun_mul hR).fun_sub ((h.yy.derivative hz).fun_mul h1)).fun_add
        (((h.xy.derivative hz).const_mul 2).fun_mul h2)).fun_div (h.xx.derivative hz) (h.posXX z hz).ne')
    exact (variation_spec ((hS z hz).differentiableAt (by norm_num))).unique
      (he.congr_of_eventuallyEq (e.mono fun _ ht=>ht.angularTrace le_rfl hz hz0))
  refine ⟨hS,fun z hz=>?_⟩
  have hz' : projH4 z∈quietAffine b:=projH4_mem_cylH4.mpr hz
  have hEq := (variation_spec ((hS z hz).differentiableAt (by norm_num))).unique
    ((variation_spec ((hS (projH4 z) hz').differentiableAt (by norm_num))).congr_of_eventuallyEq
      ((E.affine_quiet_proj D C hM ha₁ hr₁ hμ ha ha0 hs w c 14).mono fun _ ht=>(ht z hz).symm))
  exact hEq.trans (hface _ hz' (projH4_zero z))

end TruthMines.SubextremalKerrHorizonGluing.Correction.EntranceSetup
