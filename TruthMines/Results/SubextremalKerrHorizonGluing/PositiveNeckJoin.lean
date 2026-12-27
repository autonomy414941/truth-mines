module
public import TruthMines.Results.SubextremalKerrHorizonGluing.VacuumPaste
public import TruthMines.Results.SubextremalKerrHorizonGluing.NativeHistory

/-! A positive affine cut yields one genuine vacuum jet across the entire neck. -/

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

def lateHi (b α : ℝ) := 20+3/2-affineTime (unitKerrKappa b) α

def lateTerminal (b α : ℝ) := lateHi b α-1/4

lemma neckV_time {κ α : ℝ} (hκ : κ≠0) (hα : 0<α) (t : ℝ) :
    neckV κ α t=killingTime κ (t-20+affineTime κ α) := by
  unfold neckV killingTime affineTime
  rw [show κ*(t-20+(1+Real.log α/κ)-1)=Real.log α+κ*(t-20) by field_simp [hκ];ring]
  rw [Real.exp_add,Real.exp_log hα]

include hb in
lemma lateHi_large {α : ℝ} (hα : 0<α) (ha : α<killingTime (unitKerrKappa b) 0) :
    21<lateHi b α := by
  have hκ:=unitKerrKappa_pos hb
  have hlog:=Real.log_lt_log hα ha
  rw [killingTime,Real.log_exp] at hlog
  have hh : Real.log α/(unitKerrKappa b)< -1 := (div_lt_iff₀ hκ).mpr (by linarith [hlog])
  unfold lateHi affineTime
  linarith

include hb in
lemma lateMap {α : ℝ} (hα : 0<α) :
    MapsTo (neckV (unitKerrKappa b) α) (Ioo (39/2:ℝ) (lateHi b α))
      (Ioo (-1) (killingTime (unitKerrKappa b) (3/2))) := by
  intro t ht
  have hκ:=unitKerrKappa_pos hb
  rw [neckV_time hκ.ne' hα]
  refine ⟨lt_trans (by norm_num) (Real.exp_pos _),?_⟩
  apply Real.exp_lt_exp.mpr
  apply mul_lt_mul_of_pos_left _ hκ
  have hl:=ht.2
  unfold lateHi at hl
  linarith

def lateHistory (x : State X s) (c : Bool) : DoubleNullJetData4 :=
  gaugeJet (a x)⁻¹ (neckV (unitKerrKappa b) (a x)) (E.affineHistory D C x c)

def joinedHistory (x : State X s) (c : Bool) : DoubleNullJetData4 :=
  spliceJet 20 (E.fullHistory D C x c) (E.lateHistory D C x c)

lemma neck_lapse_weight {κ α t : ℝ} (hκ : 0<κ) (hα : 0<α) :
    Real.sqrt (deriv (neckV κ α) t)* (Real.sqrt α⁻¹*(1/Real.sqrt κ))=
      Real.exp (κ/2*(t-20)) := by
  rw [(neckV_deriv κ α t).deriv,neckV]
  rw [Real.sqrt_mul hκ.le,Real.sqrt_mul hα.le,Real.sqrt_inv]
  have hq : Real.sqrt (Real.exp (κ*(t-20)))=Real.exp (κ/2*(t-20)) := by
    rw [show Real.exp (κ*(t-20))=(Real.exp (κ/2*(t-20)))^2 by rw [pow_two,←Real.exp_add];congr 1;ring,
      Real.sqrt_sq (Real.exp_pos _).le]
  rw [hq]
  field_simp [(Real.sqrt_pos.mpr hκ).ne',(Real.sqrt_pos.mpr hα).ne']

theorem late_neck_seed {k : ℕ} (hM : 0≤M₁) (ha₁ : |a₁|≤M₁) (hr₁ : kerrOuterHorizonRadius M₁ a₁<r₁)
    (hμ : 0<μ) (ha : ContDiff ℝ ∞ a) (ha0 : a 0=0) (hk : 3≤k) (hs : k+21≤s+1) :
    ∀ᶠ x in 𝓝 0,0<a x→∀ c,∀ z∈cylH4 (39/2) 21,
      (E.fullHistory D C x c).Ω₀ z=(E.lateHistory D C x c).Ω₀ z ∧
      (E.fullHistory D C x c).g22 z=(E.lateHistory D C x c).g22 z ∧
      (E.fullHistory D C x c).g23 z=(E.lateHistory D C x c).g23 z ∧
      (E.fullHistory D C x c).g33 z=(E.lateHistory D C x c).g33 z := by
  have hP:=E.fullOptical_pair D C hM ha₁ hr₁ ha ha0 hk hs
  filter_upwards [(E.fullHistory_spec D C hM ha₁ hr₁ hμ ha ha0 hk hs).2,
    (E.affineHistory_spec D C hM ha₁ hr₁ hμ ha ha0 hk hs).2,E.neck_optical_same D C ha ha0] with x hF hA hN hx c z hz
  let f:=neckV (unitKerrKappa b) (a x)
  let w:=generatorChange f z
  have h0:=(hF.1 c).optical_same (hP.geo c) z
  have h1:=(hA.1 c).optical_same ((affineOptical_pair b hb s R).geo c) w
  obtain ⟨e0,e1,e2⟩:=hN c z hz
  refine ⟨?_,?_,?_,?_⟩
  · change (E.fullHistory D C x c).Ω₀ z=Real.sqrt (deriv f (z 1))*(Real.sqrt (a x)⁻¹*(E.affineHistory D C x c).Ω₀ w)
    have hL : (E.fullHistory D C x c).Ω₀ z=(D.assembled C c).Ω x z := h0.1
    -- Use the two actual optical values, then the exact neck Jacobian weight.
    have eL : (E.affineHistory D C x c).Ω₀ w=(affineOptical b hb s R c).Ω x w := h1.1
    rw [eL,e2,neck_lapse_weight (unitKerrKappa_pos hb) hx, hL,e0]
    rfl
  · exact (congrFun h0.2 0).trans ((e1 0).trans (congrFun h1.2 0).symm)
  · exact (congrFun h0.2 1).trans ((e1 1).trans (congrFun h1.2 1).symm)
  · exact (congrFun h0.2 2).trans ((e1 2).trans (congrFun h1.2 2).symm)

theorem late_neck_incoming {k : ℕ} (hM : 0≤M₁) (ha₁ : |a₁|≤M₁) (hr₁ : kerrOuterHorizonRadius M₁ a₁<r₁)
    (hμ : 0<μ) (ha : ContDiff ℝ ∞ a) (ha0 : a 0=0) (hk : 3≤k) (hs : k+21≤s+1) :
    ∀ᶠ x in 𝓝 0,0<a x→a x<killingTime (unitKerrKappa b) 0→∀ c,∀ z∈cylH4 (39/2) 21,z 0=0→z 1=20→
      let J:=E.fullHistory D C x c; let K:=E.lateHistory D C x c
      J.b12 z=K.b12 z ∧ J.b13 z=K.b13 z ∧ J.k22 z=K.k22 z ∧ J.k23 z=K.k23 z ∧
      J.k33 z=K.k33 z ∧ J.w1 z=K.w1 z ∧ J.h22 z=K.h22 z ∧ J.h23 z=K.h23 z ∧ J.w2 z=K.w2 z := by
  filter_upwards [(E.affineHistory_spec D C hM ha₁ hr₁ hμ ha ha0 hk hs).2] with x hA hx hx' c z hz hz0 hz1
  let α:=a x
  let κ:=unitKerrKappa b
  let f:=neckV κ α
  let w:=generatorChange f z
  let J:=E.fullHistory D C x c
  let A:=E.affineHistory D C x c
  have hκ : 0<κ:=unitKerrKappa_pos hb
  have hw1 : w 1=α:=by simp [w,f,neckV,hz1]
  have hw0 : w 0=0:=by simp [w,generatorChange,hz0]
  have hw : w∈(affinePatch b c).face := by
    refine ⟨⟨⟨?_,?_⟩,by simpa [w,generatorChange] using hz.2⟩,hw0⟩
    · rw [hw1];exact lt_trans (by norm_num [affinePatch,affinePulsePatch]) hx
    · rw [hw1]
      exact hx'.trans (Real.exp_lt_exp.mpr (by nlinarith [unitKerrKappa_pos hb]))
  have hZ : rayPt (angle w) 20=z := by ext i;fin_cases i<;>simp [rayPt,angle,w,generatorChange,hz0,hz1]
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8⟩:=(hA.1 c).start w hw hw1
  change A.b12 w=κ⁻¹*J.b12 (rayPt (angle w) 20) at e0
  change A.b13 w=κ⁻¹*J.b13 (rayPt (angle w) 20) at e1
  change A.k22 w=α*J.k22 (rayPt (angle w) 20) at e2
  change A.k23 w=α*J.k23 (rayPt (angle w) 20) at e3
  change A.k33 w=α*J.k33 (rayPt (angle w) 20) at e4
  change A.w1 w=α*J.w1 (rayPt (angle w) 20) at e5
  change A.h22 w=α^2*J.h22 (rayPt (angle w) 20) at e6
  change A.h23 w=α^2*J.h23 (rayPt (angle w) 20) at e7
  change A.w2 w=α^2*J.w2 (rayPt (angle w) 20) at e8
  rw [hZ] at e0 e1 e2 e3 e4 e5 e6 e7 e8
  have hd : deriv f (z 1)=κ*α:=by rw [(neckV_deriv κ α (z 1)).deriv,hz1];simp [f,neckV]
  change J.b12 z=(gaugeJet α⁻¹ f A).b12 z ∧ J.b13 z=(gaugeJet α⁻¹ f A).b13 z ∧
    J.k22 z=(gaugeJet α⁻¹ f A).k22 z ∧ J.k23 z=(gaugeJet α⁻¹ f A).k23 z ∧
    J.k33 z=(gaugeJet α⁻¹ f A).k33 z ∧ J.w1 z=(gaugeJet α⁻¹ f A).w1 z ∧
    J.h22 z=(gaugeJet α⁻¹ f A).h22 z ∧ J.h23 z=(gaugeJet α⁻¹ f A).h23 z ∧ J.w2 z=(gaugeJet α⁻¹ f A).w2 z
  simp only [gaugeJet,generatorJet,scaleUJetData4,hd,show generatorChange f z=w from rfl,
    e0,e1,e2,e3,e4,e5,e6,e7,e8]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> field_simp [show α≠0 from hx.ne',hκ.ne'] <;> ring

theorem joined_history_spec {k : ℕ} (hM : 0≤M₁) (ha₁ : |a₁|≤M₁) (hr₁ : kerrOuterHorizonRadius M₁ a₁<r₁)
    (hμ : 0<μ) (ha : ContDiff ℝ ∞ a) (ha0 : a 0=0) (hk : 3≤k) (hs : k+21≤s+1) :
    ∀ᶠ x in 𝓝 0,0<a x→a x<killingTime (unitKerrKappa b) 0→
      (∀ c,Einstein (⟨c,-4-D.δL/2,lateHi b (a x)⟩:Patch) k (E.joinedHistory D C x c)) ∧
      Compatible (-4-D.δL/2) (lateHi b (a x)) (E.joinedHistory D C x) ∧
      (∀ c,JetDataEqOn4 (cylH4 (-4-D.δL/2) (41/2)) (E.joinedHistory D C x c) (E.fullHistory D C x c)) ∧
      (∀ c,JetDataEqOn4 (cylH4 (39/2) (lateHi b (a x))) (E.joinedHistory D C x c) (E.lateHistory D C x c)) := by
  filter_upwards [(E.fullHistory_spec D C hM ha₁ hr₁ hμ ha ha0 hk hs).2,
    (E.affineHistory_spec D C hM ha₁ hr₁ hμ ha ha0 hk hs).2,
    E.late_neck_seed D C hM ha₁ hr₁ hμ ha ha0 hk hs,E.late_neck_incoming D C hM ha₁ hr₁ hμ ha ha0 hk hs] with x hF hA hS hI hx hx'
  let l:=-4-D.δL/2
  let u:=lateHi b (a x)
  let f:=neckV (unitKerrKappa b) (a x)
  have he : 21<u:=lateHi_large (hb:=hb) hx hx'
  have hmap:=lateMap (hb:=hb) hx
  have hJ (c : Bool) : Einstein (⟨c,l,20+1/2⟩:Patch) k (E.fullHistory D C x c) :=
    (hF.1 c).toEinstein.restrict (cylinder_subset le_rfl (by norm_num))
  have hK (c : Bool) : Einstein (⟨c,20-1/2,u⟩:Patch) k (E.lateHistory D C x c) :=
    (hA.1 c).toEinstein.expGauge (κ:=unitKerrKappa b) (lam:=a x) (μ:=(a x)⁻¹) (v:=0) hk
      (unitKerrKappa_pos hb) hx (inv_pos.mpr hx) (by simpa only [show (20-1/2:ℝ)=39/2 by norm_num,u,affinePatch,affinePulsePatch] using hmap)
  have hEq (c : Bool) : JetDataEqOn4 (cylH4 (20-1/2) (20+1/2)) (E.fullHistory D C x c) (E.lateHistory D C x c) := by
    let P : Patch:=⟨c,20-1/2,20+1/2⟩
    have hL' := (hJ c).restrict (Q:=P) (cylinder_subset (by dsimp [P,l];linarith [D.δLpos]) le_rfl)
    have hR' := (hK c).restrict (Q:=P) (cylinder_subset le_rfl (by dsimp [P];linarith))
    refine unique_doubleNullJet_on_ray_open (W:=cylH4 P.lo P.hi) (v₀:=20)
      (isOpen_cylH4 _ _) Subset.rfl (fun _ hz=>projH4_mem_cylH4.mpr hz)
      (fun _ hz _ ht=>rayToZ4_mem_cylH4 (by norm_num [P]) ht hz)
      (hL'.cd.of_le hk) (hR'.cd.of_le hk) hL'.lapse hL'.xx hL'.det hR'.lapse hR'.xx hR'.det
      hL'.proj hR'.proj ?_ ?_ hL'.ricci hR'.ricci hL'.normal hR'.normal
    · intro z hz
      exact hS hx c z (cylinder_subset (by norm_num [P]) (by norm_num [P]) hz)
    · intro z hz hz0 hz1
      exact hI hx hx' c z (cylinder_subset (by norm_num [P]) (by norm_num [P]) hz) hz0 hz1
  have hCL : Compatible l (20+1/2) (E.fullHistory D C x) :=
    ⟨fun c z hz=>hF.2.turn c z (cylinder_subset le_rfl (by norm_num) hz),
      fun z hz=>hF.2.stereo z ⟨cylinder_subset le_rfl (by norm_num) hz.1,hz.2⟩⟩
  have hCR : Compatible (20-1/2) u (E.lateHistory D C x) :=
    (hA.2.scaleU (a x)⁻¹).generator (by simpa only [show (20-1/2:ℝ)=39/2 by norm_num,u] using hmap)
  exact ⟨fun c=>Einstein.splice (by norm_num : (0:ℝ)<1/2) (hJ c) (hK c) (hEq c),
    Compatible.splice (by norm_num : (0:ℝ)<1/2) hCL hCR,
    fun c=>by simpa only [show (20+1/2:ℝ)=41/2 by norm_num,l,joinedHistory] using splice_eq_left (l:=l) (u:=u) (by norm_num : (0:ℝ)<1/2) (hEq c),
    fun c=>by simpa only [show (20-1/2:ℝ)=39/2 by norm_num,u,joinedHistory] using splice_eq_right (u:=u) (by norm_num : (0:ℝ)<1/2) (hEq c)⟩

end TruthMines.SubextremalKerrHorizonGluing.Correction.EntranceSetup
