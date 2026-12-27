module
public import TruthMines.Results.SubextremalKerrHorizonGluing.EntrancePhysical
public import TruthMines.Results.SubextremalKerrHorizonGluing.UnitEndCollar
public import TruthMines.Results.SubextremalKerrHorizonGluing.PhysicalEndpointMaps

/-! One physical auxiliary null-coordinate system on the whole corrected characteristic bridge. -/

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

def physicalOffset (b α : ℝ) := 81/4-affineTime (unitKerrKappa b) α

def physicalTime (b α σ t : ℝ) := σ⁻¹*t+physicalOffset b α

def physicalLo (b α σ l : ℝ) := σ*(l-physicalOffset b α)

def physicalHistory (σ : ℝ) (x : State X s) (c : Bool) : DoubleNullJetData4 :=
  lengthScaleJet σ (gaugeJet (a x*endNormal b) (physicalTime b (a x) σ) (E.joinedHistory D C x c))

lemma physicalTime_lo {b α σ l : ℝ} (hσ : 0<σ) :
    physicalTime b α σ (physicalLo b α σ l)=l := by
  unfold physicalTime physicalLo
  field_simp [hσ.ne'];ring

lemma physicalTime_hi {b α σ : ℝ} (hσ : 0<σ) :
    physicalTime b α σ (σ*(5/4))=lateHi b α := by
  unfold physicalTime physicalOffset lateHi
  field_simp [hσ.ne'];ring

lemma physicalTime_deriv (b α σ t : ℝ) : deriv (physicalTime b α σ) t=σ⁻¹ :=
  affineTime_deriv _ _ _

lemma physicalTime_maps {b α σ l : ℝ} (hσ : 0<σ) :
    MapsTo (physicalTime b α σ) (Ioo (physicalLo b α σ l) (σ*(5/4))) (Ioo l (lateHi b α)) := by
  intro t ht
  have hpos : 0<σ⁻¹:=inv_pos.mpr hσ
  have hm : StrictMono (physicalTime b α σ) :=
    fun x y hxy=>add_lt_add_left (mul_lt_mul_of_pos_left hxy hpos) _
  exact ⟨by rw [←physicalTime_lo (b:=b) (α:=α) (l:=l) hσ];exact hm ht.1,
    by rw [←physicalTime_hi (b:=b) (α:=α) hσ];exact hm ht.2⟩

theorem physicalHistory_spec {k : ℕ} (hk : 3≤k) {σ : ℝ} (hσ : 0<σ)
    {x : State X s} (hα : 0<a x)
    (hE : ∀ c,Einstein (⟨c,-4-D.δL/2,lateHi b (a x)⟩:Patch) k (E.joinedHistory D C x c))
    (hC : Compatible (-4-D.δL/2) (lateHi b (a x)) (E.joinedHistory D C x)) :
    (∀ c,Einstein (⟨c,physicalLo b (a x) σ (-4-D.δL/2),σ*(5/4)⟩:Patch) k (E.physicalHistory D C σ x c)) ∧
      Compatible (physicalLo b (a x) σ (-4-D.δL/2)) (σ*(5/4)) (E.physicalHistory D C σ x) := by
  let f:=physicalTime b (a x) σ
  have hmap:=physicalTime_maps (b:=b) (α:=a x) (l:=-4-D.δL/2) hσ
  have hfs : ContDiff ℝ ∞ f:=by unfold f physicalTime;fun_prop
  have hd : deriv f=fun _=>σ⁻¹:=funext (physicalTime_deriv b (a x) σ)
  have hN : 0<a x*endNormal b := mul_pos hα (endNormal_pos b)
  exact ⟨fun c=>((hE c).smoothGauge hk hN hfs (by rw [hd];exact contDiff_const)
    (by rw [hd];intro;exact inv_pos.mpr hσ) hmap).lengthScale hk hσ,
    ((hC.scaleU (a x*endNormal b)).generator hmap).lengthScale σ⟩

theorem physicalHistory_start {σ : ℝ} {x : State X s} (hα : 0<a x) (c : Bool) :
    E.physicalHistory D C σ x c=
      gaugeJet (a x*endNormal b*E.entranceNormal D C) (physicalTime b (a x) σ) (E.entrancePhysical D C σ x c) := by
  let ν:=E.entranceNormal D C
  have hν:=E.entranceNormal_pos D C
  unfold physicalHistory entrancePhysical
  rw [lengthScale_gaugeJet]
  unfold gaugeJet
  rw [scaleU_lengthScale (a x*endNormal b*ν) σ,
    scaleU_comp _ _ (mul_pos (mul_pos hα (endNormal_pos b)) hν)]
  rw [show a x*endNormal b*ν*ν⁻¹=a x*endNormal b by field_simp [show ν≠0 from hν.ne'],scaleU_lengthScale]

theorem physicalHistory_tail_formula {σ : ℝ} (hσ : 0<σ) {x : State X s} (hα : 0<a x) (c : Bool) :
    lengthScaleJet σ (gaugeJet (a x*endNormal b) (physicalTime b (a x) σ) (E.lateHistory D C x c))=
      gaugeJet 1 (fun t=>σ⁻¹*t+0) (lengthScaleJet σ (E.endHistory D C x c)) := by
  let κ:=unitKerrKappa b
  have hκ:=unitKerrKappa_pos hb
  let α:=a x
  let n:=endNormal b
  let f:=physicalTime b α σ
  let g:=neckV κ α
  let p (t : ℝ):=σ⁻¹*t+0
  let h (t : ℝ):=t+1/4
  let j:=killingTime κ
  have hf : Differentiable ℝ f:=by unfold f physicalTime;fun_prop
  have hg : Differentiable ℝ g:=fun t=>(neckV_deriv κ α t).differentiableAt
  have hp : Differentiable ℝ p:=by unfold p;fun_prop
  have hh : Differentiable ℝ h:=by unfold h;fun_prop
  have hj : Differentiable ℝ j:=by unfold j killingTime;fun_prop
  have hfd (t : ℝ) : 0<deriv f t:=by rw [physicalTime_deriv];exact inv_pos.mpr hσ
  have hgd (t : ℝ) : 0<deriv g t:=by rw [(neckV_deriv κ α t).deriv];exact mul_pos hκ (mul_pos hα (Real.exp_pos _))
  have hpd (t : ℝ) : 0<deriv p t:=by rw [affineTime_deriv];exact inv_pos.mpr hσ
  have hhd (t : ℝ) : 0<deriv h t:=by
    have hh' : HasDerivAt h 1 t:=((hasDerivAt_id t).add_const (1/4))
    rw [hh'.deriv];norm_num
  have hjd (t : ℝ) : 0<deriv j t:=by
    rw [show deriv j t=κ*Real.exp (κ*(t-1)) from (by
      unfold j killingTime
      exact ((((hasDerivAt_id t).sub_const 1).const_mul κ).exp).deriv.trans (by simp [id];ring))]
    exact mul_pos hκ (Real.exp_pos _)
  have he : g ∘ f = j ∘ (h ∘ p) := by
    funext t
    change neckV κ α (physicalTime b α σ t)=killingTime κ (σ⁻¹*t+0+1/4)
    rw [neckV_time hκ.ne' hα]
    congr 1
    unfold physicalTime physicalOffset
    ring
  have h0 (A : DoubleNullJetData4) : generatorJet j A=gaugeJet 1 j A := by rw [gaugeJet,scaleUJet_one]
  change lengthScaleJet σ (gaugeJet (α*n) f (gaugeJet α⁻¹ g (E.affineHistory D C x c)))=
    gaugeJet 1 p (lengthScaleJet σ (gaugeJet n h (generatorJet j (E.affineHistory D C x c))))
  rw [gaugeJet_comp (mul_pos hα (endNormal_pos b)) (inv_pos.mpr hα) hf hg hfd hgd,
    show α*n*α⁻¹=n by field_simp [show α≠0 from hα.ne'],
    ←lengthScale_gaugeJet,
    h0,gaugeJet_comp (endNormal_pos b) zero_lt_one hh hj hhd hjd,
    gaugeJet_comp zero_lt_one (by simpa using endNormal_pos b) hp (hj.comp hh) hpd
      (fun t=>by rw [deriv_comp t (hj _) (hh _)];exact mul_pos (hjd _) (hhd _))]
  rw [one_mul,mul_one,he]
  rfl

theorem physicalHistory_late_eq {σ : ℝ} (hσ : 0<σ) {x : State X s} (hα : 0<a x)
    (hJ : ∀ c,JetDataEqOn4 (cylH4 (39/2) (lateHi b (a x))) (E.joinedHistory D C x c) (E.lateHistory D C x c))
    (c : Bool) :
    JetDataEqOn4 (cylH4 (physicalLo b (a x) σ (39/2)) (σ*(5/4)))
      (E.physicalHistory D C σ x c)
      (gaugeJet 1 (fun t=>σ⁻¹*t+0) (lengthScaleJet σ (E.endHistory D C x c))) := by
  rw [←E.physicalHistory_tail_formula D C hσ hα c]
  intro z hz
  let f:=physicalTime b (a x) σ
  have hmap:=physicalTime_maps (b:=b) (α:=a x) (l:=39/2) hσ
  have hw : generatorChange f z∈cylH4 (39/2) (lateHi b (a x)):=
    ⟨by simpa [generatorChange] using hmap hz.1,by simpa using hz.2⟩
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18⟩:=hJ c (generatorChange f z) hw
  simp only [physicalHistory,lengthScaleJet,gaugeJet,generatorJet,scaleUJetData4,
    show physicalTime b (a x) σ=f from rfl,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18]
  trivial

end TruthMines.SubextremalKerrHorizonGluing.Correction.EntranceSetup
