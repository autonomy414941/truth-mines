module
public import TruthMines.Results.SubextremalKerrHorizonGluing.QuietTransport

/-! The actual affine family has a stationary optical first variation on its early cylinder. -/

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

end TruthMines.SubextremalKerrHorizonGluing.Correction.EntranceSetup
