module
public import TruthMines.Results.SubextremalKerrHorizonGluing.FinalAffineHistory

/-! Identification of the full affine family at zero control with the true polynomial Kerr reference. -/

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

theorem affineHistory_base (hM : 0≤M₁) (ha₁ : |a₁|≤M₁) (hr₁ : kerrOuterHorizonRadius M₁ a₁<r₁)
    (hμ : 0<μ) (ha : ContDiff ℝ ∞ a) (ha0 : a 0=0) (hs : 24≤s+1) (c : Bool) :
    JetDataEqOnStage6_4 (cylH4 (affinePatch b c).lo (affinePatch b c).hi)
      (E.affineHistory D C 0 c) (affineKerr6 b hb c) := by
  let P:=affinePatch b c
  let F:=E.affineHistory D C 0 c
  let J:=affineKerr6 b hb c
  have hF:=((E.affineHistory_spec D C hM ha₁ hr₁ hμ ha ha0 (k:=3) le_rfl hs).2.self_of_nhds).1 c
  have hShift := (E.affine_backward_shift D C hM ha₁ hr₁ hμ ha ha0 (k:=3) le_rfl hs).self_of_nhds c
  have hBack := backwardAffine_base_shift b hb s R hs c
  have h0 : (0:ℝ)∈Ioo P.lo P.hi :=
    ⟨by norm_num [P,affinePatch,affinePulsePatch],Real.exp_pos _⟩
  have h1 : (1:ℝ)∈Ioo P.lo P.hi := by
    refine ⟨by norm_num [P,affinePatch,affinePulsePatch],?_⟩
    change 1<Real.exp (unitKerrKappa b*(3/2-1))
    exact Real.one_lt_exp_iff.mpr (by have hκ:=unitKerrKappa_pos hb;linarith)
  have hJ:=affineKerr6_cd b hb c 3 P.lo P.hi
  have hpos (z : Vec4) (_ : z∈cylH4 P.lo P.hi) := affineKerr_positive b hb c (affineKerrW2 b hb c) z
  have hSeed (z : Vec4) (hz : z∈cylH4 P.lo P.hi) :
      F.Ω₀ z=J.Ω₀ z ∧ F.g22 z=J.g22 z ∧ F.g23 z=J.g23 z ∧ F.g33 z=J.g33 z := by
    have hz' : projH4 z∈cylH4 P.lo P.hi := projH4_mem_cylH4.mpr hz
    obtain ⟨e0,e1,e2,e3⟩:=hF.seed z
    have hc : (unitKerrVacJet b hb c).Ω₀ (affineCut z)=1 := by
      rw [unitKerrVacJet_Ω₀_eq];simp [kerrExpWeight,affineCut]
    obtain ⟨g0,g1,g2⟩:=unitKerrVacJet_g_eq b hb c (affineCut z)
    refine ⟨?_,?_,?_,?_⟩
    · simpa [F,J,IncomingCut.initial,affineOptical,affineKerr6,affineStationary,hc] using e0
    · change F.g22 z=(unitKerrVacJet b hb c).g22 (affineCut z)
      rw [g0]
      simpa [F,IncomingCut.initial,affineOptical,projH4_idem,affineMetric_zero b hb s c R 0 hz',referenceComponent,angle,affineCut] using e1
    · change F.g23 z=(unitKerrVacJet b hb c).g23 (affineCut z)
      rw [g1]
      simpa [F,IncomingCut.initial,affineOptical,projH4_idem,affineMetric_zero b hb s c R 1 hz',referenceComponent,angle,affineCut] using e2
    · change F.g33 z=(unitKerrVacJet b hb c).g33 (affineCut z)
      rw [g2]
      simpa [F,IncomingCut.initial,affineOptical,projH4_idem,affineMetric_zero b hb s c R 2 hz',referenceComponent,angle,affineCut] using e3
  refine unique_doubleNullJet_toStage6_on_ray_open (W:=cylH4 P.lo P.hi) (v₀:=0)
    (isOpen_cylH4 _ _) Subset.rfl (fun _ hz=>projH4_mem_cylH4.mpr hz)
    (fun _ hz _ ht=>rayToZ4_mem_cylH4 h0 ht hz) hF.cd hJ hF.lapse hF.xx hF.det
    (fun w hw=>(hpos w hw).1) (fun w hw=>(hpos w hw).2.1) (fun w hw=>(hpos w hw).2.2)
    hF.proj (affineStationary_proj _ _ _ _) hSeed ?_ hF.ricci
    (fun w hw hw0=>(affineKerr6_vacuum b hb c h1 hw hw0).1)
    (fun w hw hw0=>⟨hF.normal w hw hw0 2 2,hF.normal w hw hw0 2 3,hF.normal w hw hw0 0 1⟩)
    (fun w hw hw0=>?_)
  · intro z hz hz0 hz1
    obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8⟩:=hF.start z ⟨hz,hz0⟩ (hz1.trans ha0.symm)
    obtain ⟨g0,g1⟩:=hShift z hz
    obtain ⟨f0,f1⟩:=hBack z hz
    refine ⟨g0.trans f0,g1.trans f1,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp only [J,affineKerr6,affineStationary,hz1,zero_mul,zero_pow (by decide : (2:ℕ)≠0)] <;>
      first
      | simpa [F,IncomingCut.initial,affineIncoming,IncomingCut.affineFrom,ha0] using e2
      | simpa [F,IncomingCut.initial,affineIncoming,IncomingCut.affineFrom,ha0] using e3
      | simpa [F,IncomingCut.initial,affineIncoming,IncomingCut.affineFrom,ha0] using e4
      | simpa [F,IncomingCut.initial,affineIncoming,IncomingCut.affineFrom,ha0] using e5
      | simpa [F,IncomingCut.initial,affineIncoming,IncomingCut.affineFrom,ha0] using e6
      | simpa [F,IncomingCut.initial,affineIncoming,IncomingCut.affineFrom,ha0] using e7
      | simpa [F,IncomingCut.initial,affineIncoming,IncomingCut.affineFrom,ha0] using e8
  · have h := affineKerr6_vacuum b hb c h1 hw hw0
    exact ⟨h.2.1 2 2 (by decide) (by decide),h.2.1 2 3 (by decide) (by decide),h.2.2⟩

end TruthMines.SubextremalKerrHorizonGluing.Correction.EntranceSetup
