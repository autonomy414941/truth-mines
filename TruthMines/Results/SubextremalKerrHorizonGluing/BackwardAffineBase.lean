module

public import TruthMines.Results.SubextremalKerrHorizonGluing.BackwardAffine

/-! The true backward shift agrees with the polynomial affine Kerr reference at zero control. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction

open Superposition Collar OpticalFields Optics Polarization Correction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (b : ℝ) (hb : |b|<1) (s : ℕ) (R : X→L[ℝ] Potentials (s+8))

theorem backwardAffine_base_shift (hs : 24≤s+1) (c : Bool) :
    ∀ z∈cylH4 (affinePatch b c).lo (affinePatch b c).hi,
      (backwardAffine b hb s R (0:State X s) c).b12 z=(affineKerr6 b hb c).b12 z ∧
      (backwardAffine b hb s R (0:State X s) c).b13 z=(affineKerr6 b hb c).b13 z := by
  let P:=affinePatch b c
  let F:=backwardAffine b hb s R (0:State X s) c
  let J:=affineKerr6 b hb c
  have hF:=((backwardAffine_spec b hb s R (r:=3) le_rfl hs).2.self_of_nhds).1 c
  have hJ:=affineKerr6_cd b hb c 3 P.lo P.hi
  have hpos (w : Vec4) (_ : w∈cylH4 P.lo P.hi) :=
    affineKerr_positive b hb c (affineKerrW2 b hb c) w
  have h1 : (1:ℝ)∈Ioo P.lo P.hi := by
    refine ⟨by norm_num [P,affinePatch,affinePulsePatch],?_⟩
    change 1<Real.exp (unitKerrKappa b*(3/2-1))
    exact Real.one_lt_exp_iff.mpr (by have hκ:=unitKerrKappa_pos hb;linarith)
  have hseed (z : Vec4) (hz : z∈cylH4 P.lo P.hi) :
      F.Ω₀ z=J.Ω₀ z ∧ F.g22 z=J.g22 z ∧ F.g23 z=J.g23 z ∧ F.g33 z=J.g33 z := by
    have hz' : projH4 z∈cylH4 P.lo P.hi:=projH4_mem_cylH4.mpr hz
    obtain ⟨h0,h1,h2,h3⟩:=hF.seed z
    have hc : (unitKerrVacJet b hb c).Ω₀ (affineCut z)=1 := by
      rw [unitKerrVacJet_Ω₀_eq]
      simp [kerrExpWeight,affineCut]
    obtain ⟨hl,hm,hn⟩:=unitKerrVacJet_g_eq b hb c (affineCut z)
    refine ⟨?_,?_,?_,?_⟩
    · simpa [F,J,IncomingCut.initial,affineOptical,affineKerr6,affineStationary,hc] using h0
    · change F.g22 z=(unitKerrVacJet b hb c).g22 (affineCut z)
      rw [hl]
      simpa [F,IncomingCut.initial,affineOptical,projH4_idem,affineMetric_zero b hb s c R 0 hz',referenceComponent,angle,affineCut] using h1
    · change F.g23 z=(unitKerrVacJet b hb c).g23 (affineCut z)
      rw [hm]
      simpa [F,IncomingCut.initial,affineOptical,projH4_idem,affineMetric_zero b hb s c R 1 hz',referenceComponent,angle,affineCut] using h2
    · change F.g33 z=(unitKerrVacJet b hb c).g33 (affineCut z)
      rw [hn]
      simpa [F,IncomingCut.initial,affineOptical,projH4_idem,affineMetric_zero b hb s c R 2 hz',referenceComponent,angle,affineCut] using h3
  refine unique_stage1_from_seed (W:=cylH4 P.lo P.hi) (v₀:=affineTerminal b)
    (isOpen_cylH4 _ _) Subset.rfl (fun _ hz=>projH4_mem_cylH4.mpr hz)
    (fun _ hz _ ht=>rayToZ4_mem_cylH4 (affineTerminal_mem b hb c) ht hz) hF.cd hJ hF.lapse hF.xx hF.det
    (fun w hw=>(hpos w hw).1) (fun w hw=>(hpos w hw).2.1) (fun w hw=>(hpos w hw).2.2)
    hF.proj (affineStationary_proj _ _ _ _) hseed ?_ hF.ricci
    (fun w hw hw0=>(affineKerr6_vacuum b hb c h1 hw hw0).1)
  intro z hz h0 ht
  obtain ⟨e1,e2,_⟩:=hF.start z ⟨hz,h0⟩ ht
  refine ⟨?_,?_⟩
  · simpa [F,J,referenceShift,IncomingCut.initial,IncomingCut.zeroShift,affineKerr6,affineStationary,
      affineCut,rayPt,angle,div_eq_mul_inv,mul_comm] using e1
  · simpa [F,J,referenceShift,IncomingCut.initial,IncomingCut.zeroShift,affineKerr6,affineStationary,
      affineCut,rayPt,angle,div_eq_mul_inv,mul_comm] using e2

end TruthMines.SubextremalKerrHorizonGluing.Correction
