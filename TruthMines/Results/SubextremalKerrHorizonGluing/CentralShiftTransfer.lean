module
public import TruthMines.Results.SubextremalKerrHorizonGluing.CentralControlAssembly
public import TruthMines.Results.SubextremalKerrHorizonGluing.VacuumGauge

/-! The exact nonlinear central moment transports the incoming physical shift,
with independent length and normal-coordinate normalizations at the two ends. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition Optics Polarization Correction Pulse TruthMines.BlackHoleUniqueness

structure OpticalSameAt (J K : DoubleNullJetData4) (z : Vec4) : Prop where
  lapse : J.Ω₀=ᶠ[𝓝 z] K.Ω₀
  xx : J.g22 z=K.g22 z
  xy : J.g23 z=K.g23 z
  yy : J.g33 z=K.g33 z

namespace OpticalSameAt

variable {J K : DoubleNullJetData4} {z : Vec4}

theorem torsion_eq (h : OpticalSameAt J K z)
    (hB : J.b12 z=K.b12 z ∧ J.b13 z=K.b13 z) :
    torsionPair J z=torsionPair K z := by
  have hQ : (opticalBase J).q=ᶠ[𝓝 z] (opticalBase K).q :=
    h.lapse.mono fun w hw=>by simp [Base.q,opticalBase,hw]
  have hlog (i : Fin 4) : (opticalBase J).logD i z=(opticalBase K).logD i z := by
    rw [Base.logD,Base.logD,pderiv4_eq_of_eventuallyEq hQ,hQ.eq_of_nhds]
  apply Prod.ext
  · simp only [torsionPair,Base.torsion]
    rw [hlog 2]
    simp [stage1P2,opticalBase,h.lapse.eq_of_nhds,h.xx,h.xy,hB.1,hB.2]
  · simp only [torsionPair,Base.torsion]
    rw [hlog 3]
    simp [stage1P3,opticalBase,h.lapse.eq_of_nhds,h.xy,h.yy,hB.1,hB.2]

theorem shift_eq (h : OpticalSameAt J K z) (hΩ : J.Ω₀ z≠0)
    (hd : J.g22 z*J.g33 z-(J.g23 z)^2≠0)
    (he : torsionPair J z=torsionPair K z) :
    J.b12 z=K.b12 z ∧ J.b13 z=K.b13 z :=
  physicalTorsion_injective_local h.lapse h.xx h.xy h.yy (Real.exp_ne_zero _) hΩ hd he

theorem of_open {W : Set Vec4} (hW : IsOpen W) (hz : z∈W)
    (h : ∀ w∈W,J.Ω₀ w=K.Ω₀ w ∧ J.g22 w=K.g22 w ∧ J.g23 w=K.g23 w ∧ J.g33 w=K.g33 w) :
    OpticalSameAt J K z := by
  have hmem : ∀ᶠ w in 𝓝 z,w∈W := hW.mem_nhds hz
  exact ⟨hmem.mono fun w hw=>(h w hw).1,(h z hz).2.1,(h z hz).2.2.1,(h z hz).2.2.2⟩

end OpticalSameAt

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s n r : ℕ}
    {P Q : Patch} {J K U : DoubleNullJetData4}

theorem central_shift_transfer (W : WindowPack X s n) (a : X→ℝ) (C : Bool→Data X) (c : Bool) (x : X)
    (hU : Einstein ⟨c,-2,15⟩ r U) (hJ : Einstein P r J) (hr : 3≤r)
    (hbase : opticalBase U=W.centralBase a C c x)
    {σ ν : ℝ} (hσ : 0<σ) (hν : 0<ν) {p : Pt2} (hp : normSq2 p<4)
    (hJL : rayPt p (-1)∈cylH4 P.lo P.hi)
    (hL : OpticalSameAt (lengthScaleJet σ U) (scaleUJetData4 ν J) (rayPt p (-1)))
    (hR : OpticalSameAt (lengthScaleJet σ U) K (rayPt p 14))
    (hB : U.b12 (rayPt p (-1))=ν*J.b12 (rayPt p (-1)) ∧
      U.b13 (rayPt p (-1))=ν*J.b13 (rayPt p (-1)))
    (hM : W.fullMoment a C c x (-1) 14 p=torsionPair K (rayPt p 14)-torsionPair J (rayPt p (-1))) :
    U.b12 (rayPt p 14)=K.b12 (rayPt p 14) ∧ U.b13 (rayPt p 14)=K.b13 (rayPt p 14) := by
  have hzL : rayPt p (-1)∈cylH4 (-2) 15 := rayPt_mem hp (by norm_num)
  have hzR : rayPt p 14∈cylH4 (-2) 15 := rayPt_mem hp (by norm_num)
  have htr (z : Vec4) (hz : z∈cylH4 (-2) 15) : (W.centralBase a C c x).tr 1 z=1 := by
    apply W.centralBase_trace
    intro i
    fin_cases i
    · change DifferentiableAt ℝ (W.centralBase a C c x).l z
      rw [←hbase]
      exact (hU.cd.hg22.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz)).differentiableAt (by simp; omega)
    · change DifferentiableAt ℝ (W.centralBase a C c x).m z
      rw [←hbase]
      exact (hU.cd.hg23.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz)).differentiableAt (by simp; omega)
    · change DifferentiableAt ℝ (W.centralBase a C c x).n z
      rw [←hbase]
      exact (hU.cd.hg33.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz)).differentiableAt (by simp; omega)
  have hSL : torsionPair (lengthScaleJet σ U) (rayPt p (-1))=torsionPair (scaleUJetData4 ν J) (rayPt p (-1)) :=
    hL.torsion_eq (by simpa [lengthScaleJet,scaleUJetData4] using hB)
  rw [normalized_torsion_lengthScale (hU.opticalChart hr) hσ hzL] at hSL
  have heJ : torsionPair (scaleUJetData4 ν J) (rayPt p (-1))=torsionPair J (rayPt p (-1)) :=
    physicalTorsion_scaleU (hJ.opticalChart hr) hν hJL density
  rw [heJ] at hSL
  have he := W.central_shift_difference (l:= -1) (r:=14) c x hU hr hbase htr (by norm_num) (by norm_num) (by norm_num) hp
  change _=torsionPair U (rayPt p 14)-torsionPair U (rayPt p (-1)) at he
  rw [hM,hSL] at he
  have hSR : torsionPair U (rayPt p 14)=torsionPair K (rayPt p 14) := by
    simpa only [sub_add_cancel] using (congrArg (fun y=>y+torsionPair J (rayPt p (-1))) he).symm
  have hUS := hU.lengthScale hr hσ
  have heR : torsionPair (lengthScaleJet σ U) (rayPt p 14)=torsionPair K (rayPt p 14) := by
    rw [normalized_torsion_lengthScale (hU.opticalChart hr) hσ hzR,hSR]
  exact hR.shift_eq (hUS.lapse _ hzR).ne' (hUS.det _ hzR).ne' heR

end TruthMines.SubextremalKerrHorizonGluing.Collar
