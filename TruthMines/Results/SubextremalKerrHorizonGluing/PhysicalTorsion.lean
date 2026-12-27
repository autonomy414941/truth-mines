module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CentralGlobalCut
public import TruthMines.Results.SubextremalKerrHorizonGluing.PhysicalMetricScale

/-!
# Physical torsion covector and exact reconstruction of the shift

The normalized shift primitive has the ordinary covector transformation
law, including the derivative of the scalar lapse. Matching both
components is equivalent to matching the physical shift whenever the
angular metric and density are positive.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Matrix Finset
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
open Superposition Collar Pulse Correction TruthMines.BlackHoleUniqueness

def physicalTorsion (J : DoubleNullJetData4) (r : Vec4→ℝ) (z : Vec4) : Pt2 :=
  let A := opticalBase J
  (A.torsion r 2 (stage1P2 J) z,A.torsion r 3 (stage1P3 J) z)

lemma stage1P_stereo (J : DoubleNullJetData4) {z : Vec4}
    (hz : (z 2)^2+(z 3)^2≠0) :
    let w:=stereoTransition4 z
    let A:=stereoPullbackJetData4 J
    stage1P2 A z=stereoJac22 z*stage1P2 J w+stereoJac23 z*stage1P3 J w ∧
    stage1P3 A z=stereoJac23 z*stage1P2 J w+stereoJac33 z*stage1P3 J w := by
  constructor <;> simp [stage1P2,stage1P3,stereoPullbackJetData4,stereoPullSym22,
    stereoPullSym23,stereoPullSym33,stereoPullVec2,stereoPullVec3,stereoJac22,stereoJac23,stereoJac33,
    stereoInvJac22,stereoInvJac23,stereoInvJac33] <;> field_simp [hz] <;> ring

theorem physicalTorsion_stereo {lo hi : ℝ} {J K : DoubleNullJetData4}
    (hJ : (opticalBase J).Chart (cylH4 lo hi)) (hK : (opticalBase K).Chart (cylH4 lo hi))
    (hcomp : JetDataEqOn4 (annulusCylH4 lo hi (1/4)) J (stereoPullbackJetData4 K))
    {r q : Vec4→ℝ} {z : Vec4} (hz : z∈annulusCylH4 lo hi (1/4))
    (hr : r z=q (stereoTransition4 z)) :
    physicalTorsion J r z=covectorPull (angle z) (physicalTorsion K q (stereoTransition4 z)) := by
  let V:=annulusCylH4 lo hi (1/4)
  let A:=opticalBase J
  let B:=opticalBase K
  let w:=stereoTransition4 z
  have hρ (z : Vec4) (hz : z∈V) : (z 2)^2+(z 3)^2≠0 := ne_of_gt (by linarith [hz.2])
  have hA := hJ.mono (isOpen_annulusCylH4 _ _ _) (fun _ hw=>hw.1 : V⊆cylH4 lo hi)
  have hmap : MapsTo stereoTransition4 V (cylH4 lo hi) :=
    fun _ hw=>(stereoTransition4_mem_cylH4_of_annulus hw).1
  have hcd : ContDiffOn ℝ 3 stereoTransition4 V := contDiffOn_stereoTransition4.mono hρ
  have hΩ : EqOn A.Ω (fun w=>B.Ω (stereoTransition4 w)) V := fun w hw=>(hcomp w hw).1
  have hX := hA.logD_pullback hK hmap hcd hΩ hz 2
  have hY := hA.logD_pullback hK hmap hcd hΩ hz 3
  rw [jacobianMat4_stereoTransition4 (hρ z hz)] at hX hY
  simp [Fin.sum_univ_four,stereoJac22,stereoJac23,stereoJac33,← mul_comm] at hX hY
  obtain ⟨e0,e1,e2,e3,e4,e5,_⟩ := hcomp z hz
  obtain ⟨hP,hQ⟩ := stage1P_stereo K (hρ z hz)
  have hP' : stage1P2 J z=stage1P2 (stereoPullbackJetData4 K) z := by simp [stage1P2,e1,e2,e4,e5]
  have hQ' : stage1P3 J z=stage1P3 (stereoPullbackJetData4 K) z := by simp [stage1P3,e2,e3,e4,e5]
  have hX' : A.logD 2 z=stereoJac2D11 (angle z)*B.logD 2 w+stereoJac2D12 (angle z)*B.logD 3 w := by
    simpa [stereoJac2D11,stereoJac2D12,angle,normSq2,w,mul_comm] using hX
  have hY' : A.logD 3 z=stereoJac2D12 (angle z)*B.logD 2 w-stereoJac2D11 (angle z)*B.logD 3 w := by
    have he : stereoJac2D11 (angle z)= -((z 2)^2-(z 3)^2)/((z 2)^2+(z 3)^2)^2 := by
      simp [stereoJac2D11,angle,normSq2] <;> ring
    rw [he]
    convert hY using 1 <;> simp [A,B,w,stereoJac2D12,angle,normSq2] <;> ring
  have hJ22 : stereoJac22 z=stereoJac2D11 (angle z) := rfl
  have hJ23 : stereoJac23 z=stereoJac2D12 (angle z) := rfl
  have hJ33 : stereoJac33 z= -stereoJac2D11 (angle z) := by
    unfold stereoJac33 stereoJac2D11 angle normSq2
    ring
  rw [hJ22,hJ23] at hP
  rw [hJ23,hJ33] at hQ
  apply Prod.ext
  · change A.torsion r 2 (stage1P2 J) z=
      stereoJac2D11 (angle z)*B.torsion q 2 (stage1P2 K) w+
      stereoJac2D12 (angle z)*B.torsion q 3 (stage1P3 K) w
    rw [Base.torsion,Base.torsion,Base.torsion,hP',hP,hX']
    rw [hΩ hz,hr]
    dsimp [w]
    ring
  · change A.torsion r 3 (stage1P3 J) z=
      stereoJac2D12 (angle z)*B.torsion q 2 (stage1P2 K) w-
      stereoJac2D11 (angle z)*B.torsion q 3 (stage1P3 K) w
    rw [Base.torsion,Base.torsion,Base.torsion,hQ',hQ,hY']
    rw [hΩ hz,hr]
    dsimp [w]
    ring

theorem physicalTorsion_injective {J K : DoubleNullJetData4} {z : Vec4} {r : Vec4→ℝ}
    (hA : opticalBase J=opticalBase K) (hr : r z≠0) (hΩ : J.Ω₀ z≠0)
    (hd : J.g22 z*J.g33 z-(J.g23 z)^2≠0)
    (he : physicalTorsion J r z=physicalTorsion K r z) :
    J.b12 z=K.b12 z ∧ J.b13 z=K.b13 z := by
  have h0 : J.Ω₀ z=K.Ω₀ z := congrArg (fun A:Base=>A.Ω z) hA
  have h1 : J.g22 z=K.g22 z := congrArg (fun A:Base=>A.l z) hA
  have h2 : J.g23 z=K.g23 z := congrArg (fun A:Base=>A.m z) hA
  have h3 : J.g33 z=K.g33 z := congrArg (fun A:Base=>A.n z) hA
  have hx : stage1P2 J z=stage1P2 K z := by
    have h := congrArg Prod.fst he
    simp only [physicalTorsion,Base.torsion] at h
    rw [← hA] at h
    have h' := mul_left_cancel₀ hr h
    have h'' := add_right_cancel h'
    change _/(4*(J.Ω₀ z)^2)=_/(4*(J.Ω₀ z)^2) at h''
    field_simp [hΩ] at h''
    exact h''
  have hy : stage1P3 J z=stage1P3 K z := by
    have h := congrArg Prod.snd he
    simp only [physicalTorsion,Base.torsion] at h
    rw [← hA] at h
    have h' := mul_left_cancel₀ hr h
    have h'' := add_right_cancel h'
    change _/(4*(J.Ω₀ z)^2)=_/(4*(J.Ω₀ z)^2) at h''
    field_simp [hΩ] at h''
    exact h''
  simp only [stage1P2,stage1P3,← h1,← h2,← h3] at hx hy
  constructor <;> apply mul_left_cancel₀ hd
  · linear_combination -J.g33 z*hx+J.g23 z*hy
  · linear_combination J.g23 z*hx-J.g22 z*hy

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
