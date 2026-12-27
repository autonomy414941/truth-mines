module
public import TruthMines.Results.SubextremalKerrHorizonGluing.FinalAffineHistory
public import TruthMines.Results.SubextremalKerrHorizonGluing.HistoryExpGauge

/-! A genuine generator coordinate change preserves the two angular transition laws. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction

open Superposition Collar Optics Polarization Pulse TruthMines.BlackHoleUniqueness

theorem Compatible.generator {J : Bool→DoubleNullJetData4} {l u l' u' : ℝ} {f : ℝ→ℝ}
    (h : Compatible l u J) (hf : MapsTo f (Ioo l' u') (Ioo l u)) :
    Compatible l' u' (fun c=>generatorJet f (J c)) := by
  have hmap {z : Vec4} (hz : z∈cylH4 l' u') : generatorChange f z∈cylH4 l u :=
    ⟨by simpa [generatorChange] using hf hz.1,by simpa [generatorChange] using hz.2⟩
  constructor
  · intro c z hz
    let w:=generatorChange f z
    have he : generatorChange f (halfTurnPolar4 z)=halfTurnPolar4 w := by
      ext i;fin_cases i <;> simp [generatorChange,halfTurnPolar4,w]
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18⟩:=h.turn c w (hmap hz)
    simp only [halfTurnJetData4] at a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18
    have eTime : halfTurnPolar4 z 1=z 1 := by simp [halfTurnPolar4]
    simp only [generatorJet,halfTurnJetData4,he,eTime]
    rw [show generatorChange f z=w from rfl]
    simp [a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18] <;> ring
  · intro z hz
    let w:=generatorChange f z
    have hw : w∈annulusCylH4 l u (1/4) := ⟨hmap hz.1,by simpa [w,generatorChange] using hz.2⟩
    have he : generatorChange f (stereoTransition4 z)=stereoTransition4 w := by
      ext i;fin_cases i <;> simp [generatorChange,stereoTransition4,w]
    have j0 : stereoInvJac22 w=stereoInvJac22 z := by simp [w,generatorChange,stereoInvJac22]
    have j1 : stereoInvJac23 w=stereoInvJac23 z := by simp [w,generatorChange,stereoInvJac23]
    have j2 : stereoInvJac33 w=stereoInvJac33 z := by simp [w,generatorChange,stereoInvJac33]
    have j3 : stereoJac22 w=stereoJac22 z := by simp [w,generatorChange,stereoJac22]
    have j4 : stereoJac23 w=stereoJac23 z := by simp [w,generatorChange,stereoJac23]
    have j5 : stereoJac33 w=stereoJac33 z := by simp [w,generatorChange,stereoJac33]
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18⟩:=h.stereo w hw
    simp only [stereoPullbackJetData4,stereoPullVec2,stereoPullVec3,stereoPullSym22,stereoPullSym23,stereoPullSym33,
      j0,j1,j2,j3,j4,j5] at a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18
    have eTime : stereoTransition4 z 1=z 1 := by simp [stereoTransition4]
    simp only [generatorJet,stereoPullbackJetData4,stereoPullVec2,stereoPullVec3,stereoPullSym22,
      stereoPullSym23,stereoPullSym33,eTime,he]
    rw [show generatorChange f z=w from rfl]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [a0]
    · exact a1
    · exact a2
    · exact a3
    · rw [a4];ring
    · rw [a5];ring
    · exact a6
    · exact a7
    · exact a8
    · exact a9
    · rw [a10];ring
    · rw [a11];ring
    · exact a12
    · exact a13
    · exact a14
    · exact a15
    · rw [a16];ring
    · rw [a17];ring
    · exact a18

end TruthMines.SubextremalKerrHorizonGluing.Correction
