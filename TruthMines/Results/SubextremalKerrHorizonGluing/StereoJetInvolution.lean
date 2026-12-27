module
public import TruthMines.Results.SubextremalKerrHorizonGluing.JetChartRep

/-! The exact chart pullback is an involution away from the pole. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition TruthMines.BlackHoleUniqueness

lemma stereo_involution4 {z : Vec4} (h : (z 2)^2+(z 3)^2≠0) :
    stereoTransition4 (stereoTransition4 z)=z := by
  have hs := stereoTransition4_sq_sum h
  ext i; fin_cases i
  · simp [stereoTransition4]
  · simp [stereoTransition4]
  · change stereoTransition4 z 2/((stereoTransition4 z 2)^2+(stereoTransition4 z 3)^2)=z 2
    rw [hs]
    simp [stereoTransition4,h]
  · change stereoTransition4 z 3/((stereoTransition4 z 2)^2+(stereoTransition4 z 3)^2)=z 3
    rw [hs]
    simp [stereoTransition4,h]

lemma stereo_pullback_at_involution (J : DoubleNullJetData4) {z : Vec4}
    (h : (z 2)^2+(z 3)^2≠0) (i : Fin 19) :
    jetComponent (stereoPullbackJetData4 (stereoPullbackJetData4 J)) i z=jetComponent J i z := by
  have hτ := stereo_involution4 h
  have hs := stereoTransition4_sq_sum h
  have m₂ : stereoJac22 (stereoTransition4 z)=stereoInvJac22 z := by
    unfold stereoJac22 stereoInvJac22
    rw [hs]
    simp only [stereoTransition4,mkVec4_two,mkVec4_three]
    field_simp [h]
  have m₃ : stereoJac23 (stereoTransition4 z)=stereoInvJac23 z := by
    unfold stereoJac23 stereoInvJac23
    rw [hs]
    simp only [stereoTransition4,mkVec4_two,mkVec4_three]
    field_simp [h]
  have m₄ : stereoJac33 (stereoTransition4 z)=stereoInvJac33 z := by
    unfold stereoJac33 stereoInvJac33
    rw [hs]
    simp only [stereoTransition4,mkVec4_two,mkVec4_three]
    field_simp [h]
  have n₂ : stereoInvJac22 (stereoTransition4 z)=stereoJac22 z := by
    unfold stereoInvJac22 stereoJac22
    simp only [stereoTransition4,mkVec4_two,mkVec4_three]
    field_simp [h]
  have n₃ : stereoInvJac23 (stereoTransition4 z)=stereoJac23 z := by
    unfold stereoInvJac23 stereoJac23
    simp only [stereoTransition4,mkVec4_two,mkVec4_three]
    field_simp [h]
  have n₄ : stereoInvJac33 (stereoTransition4 z)=stereoJac33 z := by
    unfold stereoInvJac33 stereoJac33
    simp only [stereoTransition4,mkVec4_two,mkVec4_three]
    field_simp [h]
  fin_cases i <;>
    simp [jetComponent,stereoPullbackJetData4,stereoPullSym22,stereoPullSym23,stereoPullSym33,
      stereoPullVec2,stereoPullVec3,m₂,m₃,m₄,n₂,n₃,n₄,hτ] <;>
    simp [stereoJac22,stereoJac23,stereoJac33,stereoInvJac22,stereoInvJac23,stereoInvJac33] <;>
    (try field_simp [h]) <;> ring

lemma jetComponent_stereo_congr {J K : DoubleNullJetData4} {z : Vec4}
    (he : ∀ j,jetComponent J j (stereoTransition4 z)=jetComponent K j (stereoTransition4 z)) (i : Fin 19) :
    jetComponent (stereoPullbackJetData4 J) i z=jetComponent (stereoPullbackJetData4 K) i z := by
  have h0 : J.Ω₀ (stereoTransition4 z)=K.Ω₀ (stereoTransition4 z) := he 0
  have h1 : J.g22 (stereoTransition4 z)=K.g22 (stereoTransition4 z) := he 1
  have h2 : J.g23 (stereoTransition4 z)=K.g23 (stereoTransition4 z) := he 2
  have h3 : J.g33 (stereoTransition4 z)=K.g33 (stereoTransition4 z) := he 3
  have h4 : J.b12 (stereoTransition4 z)=K.b12 (stereoTransition4 z) := he 4
  have h5 : J.b13 (stereoTransition4 z)=K.b13 (stereoTransition4 z) := he 5
  have h6 : J.k22 (stereoTransition4 z)=K.k22 (stereoTransition4 z) := he 6
  have h7 : J.k23 (stereoTransition4 z)=K.k23 (stereoTransition4 z) := he 7
  have h8 : J.k33 (stereoTransition4 z)=K.k33 (stereoTransition4 z) := he 8
  have h9 : J.w1 (stereoTransition4 z)=K.w1 (stereoTransition4 z) := he 9
  have h10 : J.b22 (stereoTransition4 z)=K.b22 (stereoTransition4 z) := he 10
  have h11 : J.b23 (stereoTransition4 z)=K.b23 (stereoTransition4 z) := he 11
  have h12 : J.h22 (stereoTransition4 z)=K.h22 (stereoTransition4 z) := he 12
  have h13 : J.h23 (stereoTransition4 z)=K.h23 (stereoTransition4 z) := he 13
  have h14 : J.h33 (stereoTransition4 z)=K.h33 (stereoTransition4 z) := he 14
  have h15 : J.w2 (stereoTransition4 z)=K.w2 (stereoTransition4 z) := he 15
  have h16 : J.b32 (stereoTransition4 z)=K.b32 (stereoTransition4 z) := he 16
  have h17 : J.b33 (stereoTransition4 z)=K.b33 (stereoTransition4 z) := he 17
  have h18 : J.tau3 (stereoTransition4 z)=K.tau3 (stereoTransition4 z) := he 18
  fin_cases i <;>
    simp [jetComponent,stereoPullbackJetData4,stereoPullSym22,stereoPullSym23,stereoPullSym33,
      stereoPullVec2,stereoPullVec3,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]

theorem stereoCompatibility_both {a b : ℝ} {J : Bool→DoubleNullJetData4}
    (h : JetDataEqOn4 (annulusCylH4 a b (1/4)) (J true) (stereoPullbackJetData4 (J false))) :
    ∀ c,JetDataEqOn4 (annulusCylH4 a b (1/4)) (J c) (stereoPullbackJetData4 (J (!c))) := by
  intro c
  cases c
  · intro z hz
    have hn : (z 2)^2+(z 3)^2≠0 := by linarith [hz.2]
    have hτ : stereoTransition4 z∈annulusCylH4 a b (1/4) := stereoTransition4_mem_cylH4_of_annulus hz
    have H (i : Fin 19) : jetComponent (J false) i z=
        jetComponent (stereoPullbackJetData4 (J true)) i z := by
      rw [← stereo_pullback_at_involution (J false) hn i]
      exact (jetComponent_stereo_congr (fun j=>jetComponent_eq h hτ j) i).symm
    exact ⟨H 0,H 1,H 2,H 3,H 4,H 5,H 6,H 7,H 8,H 9,H 10,H 11,H 12,H 13,H 14,H 15,H 16,H 17,H 18⟩
  · exact h

end TruthMines.SubextremalKerrHorizonGluing.Collar

