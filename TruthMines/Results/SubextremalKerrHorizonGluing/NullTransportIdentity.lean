module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ShearTransport

/-!
# Drift and algebraic constraints of vacuum jets
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


variable {J : DoubleNullJetData4} {z : Vec4}

def drift (J : DoubleNullJetData4) (z : Vec4) : ℝ :=
  2 * pderiv4 1 J.Ω₀ z / J.Ω₀ z -
    (J.g33 z * pderiv4 1 J.g22 z + J.g22 z * pderiv4 1 J.g33 z -
      2 * J.g23 z * pderiv4 1 J.g23 z) / (2 * (J.g22 z * J.g33 z - J.g23 z ^ 2))

namespace Vacuum

lemma stage1 (h : Vacuum J) (hz : z ∈ strip) (h₀ : z 0 = 0) {j : Fin 4} (hj : j ≠ 0) :
    R J.toStage1 1 j z = 0 := by
  have he := ricci4_jet_toStage2_sub_toStage1 (h.cd.of_le (by decide))
    h.lapse h.xx h.det hz h₀ one_ne_zero hj
  have h2 := h.stage2 hz h₀ one_ne_zero hj
  unfold R at h2 ⊢
  simpa [stage2RicOp,h2] using he

lemma shift (h : Vacuum J) (hz : z ∈ strip) (h₀ : z 0 = 0) :
    pderiv4 1 (stage1P2 J) z = drift J z * stage1P2 J z -
      4 * J.Ω₀ z ^ 2 * R J.toStage0 1 2 z ∧
    pderiv4 1 (stage1P3 J) z = drift J z * stage1P3 J z -
      4 * J.Ω₀ z ^ 2 * R J.toStage0 1 3 z := by
  obtain ⟨_,a,b⟩ := ricci4_jet_toStage1_sub_toStage0 (h.cd.of_le (by decide))
    h.lapse h.xx h.det hz h₀
  have h2 := h.stage1 hz h₀ (j := 2) (by decide)
  have h3 := h.stage1 hz h₀ (j := 3) (by decide)
  have he : -2 * pderiv4 1 J.Ω₀ z / J.Ω₀ z +
      (J.g33 z * pderiv4 1 J.g22 z + J.g22 z * pderiv4 1 J.g33 z -
        2 * J.g23 z * pderiv4 1 J.g23 z) / (2 * (J.g22 z * J.g33 z - J.g23 z ^ 2)) =
        -drift J z := by unfold drift; ring
  have hn := (h.lapse z hz).ne'
  unfold R at h2 h3 ⊢
  rw [he,h2] at a
  rw [he,h3] at b
  field_simp [hn] at a b
  constructor <;> linarith only [a,b]

lemma firstLapse (h : Vacuum J) (hz : z ∈ strip) (h₀ : z 0 = 0) :
    pderiv4 1 J.w1 z = 1/2 * R J.toStage2 0 1 z := by
  have a := (ricci4_jet_toStage3_sub_toStage2 (h.cd.of_le (by decide))
    h.lapse h.xx h.det hz h₀).2
  have b := ricci4_jet_sub_toStage3 (h.cd.of_le (by decide)) h.lapse h.xx h.det hz h₀ 0 1
  have hr := h.ricci z hz h₀ 0 1
  unfold R at hr ⊢
  simp [hr] at b
  linarith

lemma secondShift (h : Vacuum J) (hz : z ∈ strip) (h₀ : z 0 = 0) :
    J.g22 z * J.b22 z + J.g23 z * J.b23 z = -(4 * J.Ω₀ z ^ 2 * R J.toStage3 0 2 z) ∧
    J.g23 z * J.b22 z + J.g33 z * J.b23 z = -(4 * J.Ω₀ z ^ 2 * R J.toStage3 0 3 z) := by
  have a := ricci4_jet_sub_toStage3 (h.cd.of_le (by decide)) h.lapse h.xx h.det hz h₀ 0 2
  have b := ricci4_jet_sub_toStage3 (h.cd.of_le (by decide)) h.lapse h.xx h.det hz h₀ 0 3
  have r₂ := h.ricci z hz h₀ 0 2
  have r₃ := h.ricci z hz h₀ 0 3
  have hn := (h.lapse z hz).ne'
  unfold R at r₂ r₃ ⊢
  simp [r₂] at a
  simp [r₃] at b
  field_simp [hn] at a b
  constructor <;> linarith only [a,b]

end Vacuum


end TruthMines.SubextremalKerrHorizonGluing.Pulse
