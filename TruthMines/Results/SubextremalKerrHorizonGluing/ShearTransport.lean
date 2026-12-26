module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PulseGauge
public import TruthMines.Results.SubextremalKerrHorizonGluing.LinearizedStages

/-!
# One angular transport equation for both transverse shears
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


abbrev strip := cylH4 (1/2) (3/2)

def R (J : DoubleNullJetData4) (i j : Fin 4) (z : Vec4) :=
  ricci4 (jetDoubleNullMetric4 J) z i j

def triple (x y z : Vec4 → ℝ) : Fin 3 → Vec4 → ℝ := ![x,y,z]

def A (J : DoubleNullJetData4) (i j : Fin 3) (z : Vec4) : ℝ :=
  linStage2MatEntry (J.g22 z) (J.g23 z) (J.g33 z)
    (pderiv4 1 J.g22 z) (pderiv4 1 J.g23 z) (pderiv4 1 J.g33 z) i j

def sweep (J : DoubleNullJetData4) (m : Fin 3 → Vec4 → ℝ) (i : Fin 3)
    (r : Vec4 → ℝ) (z : Vec4) : ℝ :=
  (∑ j, A J i j z * m j z) - 2 * J.Ω₀ z ^ 2 * r z

abbrev angularR (J : DoubleNullJetData4) (i : Fin 3) := R J (tanPairA i) (tanPairB i)

def K (J : DoubleNullJetData4) := triple J.k22 J.k23 J.k33
def H (J : DoubleNullJetData4) := triple J.h22 J.h23 J.h33

structure Vacuum (J : DoubleNullJetData4) : Prop where
  cd : JetDataContDiffOn4 3 (1/2) (3/2) J
  lapse : ∀ z ∈ strip, 0 < J.Ω₀ z
  xx : ∀ z ∈ strip, 0 < J.g22 z
  det : ∀ z ∈ strip, 0 < J.g22 z * J.g33 z - J.g23 z ^ 2
  ricci : ∀ z ∈ strip, z 0 = 0 → ∀ i j, R J i j z = 0
  normal : ∀ z ∈ strip, z 0 = 0 → ∀ i j, pderiv4 0 (R J i j) z = 0

variable {J : DoubleNullJetData4} {z : Vec4}

lemma sweep_eq (a : Admissible z J) (x y w : Vec4 → ℝ) (i : Fin 3) (r : Vec4 → ℝ)
    (hr : -r z = stage2RicOp J x y w z (tanPairA i) (tanPairB i)) :
    pderiv4 1 (triple x y w i) z = sweep J (triple x y w) i r z := by
  have hΩ := a.lapse.ne'
  have hΔ := a.det.ne'
  have hΔ' : J.g33 z * J.g22 z - J.g23 z ^ 2 ≠ 0 := by rw [mul_comm]; exact hΔ
  fin_cases i <;>
    simp [sweep,A,triple,Fin.sum_univ_succ,linStage2MatEntry,stage2RicOp,
      tanPairA,tanPairB] at hr ⊢ <;>
    rw [show r z = _ from neg_eq_iff_eq_neg.mp hr] <;>
    field_simp [hΩ,hΔ,hΔ'] <;> ring

namespace Vacuum

lemma good (h : Vacuum J) (hz : z ∈ strip) (h₀ : z 0 = 0) : Admissible z J :=
  ⟨h₀,h.lapse z hz,h.xx z hz,h.det z hz⟩

lemma stage3 (h : Vacuum J) (hz : z ∈ strip) (h₀ : z 0 = 0)
    {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) : R J.toStage3 i j z = 0 := by
  have he := ricci4_jet_sub_toStage3 (h.cd.of_le (by decide)) h.lapse h.xx h.det hz h₀ i j
  have hr := h.ricci z hz h₀ i j
  unfold R at hr ⊢
  simpa [hi,hj,hr] using he

lemma stage2 (h : Vacuum J) (hz : z ∈ strip) (h₀ : z 0 = 0)
    {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) : R J.toStage2 i j z = 0 := by
  have he := (ricci4_jet_toStage3_sub_toStage2 (h.cd.of_le (by decide))
    h.lapse h.xx h.det hz h₀).1 hi hj
  exact (sub_eq_zero.mp he).symm.trans (h.stage3 hz h₀ hi hj)

lemma stage5 (h : Vacuum J) (hz : z ∈ strip) (h₀ : z 0 = 0)
    {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) : pderiv4 0 (R J.toStage5 i j) z = 0 := by
  have he := pderiv4_zero_ricci4_jet_sub_toStage6 h.cd h.lapse h.xx h.det hz h₀ i j
  simp only [hi,hj,false_and,and_false,or_self,↓reduceIte] at he
  have hd := (pderiv4_zero_ricci4_jet_toStage6_sub_toStage5 h.cd
    h.lapse h.xx h.det hz h₀).1 hi hj
  exact (sub_eq_zero.mp hd).symm.trans ((sub_eq_zero.mp he).symm.trans (h.normal z hz h₀ i j))

lemma pairs (i : Fin 3) : tanPairA i ≠ 0 ∧ tanPairB i ≠ 0 := by
  fin_cases i <;> decide

theorem k (h : Vacuum J) (hz : z ∈ strip) (h₀ : z 0 = 0) (i : Fin 3) :
    pderiv4 1 (K J i) z = sweep J (K J) i (angularR J.toStage1 i) z := by
  obtain ⟨hi,hj⟩ := pairs i
  apply sweep_eq (h.good hz h₀)
  have he := ricci4_jet_toStage2_sub_toStage1 (h.cd.of_le (by decide))
    h.lapse h.xx h.det hz h₀ hi hj
  have hr := h.stage2 hz h₀ hi hj
  unfold R at hr
  rwa [hr,zero_sub] at he

theorem shear (h : Vacuum J) (hz : z ∈ strip) (h₀ : z 0 = 0) (i : Fin 3) :
    pderiv4 1 (H J i) z = sweep J (H J) i (pderiv4 0 (angularR J.toStage4 i)) z := by
  obtain ⟨hi,hj⟩ := pairs i
  apply sweep_eq (h.good hz h₀)
  have he := pderiv4_zero_ricci4_jet_toStage5_sub_toStage4 h.cd
    h.lapse h.xx h.det hz h₀ hi hj
  have hr := h.stage5 hz h₀ hi hj
  unfold R at hr
  rwa [hr,zero_sub] at he

end Vacuum


end TruthMines.SubextremalKerrHorizonGluing.Pulse
