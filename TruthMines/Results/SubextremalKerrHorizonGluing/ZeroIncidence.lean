module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SecondResonance

/-!
# Absence of a measured forcing at zero incidence
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


variable {b μ : ℝ} {hb : |b| < 1} {c : Bool} {o : Vec4}
    {F : ℝ → DoubleNullJetData4} {V : DoubleNullJetData4}

lemma dR_zero (J : DoubleNullJetData4) (i j : Fin 4) (z : Vec4) :
    dR J zeroJetData4 i j z = 0 := by
  have he : linJetMetric4 J zeroJetData4 = 0 := funext (linJetMetric4_zero J)
  rw [dR,he]
  simp [linRicci4,linRiemann4,linChristoffel4,linInv4,christoffelB4,pderiv4_const]

lemma linR_zero (J : DoubleNullJetData4) (z : Vec4) (i j : Fin 4) :
    linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J zeroJetData4) z i j = 0 :=
  dR_zero J i j z

lemma first_zero (μ b : ℝ) (hb : |b| < 1) (c : Bool) :
    linStage1Step μ b hb c zeroJetData4 = zeroJetData4 := by
  have he := linR_zero (unitKerrVacJet b hb c).toStage0
  simp only [zeroJetData4] at he
  simp [linStage1Step,zeroJetData4,he,pderiv4_const]

lemma second_zero (b : ℝ) (hb : |b| < 1) (c : Bool) (z : Vec4) (i : Fin 3) :
    linStage2RHS b hb c zeroJetData4 z i = 0 := by
  have he : ∀ a b c : ℝ, ∀ i j, linStage2MatEntry a b c 0 0 0 i j = 0 := by
    intro a b c i j
    fin_cases i <;> fin_cases j <;> simp [linStage2MatEntry]
  have hr := linR_zero (unitKerrVacJet b hb c).toStage1
  simp only [zeroJetData4] at hr
  simp [linStage2RHS,zeroJetData4,linStage2Mat4,pderiv4_const,he,hr]

lemma Anchored.measure_zero (a : Anchored (unitKerrKappa b) μ o F (unitKerrVacJet b hb c)
    zeroJetData4) (hm : μ ≠ 0) (i : Fin 3) :
    moment (unitKerrKappa b) (unitKerrKappa b+μ) (pd 1 (fun x => K (F x) i)) o = 0 := by
  rw [(a.measure hm i).self_of_nhds a.center.face,first_zero,second_zero]


end TruthMines.SubextremalKerrHorizonGluing.Pulse
