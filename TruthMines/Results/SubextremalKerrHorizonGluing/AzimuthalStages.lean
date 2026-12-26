module

public import TruthMines.Results.SubextremalKerrHorizonGluing.AzimuthalAverage

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option backward.isDefEq.respectTransparency false

/-! #### Exact `genLinStage1Step..5` Commutation with `shiftPhi4` and `avgPhiJet4` -/


private lemma doubleNullJetData4_ext {J₁ J₂ : DoubleNullJetData4}
    (h0 : J₁.Ω₀ = J₂.Ω₀) (h1 : J₁.g22 = J₂.g22) (h2 : J₁.g23 = J₂.g23) (h3 : J₁.g33 = J₂.g33)
    (h4 : J₁.b12 = J₂.b12) (h5 : J₁.b13 = J₂.b13)
    (h6 : J₁.k22 = J₂.k22) (h7 : J₁.k23 = J₂.k23) (h8 : J₁.k33 = J₂.k33)
    (h9 : J₁.w1 = J₂.w1) (h10 : J₁.b22 = J₂.b22) (h11 : J₁.b23 = J₂.b23)
    (h12 : J₁.h22 = J₂.h22) (h13 : J₁.h23 = J₂.h23) (h14 : J₁.h33 = J₂.h33)
    (h15 : J₁.w2 = J₂.w2) (h16 : J₁.b32 = J₂.b32) (h17 : J₁.b33 = J₂.b33)
    (h18 : J₁.tau3 = J₂.tau3) : J₁ = J₂ := by
  cases J₁; cases J₂; simp_all

private lemma genLinStages_shiftPhi4 (τ : ℝ) {J_bg : DoubleNullJetData4}
    (hJ : shiftPhiJet4 τ J_bg = J_bg) :
    (∀ (μ_div : ℝ) (δJ₀ : DoubleNullJetData4),
      genLinStage1Step μ_div J_bg (shiftPhiJet4 τ δJ₀) =
        shiftPhiJet4 τ (genLinStage1Step μ_div J_bg δJ₀)) ∧
    (∀ (δJ₁ : DoubleNullJetData4) (z : Vec4) (i : Fin 3),
      genLinStage2RHS J_bg (shiftPhiJet4 τ δJ₁) z i =
        genLinStage2RHS J_bg δJ₁ (shiftPhi4 τ z) i) ∧
    (∀ (μ_k : ℝ) (δJ₁ : DoubleNullJetData4),
      genLinStage2Step μ_k J_bg (shiftPhiJet4 τ δJ₁) =
        shiftPhiJet4 τ (genLinStage2Step μ_k J_bg δJ₁)) ∧
    (∀ (μ_w : ℝ) (δJ₂ : DoubleNullJetData4),
      genLinStage3Step μ_w J_bg (shiftPhiJet4 τ δJ₂) =
        shiftPhiJet4 τ (genLinStage3Step μ_w J_bg δJ₂)) ∧
    (∀ (δJ₃ : DoubleNullJetData4),
      genLinStage4Step J_bg (shiftPhiJet4 τ δJ₃) =
        shiftPhiJet4 τ (genLinStage4Step J_bg δJ₃)) ∧
    (∀ (δJ₄ : DoubleNullJetData4) (z : Vec4) (i : Fin 3),
      genLinStage5SymRHS J_bg (shiftPhiJet4 τ δJ₄) z i =
        genLinStage5SymRHS J_bg δJ₄ (shiftPhi4 τ z) i) := by
  have fΩ : ∀ w, J_bg.Ω₀ (shiftPhi4 τ w) = J_bg.Ω₀ w := fun w => congrFun (congrArg DoubleNullJetData4.Ω₀ hJ) w
  have fg22 : ∀ w, J_bg.g22 (shiftPhi4 τ w) = J_bg.g22 w := fun w => congrFun (congrArg DoubleNullJetData4.g22 hJ) w
  have fg23 : ∀ w, J_bg.g23 (shiftPhi4 τ w) = J_bg.g23 w := fun w => congrFun (congrArg DoubleNullJetData4.g23 hJ) w
  have fg33 : ∀ w, J_bg.g33 (shiftPhi4 τ w) = J_bg.g33 w := fun w => congrFun (congrArg DoubleNullJetData4.g33 hJ) w
  have fb12 : ∀ w, J_bg.b12 (shiftPhi4 τ w) = J_bg.b12 w := fun w => congrFun (congrArg DoubleNullJetData4.b12 hJ) w
  have fb13 : ∀ w, J_bg.b13 (shiftPhi4 τ w) = J_bg.b13 w := fun w => congrFun (congrArg DoubleNullJetData4.b13 hJ) w
  have fk22 : ∀ w, J_bg.k22 (shiftPhi4 τ w) = J_bg.k22 w := fun w => congrFun (congrArg DoubleNullJetData4.k22 hJ) w
  have fk23 : ∀ w, J_bg.k23 (shiftPhi4 τ w) = J_bg.k23 w := fun w => congrFun (congrArg DoubleNullJetData4.k23 hJ) w
  have fk33 : ∀ w, J_bg.k33 (shiftPhi4 τ w) = J_bg.k33 w := fun w => congrFun (congrArg DoubleNullJetData4.k33 hJ) w
  have fb22 : ∀ w, J_bg.b22 (shiftPhi4 τ w) = J_bg.b22 w := fun w => congrFun (congrArg DoubleNullJetData4.b22 hJ) w
  have fb23 : ∀ w, J_bg.b23 (shiftPhi4 τ w) = J_bg.b23 w := fun w => congrFun (congrArg DoubleNullJetData4.b23 hJ) w
  have fh22 : ∀ w, J_bg.h22 (shiftPhi4 τ w) = J_bg.h22 w := fun w => congrFun (congrArg DoubleNullJetData4.h22 hJ) w
  have fh23 : ∀ w, J_bg.h23 (shiftPhi4 τ w) = J_bg.h23 w := fun w => congrFun (congrArg DoubleNullJetData4.h23 hJ) w
  have fh33 : ∀ w, J_bg.h33 (shiftPhi4 τ w) = J_bg.h33 w := fun w => congrFun (congrArg DoubleNullJetData4.h33 hJ) w
  have hst : ∀ J' : DoubleNullJetData4, shiftPhiJet4 τ J' = J' →
      ∀ δJ : DoubleNullJetData4,
        (∀ w μ ν, ricci4 (jetDoubleNullMetric4 J') (shiftPhi4 τ w) μ ν =
          ricci4 (jetDoubleNullMetric4 J') w μ ν) ∧
        (∀ w μ ν, linRicci4 (jetDoubleNullMetric4 J') (linJetMetric4 J' (shiftPhiJet4 τ δJ)) w μ ν =
          linRicci4 (jetDoubleNullMetric4 J') (linJetMetric4 J' δJ) (shiftPhi4 τ w) μ ν) ∧
        (∀ w α μ ν,
          pderiv4 α (fun u => linRicci4 (jetDoubleNullMetric4 J') (linJetMetric4 J' (shiftPhiJet4 τ δJ)) u μ ν) w =
            pderiv4 α (fun u => linRicci4 (jetDoubleNullMetric4 J') (linJetMetric4 J' δJ) u μ ν) (shiftPhi4 τ w)) := by
    intro J' hJ' δJ
    have hg0 : (fun w => jetDoubleNullMetric4 J' (shiftPhi4 τ w)) = jetDoubleNullMetric4 J' := by
      ext w a d; rw [← jetDoubleNullMetric4_shiftPhi4, hJ']
    have hg1 : linJetMetric4 J' (shiftPhiJet4 τ δJ) = fun w => linJetMetric4 J' δJ (shiftPhi4 τ w) := by
      ext w a d; rw [← linJetMetric4_shiftPhi4, hJ']
    obtain ⟨hric, hlin, hplin⟩ := ricci4_and_linRicci4_shiftPhi4 τ (jetDoubleNullMetric4 J') (linJetMetric4 J' δJ)
    rw [hg0] at hric hlin hplin
    rw [← hg1] at hlin hplin
    exact ⟨fun w μ ν => (hric w μ ν).symm, hlin, hplin⟩
  obtain ⟨e0, e1, e2, e3, e4⟩ := shiftPhiJet4_toStages τ J_bg
  have hs0 : shiftPhiJet4 τ J_bg.toStage0 = J_bg.toStage0 := e0.symm.trans (congrArg DoubleNullJetData4.toStage0 hJ)
  have hs1 : shiftPhiJet4 τ J_bg.toStage1 = J_bg.toStage1 := e1.symm.trans (congrArg DoubleNullJetData4.toStage1 hJ)
  have hs2 : shiftPhiJet4 τ J_bg.toStage2 = J_bg.toStage2 := e2.symm.trans (congrArg DoubleNullJetData4.toStage2 hJ)
  have hs3 : shiftPhiJet4 τ J_bg.toStage3 = J_bg.toStage3 := e3.symm.trans (congrArg DoubleNullJetData4.toStage3 hJ)
  have hs4 : shiftPhiJet4 τ J_bg.toStage4 = J_bg.toStage4 := e4.symm.trans (congrArg DoubleNullJetData4.toStage4 hJ)
  have sΩ : ∀ (δJ : DoubleNullJetData4), (shiftPhiJet4 τ δJ).Ω₀ = fun w => δJ.Ω₀ (shiftPhi4 τ w) := fun _ => rfl
  have sg22 : ∀ (δJ : DoubleNullJetData4), (shiftPhiJet4 τ δJ).g22 = fun w => δJ.g22 (shiftPhi4 τ w) := fun _ => rfl
  have sg23 : ∀ (δJ : DoubleNullJetData4), (shiftPhiJet4 τ δJ).g23 = fun w => δJ.g23 (shiftPhi4 τ w) := fun _ => rfl
  have sg33 : ∀ (δJ : DoubleNullJetData4), (shiftPhiJet4 τ δJ).g33 = fun w => δJ.g33 (shiftPhi4 τ w) := fun _ => rfl
  have h1 : ∀ (μ_div : ℝ) (δJ₀ : DoubleNullJetData4),
      genLinStage1Step μ_div J_bg (shiftPhiJet4 τ δJ₀) =
        shiftPhiJet4 τ (genLinStage1Step μ_div J_bg δJ₀) := by
    intro μ_div δJ₀
    obtain ⟨hric0, hlin0, _⟩ := hst J_bg.toStage0 hs0 δJ₀
    have hquo : ∀ p : Vec4,
        pderiv4 1 (fun w => 2 * (shiftPhiJet4 τ δJ₀).Ω₀ w / J_bg.Ω₀ w) p =
          pderiv4 1 (fun w => 2 * δJ₀.Ω₀ w / J_bg.Ω₀ w) (shiftPhi4 τ p) := by
      intro p
      have hfn : (fun w => 2 * (shiftPhiJet4 τ δJ₀).Ω₀ w / J_bg.Ω₀ w) =
          fun w => (fun u => 2 * δJ₀.Ω₀ u / J_bg.Ω₀ u) (shiftPhi4 τ w) := by
        ext w; dsimp only [shiftPhiJet4]; rw [fΩ w]
      rw [hfn, pderiv4_shiftPhi4 τ 1 (fun u => 2 * δJ₀.Ω₀ u / J_bg.Ω₀ u) p]
    refine doubleNullJetData4_ext rfl rfl rfl rfl ?_ ?_
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · ext z
      change (genLinStage1Step μ_div J_bg (shiftPhiJet4 τ δJ₀)).b12 z =
        (genLinStage1Step μ_div J_bg δJ₀).b12 (shiftPhi4 τ z)
      dsimp only [genLinStage1Step]
      rw [projH4_shiftPhi4, hquo (projH4 z),
          hlin0 (projH4 z) 1 2, hlin0 (projH4 z) 1 3,
          sΩ δJ₀, sg22 δJ₀, sg23 δJ₀, sg33 δJ₀,
          pderiv4_shiftPhi4 τ 1 δJ₀.g22 (projH4 z),
          pderiv4_shiftPhi4 τ 1 δJ₀.g23 (projH4 z),
          pderiv4_shiftPhi4 τ 1 δJ₀.g33 (projH4 z),
          hric0 (projH4 z) 1 2, hric0 (projH4 z) 1 3,
          fΩ (projH4 z), fg22 (projH4 z), fg23 (projH4 z), fg33 (projH4 z),
          fb12 (projH4 z), fb13 (projH4 z)]
    · ext z
      change (genLinStage1Step μ_div J_bg (shiftPhiJet4 τ δJ₀)).b13 z =
        (genLinStage1Step μ_div J_bg δJ₀).b13 (shiftPhi4 τ z)
      dsimp only [genLinStage1Step]
      rw [projH4_shiftPhi4, hquo (projH4 z),
          hlin0 (projH4 z) 1 2, hlin0 (projH4 z) 1 3,
          sΩ δJ₀, sg22 δJ₀, sg23 δJ₀, sg33 δJ₀,
          pderiv4_shiftPhi4 τ 1 δJ₀.g22 (projH4 z),
          pderiv4_shiftPhi4 τ 1 δJ₀.g23 (projH4 z),
          pderiv4_shiftPhi4 τ 1 δJ₀.g33 (projH4 z),
          hric0 (projH4 z) 1 2, hric0 (projH4 z) 1 3,
          fΩ (projH4 z), fg22 (projH4 z), fg23 (projH4 z), fg33 (projH4 z),
          fb12 (projH4 z), fb13 (projH4 z)]
  have h2rhs : ∀ (δJ₁ : DoubleNullJetData4) (z : Vec4) (i : Fin 3),
      genLinStage2RHS J_bg (shiftPhiJet4 τ δJ₁) z i =
        genLinStage2RHS J_bg δJ₁ (shiftPhi4 τ z) i := by
    intro δJ₁ z i
    obtain ⟨hric1, hlin1, _⟩ := hst J_bg.toStage1 hs1 δJ₁
    unfold genLinStage2RHS; dsimp only
    rw [projH4_shiftPhi4, fΩ (projH4 z),
        hlin1 (projH4 z) (tanPairA i) (tanPairB i),
        hric1 (projH4 z) (tanPairA i) (tanPairB i),
        sΩ δJ₁, sg22 δJ₁, sg23 δJ₁, sg33 δJ₁]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [linStage2Mat4_shiftPhi4 τ fg22 fg23 fg33 δJ₁.g22 δJ₁.g23 δJ₁.g33 i j (projH4 z)]
    fin_cases j <;> simp [fk22 (projH4 z), fk23 (projH4 z), fk33 (projH4 z)]
  have h2 : ∀ (μ_k : ℝ) (δJ₁ : DoubleNullJetData4),
      genLinStage2Step μ_k J_bg (shiftPhiJet4 τ δJ₁) =
        shiftPhiJet4 τ (genLinStage2Step μ_k J_bg δJ₁) := by
    intro μ_k δJ₁
    refine doubleNullJetData4_ext rfl rfl rfl rfl rfl rfl ?_ ?_ ?_
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · ext z
      change genLinStage2RHS J_bg (shiftPhiJet4 τ δJ₁) z 0 / μ_k =
        genLinStage2RHS J_bg δJ₁ (shiftPhi4 τ z) 0 / μ_k
      rw [h2rhs]
    · ext z
      change genLinStage2RHS J_bg (shiftPhiJet4 τ δJ₁) z 1 / μ_k =
        genLinStage2RHS J_bg δJ₁ (shiftPhi4 τ z) 1 / μ_k
      rw [h2rhs]
    · ext z
      change genLinStage2RHS J_bg (shiftPhiJet4 τ δJ₁) z 2 / μ_k =
        genLinStage2RHS J_bg δJ₁ (shiftPhi4 τ z) 2 / μ_k
      rw [h2rhs]
  have h3 : ∀ (μ_w : ℝ) (δJ₂ : DoubleNullJetData4),
      genLinStage3Step μ_w J_bg (shiftPhiJet4 τ δJ₂) =
        shiftPhiJet4 τ (genLinStage3Step μ_w J_bg δJ₂) := by
    intro μ_w δJ₂
    obtain ⟨_, hlin2, _⟩ := hst J_bg.toStage2 hs2 δJ₂
    refine doubleNullJetData4_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
    ext z
    change (genLinStage3Step μ_w J_bg (shiftPhiJet4 τ δJ₂)).w1 z =
      (genLinStage3Step μ_w J_bg δJ₂).w1 (shiftPhi4 τ z)
    dsimp only [genLinStage3Step]
    rw [projH4_shiftPhi4, hlin2 (projH4 z) 0 1, sΩ δJ₂]
  have h4 : ∀ (δJ₃ : DoubleNullJetData4),
      genLinStage4Step J_bg (shiftPhiJet4 τ δJ₃) =
        shiftPhiJet4 τ (genLinStage4Step J_bg δJ₃) := by
    intro δJ₃
    obtain ⟨_, hlin3, _⟩ := hst J_bg.toStage3 hs3 δJ₃
    refine doubleNullJetData4_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_
      rfl rfl rfl rfl rfl rfl rfl
    · ext z
      change (genLinStage4Step J_bg (shiftPhiJet4 τ δJ₃)).b22 z =
        (genLinStage4Step J_bg δJ₃).b22 (shiftPhi4 τ z)
      dsimp only [genLinStage4Step]
      rw [projH4_shiftPhi4, hlin3 (projH4 z) 0 2, hlin3 (projH4 z) 0 3,
          sg22 δJ₃, sg23 δJ₃, sg33 δJ₃,
          fΩ (projH4 z), fg22 (projH4 z), fg23 (projH4 z), fg33 (projH4 z),
          fb22 (projH4 z), fb23 (projH4 z)]
    · ext z
      change (genLinStage4Step J_bg (shiftPhiJet4 τ δJ₃)).b23 z =
        (genLinStage4Step J_bg δJ₃).b23 (shiftPhi4 τ z)
      dsimp only [genLinStage4Step]
      rw [projH4_shiftPhi4, hlin3 (projH4 z) 0 2, hlin3 (projH4 z) 0 3,
          sg22 δJ₃, sg23 δJ₃, sg33 δJ₃,
          fΩ (projH4 z), fg22 (projH4 z), fg23 (projH4 z), fg33 (projH4 z),
          fb22 (projH4 z), fb23 (projH4 z)]
  have h5rhs : ∀ (δJ₄ : DoubleNullJetData4) (z : Vec4) (i : Fin 3),
      genLinStage5SymRHS J_bg (shiftPhiJet4 τ δJ₄) z i =
        genLinStage5SymRHS J_bg δJ₄ (shiftPhi4 τ z) i := by
    intro δJ₄ z i
    obtain ⟨_, _, hplin4⟩ := hst J_bg.toStage4 hs4 δJ₄
    unfold genLinStage5SymRHS; dsimp only
    rw [projH4_shiftPhi4, fΩ (projH4 z),
        hplin4 (projH4 z) 0 (tanPairA i) (tanPairB i),
        sg22 δJ₄, sg23 δJ₄, sg33 δJ₄]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [linStage2Mat4_shiftPhi4 τ fg22 fg23 fg33 δJ₄.g22 δJ₄.g23 δJ₄.g33 i j (projH4 z)]
    fin_cases j <;> simp [fh22 (projH4 z), fh23 (projH4 z), fh33 (projH4 z)]
  exact ⟨h1, h2rhs, h2, h3, h4, h5rhs⟩

abbrev JetFieldEqOn (U : Set Vec4) (J₁ J₂ : DoubleNullJetData4) : Prop :=
  ∀ w ∈ U, ∀ k : Fin 19, jetFieldAt k J₁ w = jetFieldAt k J₂ w

lemma genLinStages_eqOn_of_eqOn {U : Set Vec4} (hU : IsOpen U) (hmaps : MapsTo projH4 U U)
    {J_bg : DoubleNullJetData4} (hJ : JetSmoothOnCyl U J_bg)
    (hΩ : ∀ w ∈ U, 0 < J_bg.Ω₀ w)
    (hg22 : ∀ w ∈ U, 0 < J_bg.g22 w)
    (hdet0 : ∀ w ∈ U, 0 < J_bg.g22 w * J_bg.g33 w - (J_bg.g23 w) ^ 2) :
    (∀ (μ_div : ℝ) {δJ_a δJ_b : DoubleNullJetData4}, JetFieldEqOn U δJ_a δJ_b →
      JetFieldEqOn U (genLinStage1Step μ_div J_bg δJ_a) (genLinStage1Step μ_div J_bg δJ_b)) ∧
    (∀ {δJ_a δJ_b : DoubleNullJetData4}, JetFieldEqOn U δJ_a δJ_b →
      ∀ w ∈ U, ∀ i : Fin 3, genLinStage2RHS J_bg δJ_a w i = genLinStage2RHS J_bg δJ_b w i) ∧
    (∀ (μ_k : ℝ) {δJ_a δJ_b : DoubleNullJetData4}, JetFieldEqOn U δJ_a δJ_b →
      JetFieldEqOn U (genLinStage2Step μ_k J_bg δJ_a) (genLinStage2Step μ_k J_bg δJ_b)) ∧
    (∀ (μ_w : ℝ) {δJ_a δJ_b : DoubleNullJetData4}, JetFieldEqOn U δJ_a δJ_b →
      JetFieldEqOn U (genLinStage3Step μ_w J_bg δJ_a) (genLinStage3Step μ_w J_bg δJ_b)) ∧
    (∀ {δJ_a δJ_b : DoubleNullJetData4}, JetFieldEqOn U δJ_a δJ_b →
      JetFieldEqOn U (genLinStage4Step J_bg δJ_a) (genLinStage4Step J_bg δJ_b)) ∧
    (∀ {δJ_a δJ_b : DoubleNullJetData4}, JetFieldEqOn U δJ_a δJ_b →
      ∀ w ∈ U, ∀ i : Fin 3, genLinStage5SymRHS J_bg δJ_a w i = genLinStage5SymRHS J_bg δJ_b w i) := by
  obtain ⟨hJ0, hJ1, hJ2, hJ3, hJ4⟩ := jetSmoothOnCyl_toStages hJ
  have hst : ∀ (J' : DoubleNullJetData4), JetSmoothOnCyl U J' →
      J'.Ω₀ = J_bg.Ω₀ → J'.g22 = J_bg.g22 → J'.g23 = J_bg.g23 → J'.g33 = J_bg.g33 →
      ∀ {δJ_a δJ_b : DoubleNullJetData4}, JetFieldEqOn U δJ_a δJ_b →
        (∀ w ∈ U, ∀ μ ν,
          linRicci4 (jetDoubleNullMetric4 J') (linJetMetric4 J' δJ_a) (projH4 w) μ ν =
            linRicci4 (jetDoubleNullMetric4 J') (linJetMetric4 J' δJ_b) (projH4 w) μ ν) ∧
        (∀ w ∈ U, ∀ α μ ν,
          pderiv4 α (fun u => linRicci4 (jetDoubleNullMetric4 J') (linJetMetric4 J' δJ_a) u μ ν) (projH4 w) =
            pderiv4 α (fun u => linRicci4 (jetDoubleNullMetric4 J') (linJetMetric4 J' δJ_b) u μ ν) (projH4 w)) := by
    intro J' hJ' eΩ e22 e23 e33 δJ_a δJ_b heq
    obtain ⟨hsub_W, hW_open, hmaps_W, _, _, _⟩ := cylDom4_props hU hmaps hJ'
      (fun w hw => eΩ ▸ hΩ w hw) (fun w hw => e22 ▸ hg22 w hw)
      (fun w hw => by rw [e22, e23, e33]; exact hdet0 w hw)
    have hmet_eq : ∀ u ∈ cylDom4 U J', linJetMetric4 J' δJ_a u = linJetMetric4 J' δJ_b u := by
      intro u hu
      ext a d
      rw [linJetMetric4_basis_sum, linJetMetric4_basis_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [heq (projH4 u) (hmaps (hsub_W hu)) k]
    obtain ⟨hlin, hplin⟩ := linRicci4_eqOn_of_eqOn hW_open (jetDoubleNullMetric4 J') hmet_eq
    exact ⟨fun w hw μ ν => hlin (projH4 w) (hmaps_W hw) μ ν,
      fun w hw α μ ν => hplin (projH4 w) (hmaps_W hw) α μ ν⟩
  have mk_eqOn : ∀ {Ja Jb : DoubleNullJetData4} {w : Vec4},
      Ja.Ω₀ w = Jb.Ω₀ w → Ja.g22 w = Jb.g22 w → Ja.g23 w = Jb.g23 w → Ja.g33 w = Jb.g33 w →
      Ja.b12 w = Jb.b12 w → Ja.b13 w = Jb.b13 w →
      Ja.k22 w = Jb.k22 w → Ja.k23 w = Jb.k23 w → Ja.k33 w = Jb.k33 w →
      Ja.w1 w = Jb.w1 w → Ja.b22 w = Jb.b22 w → Ja.b23 w = Jb.b23 w →
      Ja.h22 w = Jb.h22 w → Ja.h23 w = Jb.h23 w → Ja.h33 w = Jb.h33 w →
      Ja.w2 w = Jb.w2 w → Ja.b32 w = Jb.b32 w → Ja.b33 w = Jb.b33 w → Ja.tau3 w = Jb.tau3 w →
      ∀ k : Fin 19, jetFieldAt k Ja w = jetFieldAt k Jb w :=
    fun e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 k =>
      match k with
      | ⟨0, _⟩ => e0 | ⟨1, _⟩ => e1 | ⟨2, _⟩ => e2 | ⟨3, _⟩ => e3 | ⟨4, _⟩ => e4
      | ⟨5, _⟩ => e5 | ⟨6, _⟩ => e6 | ⟨7, _⟩ => e7 | ⟨8, _⟩ => e8 | ⟨9, _⟩ => e9
      | ⟨10, _⟩ => e10 | ⟨11, _⟩ => e11 | ⟨12, _⟩ => e12 | ⟨13, _⟩ => e13 | ⟨14, _⟩ => e14
      | ⟨15, _⟩ => e15 | ⟨16, _⟩ => e16 | ⟨17, _⟩ => e17 | ⟨18, _⟩ => e18
      | ⟨_ + 19, h⟩ => absurd h (by omega)
  have h1 : ∀ (μ_div : ℝ) {δJ_a δJ_b : DoubleNullJetData4}, JetFieldEqOn U δJ_a δJ_b →
      JetFieldEqOn U (genLinStage1Step μ_div J_bg δJ_a) (genLinStage1Step μ_div J_bg δJ_b) := by
    intro μ_div δJ_a δJ_b heq w hw
    have hp : projH4 w ∈ U := hmaps hw
    obtain ⟨hlin0, _⟩ := hst J_bg.toStage0 hJ0 rfl rfl rfl rfl heq
    have ev_quo : (fun u => 2 * δJ_a.Ω₀ u / J_bg.Ω₀ u) =ᶠ[𝓝 (projH4 w)]
        (fun u => 2 * δJ_b.Ω₀ u / J_bg.Ω₀ u) := by
      filter_upwards [hU.mem_nhds hp] with u hu
      change 2 * jetFieldAt 0 δJ_a u / J_bg.Ω₀ u = 2 * jetFieldAt 0 δJ_b u / J_bg.Ω₀ u
      rw [heq u hu 0]
    have ev1 : δJ_a.g22 =ᶠ[𝓝 (projH4 w)] δJ_b.g22 :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hp) fun u hu => heq u hu 1
    have ev2 : δJ_a.g23 =ᶠ[𝓝 (projH4 w)] δJ_b.g23 :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hp) fun u hu => heq u hu 2
    have ev3 : δJ_a.g33 =ᶠ[𝓝 (projH4 w)] δJ_b.g33 :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hp) fun u hu => heq u hu 3
    have hb12_eq : (genLinStage1Step μ_div J_bg δJ_a).b12 w =
        (genLinStage1Step μ_div J_bg δJ_b).b12 w := by
      dsimp only [genLinStage1Step]
      rw [pderiv4_eq_of_eventuallyEq ev_quo 1,
          pderiv4_eq_of_eventuallyEq ev1 1,
          pderiv4_eq_of_eventuallyEq ev2 1,
          pderiv4_eq_of_eventuallyEq ev3 1,
          hlin0 w hw 1 2, hlin0 w hw 1 3,
          show δJ_a.Ω₀ (projH4 w) = δJ_b.Ω₀ (projH4 w) from heq _ hp 0,
          show δJ_a.g22 (projH4 w) = δJ_b.g22 (projH4 w) from heq _ hp 1,
          show δJ_a.g23 (projH4 w) = δJ_b.g23 (projH4 w) from heq _ hp 2,
          show δJ_a.g33 (projH4 w) = δJ_b.g33 (projH4 w) from heq _ hp 3]
    have hb13_eq : (genLinStage1Step μ_div J_bg δJ_a).b13 w =
        (genLinStage1Step μ_div J_bg δJ_b).b13 w := by
      dsimp only [genLinStage1Step]
      rw [pderiv4_eq_of_eventuallyEq ev_quo 1,
          pderiv4_eq_of_eventuallyEq ev1 1,
          pderiv4_eq_of_eventuallyEq ev2 1,
          pderiv4_eq_of_eventuallyEq ev3 1,
          hlin0 w hw 1 2, hlin0 w hw 1 3,
          show δJ_a.Ω₀ (projH4 w) = δJ_b.Ω₀ (projH4 w) from heq _ hp 0,
          show δJ_a.g22 (projH4 w) = δJ_b.g22 (projH4 w) from heq _ hp 1,
          show δJ_a.g23 (projH4 w) = δJ_b.g23 (projH4 w) from heq _ hp 2,
          show δJ_a.g33 (projH4 w) = δJ_b.g33 (projH4 w) from heq _ hp 3]
    exact mk_eqOn (heq w hw 0) (heq w hw 1) (heq w hw 2) (heq w hw 3)
      hb12_eq hb13_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h2rhs : ∀ {δJ_a δJ_b : DoubleNullJetData4}, JetFieldEqOn U δJ_a δJ_b →
      ∀ w ∈ U, ∀ i : Fin 3, genLinStage2RHS J_bg δJ_a w i = genLinStage2RHS J_bg δJ_b w i := by
    intro δJ_a δJ_b heq w hw i
    have hp : projH4 w ∈ U := hmaps hw
    obtain ⟨hlin1, _⟩ := hst J_bg.toStage1 hJ1 rfl rfl rfl rfl heq
    have eq22 : Set.EqOn δJ_a.g22 δJ_b.g22 U := fun u hu => heq u hu 1
    have eq23 : Set.EqOn δJ_a.g23 δJ_b.g23 U := fun u hu => heq u hu 2
    have eq33 : Set.EqOn δJ_a.g33 δJ_b.g33 U := fun u hu => heq u hu 3
    unfold genLinStage2RHS; dsimp only
    rw [hlin1 w hw (tanPairA i) (tanPairB i),
        show δJ_a.Ω₀ (projH4 w) = δJ_b.Ω₀ (projH4 w) from heq _ hp 0]
    congr 2; refine Finset.sum_congr rfl fun j _ => ?_
    rw [linStage2Mat4_eqOn_of_eqOn hU hmaps J_bg.g22 J_bg.g23 J_bg.g33 eq22 eq23 eq33 i j hp]
  have h2 : ∀ (μ_k : ℝ) {δJ_a δJ_b : DoubleNullJetData4}, JetFieldEqOn U δJ_a δJ_b →
      JetFieldEqOn U (genLinStage2Step μ_k J_bg δJ_a) (genLinStage2Step μ_k J_bg δJ_b) := by
    intro μ_k δJ_a δJ_b heq w hw
    exact mk_eqOn (heq w hw 0) (heq w hw 1) (heq w hw 2) (heq w hw 3)
      (heq w hw 4) (heq w hw 5)
      (by dsimp [genLinStage2Step]; rw [h2rhs heq w hw 0])
      (by dsimp [genLinStage2Step]; rw [h2rhs heq w hw 1])
      (by dsimp [genLinStage2Step]; rw [h2rhs heq w hw 2])
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h3 : ∀ (μ_w : ℝ) {δJ_a δJ_b : DoubleNullJetData4}, JetFieldEqOn U δJ_a δJ_b →
      JetFieldEqOn U (genLinStage3Step μ_w J_bg δJ_a) (genLinStage3Step μ_w J_bg δJ_b) := by
    intro μ_w δJ_a δJ_b heq w hw
    have hp : projH4 w ∈ U := hmaps hw
    obtain ⟨hlin2, _⟩ := hst J_bg.toStage2 hJ2 rfl rfl rfl rfl heq
    exact mk_eqOn (heq w hw 0) (heq w hw 1) (heq w hw 2) (heq w hw 3)
      (heq w hw 4) (heq w hw 5) (heq w hw 6) (heq w hw 7) (heq w hw 8)
      (by dsimp [genLinStage3Step]; rw [hlin2 w hw 0 1, show δJ_a.Ω₀ (projH4 w) = δJ_b.Ω₀ (projH4 w) from heq _ hp 0])
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h4 : ∀ {δJ_a δJ_b : DoubleNullJetData4}, JetFieldEqOn U δJ_a δJ_b →
      JetFieldEqOn U (genLinStage4Step J_bg δJ_a) (genLinStage4Step J_bg δJ_b) := by
    intro δJ_a δJ_b heq w hw
    have hp : projH4 w ∈ U := hmaps hw
    obtain ⟨hlin3, _⟩ := hst J_bg.toStage3 hJ3 rfl rfl rfl rfl heq
    exact mk_eqOn (heq w hw 0) (heq w hw 1) (heq w hw 2) (heq w hw 3)
      (heq w hw 4) (heq w hw 5) (heq w hw 6) (heq w hw 7) (heq w hw 8) (heq w hw 9)
      (by dsimp [genLinStage4Step]; rw [hlin3 w hw 0 2, hlin3 w hw 0 3,
            show δJ_a.g22 (projH4 w) = δJ_b.g22 (projH4 w) from heq _ hp 1,
            show δJ_a.g23 (projH4 w) = δJ_b.g23 (projH4 w) from heq _ hp 2,
            show δJ_a.g33 (projH4 w) = δJ_b.g33 (projH4 w) from heq _ hp 3])
      (by dsimp [genLinStage4Step]; rw [hlin3 w hw 0 2, hlin3 w hw 0 3,
            show δJ_a.g22 (projH4 w) = δJ_b.g22 (projH4 w) from heq _ hp 1,
            show δJ_a.g23 (projH4 w) = δJ_b.g23 (projH4 w) from heq _ hp 2,
            show δJ_a.g33 (projH4 w) = δJ_b.g33 (projH4 w) from heq _ hp 3])
      rfl rfl rfl rfl rfl rfl rfl
  have h5rhs : ∀ {δJ_a δJ_b : DoubleNullJetData4}, JetFieldEqOn U δJ_a δJ_b →
      ∀ w ∈ U, ∀ i : Fin 3, genLinStage5SymRHS J_bg δJ_a w i = genLinStage5SymRHS J_bg δJ_b w i := by
    intro δJ_a δJ_b heq w hw i
    have hp : projH4 w ∈ U := hmaps hw
    obtain ⟨_, hplin4⟩ := hst J_bg.toStage4 hJ4 rfl rfl rfl rfl heq
    have eq22 : Set.EqOn δJ_a.g22 δJ_b.g22 U := fun u hu => heq u hu 1
    have eq23 : Set.EqOn δJ_a.g23 δJ_b.g23 U := fun u hu => heq u hu 2
    have eq33 : Set.EqOn δJ_a.g33 δJ_b.g33 U := fun u hu => heq u hu 3
    unfold genLinStage5SymRHS; dsimp only
    rw [hplin4 w hw 0 (tanPairA i) (tanPairB i)]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [linStage2Mat4_eqOn_of_eqOn hU hmaps J_bg.g22 J_bg.g23 J_bg.g33 eq22 eq23 eq33 i j hp]
  exact ⟨h1, h2rhs, h2, h3, h4, h5rhs⟩

private lemma avgPhi_comp_projH4 (η : ℝ → ℝ) (F : ℝ → Vec4 → ℝ) (w : Vec4) :
    avgPhi η F (projH4 w) = avgPhi η (fun τ u => F τ (projH4 u)) w := rfl

private lemma avgPhi_bg_mul {η : ℝ → ℝ} (c : Vec4 → ℝ) (F : ℝ → Vec4 → ℝ) (w : Vec4) :
    c w * avgPhi η F w = avgPhi η (fun τ u => c u * F τ u) w :=
  (avgPhi_const_mul (c w) F w).symm

private lemma avgPhi_mul_bg {η : ℝ → ℝ} (F : ℝ → Vec4 → ℝ) (c : Vec4 → ℝ) (w : Vec4) :
    avgPhi η F w * c w = avgPhi η (fun τ u => F τ u * c u) w :=
  (avgPhi_mul_const F (c w) w).symm

private lemma avgPhi_div_bg {η : ℝ → ℝ} (F : ℝ → Vec4 → ℝ) (c : Vec4 → ℝ) (w : Vec4) :
    avgPhi η F w / c w = avgPhi η (fun τ u => F τ u / c u) w :=
  (avgPhi_div_const F (c w) w).symm

private lemma mk_jetParamSmoothOnCyl {U : Set Vec4} (δJ : ℝ → DoubleNullJetData4)
    (c0 : ParamSmoothOnCyl U fun τ => (δJ τ).Ω₀)
    (c1 : ParamSmoothOnCyl U fun τ => (δJ τ).g22)
    (c2 : ParamSmoothOnCyl U fun τ => (δJ τ).g23)
    (c3 : ParamSmoothOnCyl U fun τ => (δJ τ).g33)
    (c4 : ParamSmoothOnCyl U fun τ => (δJ τ).b12)
    (c5 : ParamSmoothOnCyl U fun τ => (δJ τ).b13)
    (c6 : ParamSmoothOnCyl U fun τ => (δJ τ).k22)
    (c7 : ParamSmoothOnCyl U fun τ => (δJ τ).k23)
    (c8 : ParamSmoothOnCyl U fun τ => (δJ τ).k33)
    (c9 : ParamSmoothOnCyl U fun τ => (δJ τ).w1)
    (c10 : ParamSmoothOnCyl U fun τ => (δJ τ).b22)
    (c11 : ParamSmoothOnCyl U fun τ => (δJ τ).b23)
    (c12 : ParamSmoothOnCyl U fun τ => (δJ τ).h22)
    (c13 : ParamSmoothOnCyl U fun τ => (δJ τ).h23)
    (c14 : ParamSmoothOnCyl U fun τ => (δJ τ).h33)
    (c15 : ParamSmoothOnCyl U fun τ => (δJ τ).w2)
    (c16 : ParamSmoothOnCyl U fun τ => (δJ τ).b32)
    (c17 : ParamSmoothOnCyl U fun τ => (δJ τ).b33)
    (c18 : ParamSmoothOnCyl U fun τ => (δJ τ).tau3) :
    JetParamSmoothOnCyl U δJ := fun k =>
  match k with
  | ⟨0, _⟩ => c0 | ⟨1, _⟩ => c1 | ⟨2, _⟩ => c2 | ⟨3, _⟩ => c3 | ⟨4, _⟩ => c4
  | ⟨5, _⟩ => c5 | ⟨6, _⟩ => c6 | ⟨7, _⟩ => c7 | ⟨8, _⟩ => c8 | ⟨9, _⟩ => c9
  | ⟨10, _⟩ => c10 | ⟨11, _⟩ => c11 | ⟨12, _⟩ => c12 | ⟨13, _⟩ => c13 | ⟨14, _⟩ => c14
  | ⟨15, _⟩ => c15 | ⟨16, _⟩ => c16 | ⟨17, _⟩ => c17 | ⟨18, _⟩ => c18
  | ⟨_ + 19, h⟩ => absurd h (by omega)

lemma mk_jetFieldEqOn {U : Set Vec4} {Ja Jb : DoubleNullJetData4}
    (h : ∀ w ∈ U,
      Ja.Ω₀ w = Jb.Ω₀ w ∧ Ja.g22 w = Jb.g22 w ∧ Ja.g23 w = Jb.g23 w ∧ Ja.g33 w = Jb.g33 w ∧
      Ja.b12 w = Jb.b12 w ∧ Ja.b13 w = Jb.b13 w ∧
      Ja.k22 w = Jb.k22 w ∧ Ja.k23 w = Jb.k23 w ∧ Ja.k33 w = Jb.k33 w ∧
      Ja.w1 w = Jb.w1 w ∧ Ja.b22 w = Jb.b22 w ∧ Ja.b23 w = Jb.b23 w ∧
      Ja.h22 w = Jb.h22 w ∧ Ja.h23 w = Jb.h23 w ∧ Ja.h33 w = Jb.h33 w ∧
      Ja.w2 w = Jb.w2 w ∧ Ja.b32 w = Jb.b32 w ∧ Ja.b33 w = Jb.b33 w ∧ Ja.tau3 w = Jb.tau3 w) :
    JetFieldEqOn U Ja Jb := fun w hw k => by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18⟩ := h w hw
  exact match k with
  | ⟨0, _⟩ => e0 | ⟨1, _⟩ => e1 | ⟨2, _⟩ => e2 | ⟨3, _⟩ => e3 | ⟨4, _⟩ => e4
  | ⟨5, _⟩ => e5 | ⟨6, _⟩ => e6 | ⟨7, _⟩ => e7 | ⟨8, _⟩ => e8 | ⟨9, _⟩ => e9
  | ⟨10, _⟩ => e10 | ⟨11, _⟩ => e11 | ⟨12, _⟩ => e12 | ⟨13, _⟩ => e13 | ⟨14, _⟩ => e14
  | ⟨15, _⟩ => e15 | ⟨16, _⟩ => e16 | ⟨17, _⟩ => e17 | ⟨18, _⟩ => e18
  | ⟨_ + 19, hh⟩ => absurd hh (by omega)

private lemma genLinStages_avgPhi_eqOn {U : Set Vec4} (hU : IsOpen U) (hmaps : MapsTo projH4 U U)
    {η : ℝ → ℝ} (hη : Continuous η)
    {J_bg : DoubleNullJetData4} (hJ : JetSmoothOnCyl U J_bg)
    (hΩ : ∀ w ∈ U, 0 < J_bg.Ω₀ w)
    (hg22 : ∀ w ∈ U, 0 < J_bg.g22 w)
    (hdet0 : ∀ w ∈ U, 0 < J_bg.g22 w * J_bg.g33 w - (J_bg.g23 w) ^ 2) :
    (∀ (μ_div : ℝ) {δJ₀ : ℝ → DoubleNullJetData4}, JetParamSmoothOnCyl U δJ₀ →
      JetParamSmoothOnCyl U (fun τ => genLinStage1Step μ_div J_bg (δJ₀ τ)) ∧
      JetFieldEqOn U (genLinStage1Step μ_div J_bg (avgPhiJet4 η δJ₀))
        (avgPhiJet4 η fun τ => genLinStage1Step μ_div J_bg (δJ₀ τ))) ∧
    (∀ {δJ₁ : ℝ → DoubleNullJetData4}, JetParamSmoothOnCyl U δJ₁ →
      (∀ i : Fin 3, ParamSmoothOnCyl U fun τ w => genLinStage2RHS J_bg (δJ₁ τ) w i) ∧
      (∀ w ∈ U, ∀ i : Fin 3,
        genLinStage2RHS J_bg (avgPhiJet4 η δJ₁) w i =
          avgPhi η (fun τ u => genLinStage2RHS J_bg (δJ₁ τ) u i) w)) ∧
    (∀ (μ_k : ℝ) {δJ₁ : ℝ → DoubleNullJetData4}, JetParamSmoothOnCyl U δJ₁ →
      JetParamSmoothOnCyl U (fun τ => genLinStage2Step μ_k J_bg (δJ₁ τ)) ∧
      JetFieldEqOn U (genLinStage2Step μ_k J_bg (avgPhiJet4 η δJ₁))
        (avgPhiJet4 η fun τ => genLinStage2Step μ_k J_bg (δJ₁ τ))) ∧
    (∀ (μ_w : ℝ) {δJ₂ : ℝ → DoubleNullJetData4}, JetParamSmoothOnCyl U δJ₂ →
      JetParamSmoothOnCyl U (fun τ => genLinStage3Step μ_w J_bg (δJ₂ τ)) ∧
      JetFieldEqOn U (genLinStage3Step μ_w J_bg (avgPhiJet4 η δJ₂))
        (avgPhiJet4 η fun τ => genLinStage3Step μ_w J_bg (δJ₂ τ))) ∧
    (∀ {δJ₃ : ℝ → DoubleNullJetData4}, JetParamSmoothOnCyl U δJ₃ →
      JetParamSmoothOnCyl U (fun τ => genLinStage4Step J_bg (δJ₃ τ)) ∧
      JetFieldEqOn U (genLinStage4Step J_bg (avgPhiJet4 η δJ₃))
        (avgPhiJet4 η fun τ => genLinStage4Step J_bg (δJ₃ τ))) ∧
    (∀ {δJ₄ : ℝ → DoubleNullJetData4}, JetParamSmoothOnCyl U δJ₄ →
      (∀ i : Fin 3, ParamSmoothOnCyl U fun τ w => genLinStage5SymRHS J_bg (δJ₄ τ) w i) ∧
      (∀ w ∈ U, ∀ i : Fin 3,
        genLinStage5SymRHS J_bg (avgPhiJet4 η δJ₄) w i =
          avgPhi η (fun τ u => genLinStage5SymRHS J_bg (δJ₄ τ) u i) w)) := by
  obtain ⟨hJ0, hJ1, hJ2, hJ3, hJ4⟩ := jetSmoothOnCyl_toStages hJ
  have b0 : ContDiffOn ℝ smoothOrder J_bg.Ω₀ U := hJ 0
  have b1 : ContDiffOn ℝ smoothOrder J_bg.g22 U := hJ 1
  have b2 : ContDiffOn ℝ smoothOrder J_bg.g23 U := hJ 2
  have b3 : ContDiffOn ℝ smoothOrder J_bg.g33 U := hJ 3
  have b4 : ContDiffOn ℝ smoothOrder J_bg.b12 U := hJ 4
  have b5 : ContDiffOn ℝ smoothOrder J_bg.b13 U := hJ 5
  have b6 : ContDiffOn ℝ smoothOrder J_bg.k22 U := hJ 6
  have b7 : ContDiffOn ℝ smoothOrder J_bg.k23 U := hJ 7
  have b8 : ContDiffOn ℝ smoothOrder J_bg.k33 U := hJ 8
  have b10 : ContDiffOn ℝ smoothOrder J_bg.b22 U := hJ 10
  have b11 : ContDiffOn ℝ smoothOrder J_bg.b23 U := hJ 11
  have b12 : ContDiffOn ℝ smoothOrder J_bg.h22 U := hJ 12
  have b13 : ContDiffOn ℝ smoothOrder J_bg.h23 U := hJ 13
  have b14 : ContDiffOn ℝ smoothOrder J_bg.h33 U := hJ 14
  have hp_bg : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f U →
      ContDiffOn ℝ smoothOrder (fun w => f (projH4 w)) U :=
    fun hf => hf.comp contDiff_projH4.contDiffOn hmaps
  have hΔ_cd : ContDiffOn ℝ smoothOrder
      (fun w => J_bg.g22 (projH4 w) * J_bg.g33 (projH4 w) - (J_bg.g23 (projH4 w)) ^ 2) U :=
    ((hp_bg b1).mul (hp_bg b3)).sub ((hp_bg b2).pow 2)
  have hΔ_ne : ∀ w ∈ U, J_bg.g22 (projH4 w) * J_bg.g33 (projH4 w) - (J_bg.g23 (projH4 w)) ^ 2 ≠ 0 :=
    fun w hw => ne_of_gt (hdet0 _ (hmaps hw))
  have h2Δ_cd : ContDiffOn ℝ smoothOrder
      (fun w => 2 * (J_bg.g22 (projH4 w) * J_bg.g33 (projH4 w) - (J_bg.g23 (projH4 w)) ^ 2)) U :=
    contDiffOn_const.mul hΔ_cd
  have h2Δ_ne : ∀ w ∈ U,
      2 * (J_bg.g22 (projH4 w) * J_bg.g33 (projH4 w) - (J_bg.g23 (projH4 w)) ^ 2) ≠ 0 :=
    fun w hw => mul_ne_zero two_ne_zero (hΔ_ne w hw)
  have hst : ∀ (J' : DoubleNullJetData4), JetSmoothOnCyl U J' →
      J'.Ω₀ = J_bg.Ω₀ → J'.g22 = J_bg.g22 → J'.g23 = J_bg.g23 → J'.g33 = J_bg.g33 →
      (∀ μ ν : Fin 4,
        ContDiffOn ℝ smoothOrder (fun w => ricci4 (jetDoubleNullMetric4 J') (projH4 w) μ ν) U) ∧
      ∀ {δJ : ℝ → DoubleNullJetData4}, JetParamSmoothOnCyl U δJ →
        (∀ μ ν : Fin 4,
          ParamSmoothOnCyl U (fun τ w =>
            linRicci4 (jetDoubleNullMetric4 J') (linJetMetric4 J' (δJ τ)) (projH4 w) μ ν)) ∧
        (∀ α μ ν : Fin 4,
          ParamSmoothOnCyl U (fun τ w =>
            pderiv4 α (fun u => linRicci4 (jetDoubleNullMetric4 J') (linJetMetric4 J' (δJ τ)) u μ ν) (projH4 w))) ∧
        (∀ w ∈ U, ∀ μ ν : Fin 4,
          linRicci4 (jetDoubleNullMetric4 J') (linJetMetric4 J' (avgPhiJet4 η δJ)) (projH4 w) μ ν =
            avgPhi η (fun τ u =>
              linRicci4 (jetDoubleNullMetric4 J') (linJetMetric4 J' (δJ τ)) (projH4 u) μ ν) w) ∧
        (∀ w ∈ U, ∀ α μ ν : Fin 4,
          pderiv4 α (fun u => linRicci4 (jetDoubleNullMetric4 J') (linJetMetric4 J' (avgPhiJet4 η δJ)) u μ ν) (projH4 w) =
            avgPhi η (fun τ u =>
              pderiv4 α (fun y => linRicci4 (jetDoubleNullMetric4 J') (linJetMetric4 J' (δJ τ)) y μ ν) (projH4 u)) w) := by
    intro J' hJ' eΩ e22 e23 e33
    obtain ⟨hsub_W, hW_open, hmaps_W, hM_cd, hdet_ne, hRic_cd⟩ := cylDom4_props hU hmaps hJ'
      (fun w hw => eΩ ▸ hΩ w hw) (fun w hw => e22 ▸ hg22 w hw)
      (fun w hw => by rw [e22, e23, e33]; exact hdet0 w hw)
    refine ⟨hRic_cd, fun {δJ} hδJ => ?_⟩
    have hmaps_WW : MapsTo projH4 (cylDom4 U J') (cylDom4 U J') :=
      fun _ hw => hmaps_W (hsub_W hw)
    have hJ'_W : JetSmoothOnCyl (cylDom4 U J') J' := fun k => (hJ' k).mono hsub_W
    have hδJ_W : JetParamSmoothOnCyl (cylDom4 U J') δJ := fun k => (hδJ k).mono hsub_W
    obtain ⟨hmet_sm, hmet_eq⟩ := linJetMetric4_avgPhi_eqOn hmaps_WW hη hJ'_W hδJ_W
    obtain ⟨hR_sm, hpR_sm, hR_eq, hpR_eq⟩ := linRicci4_avgPhi_eqOn hW_open hη hM_cd hdet_ne hmet_sm
    obtain ⟨hcongr_R, hcongr_pR⟩ := linRicci4_eqOn_of_eqOn hW_open (jetDoubleNullMetric4 J')
      (g₁ := linJetMetric4 J' (avgPhiJet4 η δJ))
      (g₂ := fun w a d => avgPhi η (fun τ u => linJetMetric4 J' (δJ τ) u a d) w)
      (fun w hw => by ext a d; exact hmet_eq w hw a d)
    exact ⟨fun μ ν => ParamSmoothOnCyl.comp_projH4 hmaps_W (hR_sm μ ν),
      fun α μ ν => ParamSmoothOnCyl.comp_projH4 hmaps_W (hpR_sm α μ ν),
      fun w hw μ ν =>
        (hcongr_R (projH4 w) (hmaps_W hw) μ ν).trans (hR_eq (projH4 w) (hmaps_W hw) μ ν),
      fun w hw α μ ν =>
        (hcongr_pR (projH4 w) (hmaps_W hw) α μ ν).trans (hpR_eq (projH4 w) (hmaps_W hw) α μ ν)⟩
  have hzero_sm : ParamSmoothOnCyl U (fun _ _ => (0 : ℝ)) := ParamSmoothOnCyl.const_val U 0
  have hz_avg : ∀ w : Vec4, (0 : ℝ) = avgPhi η (fun _ _ => (0 : ℝ)) w :=
    fun w => (avgPhi_zero η w).symm
  -- Stage 1:
  have h1 : ∀ (μ_div : ℝ) {δJ₀ : ℝ → DoubleNullJetData4}, JetParamSmoothOnCyl U δJ₀ →
      JetParamSmoothOnCyl U (fun τ => genLinStage1Step μ_div J_bg (δJ₀ τ)) ∧
      JetFieldEqOn U (genLinStage1Step μ_div J_bg (avgPhiJet4 η δJ₀))
        (avgPhiJet4 η fun τ => genLinStage1Step μ_div J_bg (δJ₀ τ)) := by
    intro μ_div δJ₀ hδ0
    have d0 : ParamSmoothOnCyl U (fun τ => (δJ₀ τ).Ω₀) := hδ0 0
    have d1 : ParamSmoothOnCyl U (fun τ => (δJ₀ τ).g22) := hδ0 1
    have d2 : ParamSmoothOnCyl U (fun τ => (δJ₀ τ).g23) := hδ0 2
    have d3 : ParamSmoothOnCyl U (fun τ => (δJ₀ τ).g33) := hδ0 3
    obtain ⟨hRic0_cd, hst0⟩ := hst J_bg.toStage0 hJ0 rfl rfl rfl rfl
    obtain ⟨hlin0_sm, _, hlin0_eq, _⟩ := hst0 hδ0
    have hquo_sm : ParamSmoothOnCyl U (fun τ w => 2 * (δJ₀ τ).Ω₀ w / J_bg.Ω₀ w) :=
      ((ParamSmoothOnCyl.const_val U 2).mul d0).div_bg b0 fun w hw => (hΩ w hw).ne'
    have hdquo_sm : ParamSmoothOnCyl U
        (fun τ w => pderiv4 1 (fun y => 2 * (δJ₀ τ).Ω₀ y / J_bg.Ω₀ y) (projH4 w)) :=
      ParamSmoothOnCyl.comp_projH4 hmaps (paramSmooth_pderiv4 hU 1 hquo_sm)
    have hdg22_sm : ParamSmoothOnCyl U (fun τ w => pderiv4 1 (δJ₀ τ).g22 (projH4 w)) :=
      ParamSmoothOnCyl.comp_projH4 hmaps (paramSmooth_pderiv4 hU 1 d1)
    have hdg23_sm : ParamSmoothOnCyl U (fun τ w => pderiv4 1 (δJ₀ τ).g23 (projH4 w)) :=
      ParamSmoothOnCyl.comp_projH4 hmaps (paramSmooth_pderiv4 hU 1 d2)
    have hdg33_sm : ParamSmoothOnCyl U (fun τ w => pderiv4 1 (δJ₀ τ).g33 (projH4 w)) :=
      ParamSmoothOnCyl.comp_projH4 hmaps (paramSmooth_pderiv4 hU 1 d3)
    have htr_num_sm : ParamSmoothOnCyl U (fun τ w =>
        J_bg.g33 (projH4 w) * pderiv4 1 (δJ₀ τ).g22 (projH4 w) +
          J_bg.g22 (projH4 w) * pderiv4 1 (δJ₀ τ).g33 (projH4 w) -
          2 * J_bg.g23 (projH4 w) * pderiv4 1 (δJ₀ τ).g23 (projH4 w)) :=
      (((paramSmooth_const_tau (hp_bg b3)).mul hdg22_sm).add
        ((paramSmooth_const_tau (hp_bg b1)).mul hdg33_sm)).sub
        (((ParamSmoothOnCyl.const_val U 2).mul (paramSmooth_const_tau (hp_bg b2))).mul hdg23_sm)
    have htr_sm : ParamSmoothOnCyl U (fun τ w =>
        (J_bg.g33 (projH4 w) * pderiv4 1 (δJ₀ τ).g22 (projH4 w) +
          J_bg.g22 (projH4 w) * pderiv4 1 (δJ₀ τ).g33 (projH4 w) -
          2 * J_bg.g23 (projH4 w) * pderiv4 1 (δJ₀ τ).g23 (projH4 w)) /
        (2 * (J_bg.g22 (projH4 w) * J_bg.g33 (projH4 w) - (J_bg.g23 (projH4 w)) ^ 2))) :=
      htr_num_sm.div_bg h2Δ_cd h2Δ_ne
    have hdrift_sm := hdquo_sm.sub htr_sm
    have hP2bg_cd : ContDiffOn ℝ smoothOrder
        (fun w => -(J_bg.g22 (projH4 w) * J_bg.b12 (projH4 w) +
          J_bg.g23 (projH4 w) * J_bg.b13 (projH4 w))) U :=
      (((hp_bg b1).mul (hp_bg b4)).add ((hp_bg b2).mul (hp_bg b5))).neg
    have hP3bg_cd : ContDiffOn ℝ smoothOrder
        (fun w => -(J_bg.g23 (projH4 w) * J_bg.b12 (projH4 w) +
          J_bg.g33 (projH4 w) * J_bg.b13 (projH4 w))) U :=
      (((hp_bg b2).mul (hp_bg b4)).add ((hp_bg b3).mul (hp_bg b5))).neg
    have hpΩ : ParamSmoothOnCyl U (fun τ w => (δJ₀ τ).Ω₀ (projH4 w)) :=
      ParamSmoothOnCyl.comp_projH4 hmaps d0
    have hp22 : ParamSmoothOnCyl U (fun τ w => (δJ₀ τ).g22 (projH4 w)) :=
      ParamSmoothOnCyl.comp_projH4 hmaps d1
    have hp23 : ParamSmoothOnCyl U (fun τ w => (δJ₀ τ).g23 (projH4 w)) :=
      ParamSmoothOnCyl.comp_projH4 hmaps d2
    have hp33 : ParamSmoothOnCyl U (fun τ w => (δJ₀ τ).g33 (projH4 w)) :=
      ParamSmoothOnCyl.comp_projH4 hmaps d3
    have h4Ω2_cd : ContDiffOn ℝ smoothOrder (fun w => 4 * (J_bg.Ω₀ (projH4 w)) ^ 2) U :=
      contDiffOn_const.mul ((hp_bg b0).pow 2)
    have h8ΩR12_cd : ContDiffOn ℝ smoothOrder
        (fun w => 8 * J_bg.Ω₀ (projH4 w) * ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 w) 1 2) U :=
      (contDiffOn_const.mul (hp_bg b0)).mul (hRic0_cd 1 2)
    have h8ΩR13_cd : ContDiffOn ℝ smoothOrder
        (fun w => 8 * J_bg.Ω₀ (projH4 w) * ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 w) 1 3) U :=
      (contDiffOn_const.mul (hp_bg b0)).mul (hRic0_cd 1 3)
    have sP2a := hdrift_sm.mul (paramSmooth_const_tau hP2bg_cd)
    have sP2b := (paramSmooth_const_tau h4Ω2_cd).mul (hlin0_sm 1 2)
    have sP2c : ParamSmoothOnCyl U (fun τ w =>
        8 * J_bg.Ω₀ (projH4 w) * (δJ₀ τ).Ω₀ (projH4 w) *
          ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 w) 1 2) := by
      have hfn : (fun τ w => 8 * J_bg.Ω₀ (projH4 w) * (δJ₀ τ).Ω₀ (projH4 w) *
          ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 w) 1 2) =
          fun τ w => (8 * J_bg.Ω₀ (projH4 w) *
            ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 w) 1 2) * (δJ₀ τ).Ω₀ (projH4 w) := by
        ext τ w; ring
      rw [hfn]; exact (paramSmooth_const_tau h8ΩR12_cd).mul hpΩ
    have sP2 := ((sP2a.sub sP2b).sub sP2c).div_const μ_div
    have sP3a := hdrift_sm.mul (paramSmooth_const_tau hP3bg_cd)
    have sP3b := (paramSmooth_const_tau h4Ω2_cd).mul (hlin0_sm 1 3)
    have sP3c : ParamSmoothOnCyl U (fun τ w =>
        8 * J_bg.Ω₀ (projH4 w) * (δJ₀ τ).Ω₀ (projH4 w) *
          ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 w) 1 3) := by
      have hfn : (fun τ w => 8 * J_bg.Ω₀ (projH4 w) * (δJ₀ τ).Ω₀ (projH4 w) *
          ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 w) 1 3) =
          fun τ w => (8 * J_bg.Ω₀ (projH4 w) *
            ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 w) 1 3) * (δJ₀ τ).Ω₀ (projH4 w) := by
        ext τ w; ring
      rw [hfn]; exact (paramSmooth_const_tau h8ΩR13_cd).mul hpΩ
    have sP3 := ((sP3a.sub sP3b).sub sP3c).div_const μ_div
    have sq2_b : ParamSmoothOnCyl U (fun τ w => (δJ₀ τ).g22 (projH4 w) * J_bg.b12 (projH4 w)) :=
      hp22.mul (paramSmooth_const_tau (hp_bg b4))
    have sq2_c : ParamSmoothOnCyl U (fun τ w => (δJ₀ τ).g23 (projH4 w) * J_bg.b13 (projH4 w)) :=
      hp23.mul (paramSmooth_const_tau (hp_bg b5))
    have sq2 := (sP2.add sq2_b).add sq2_c
    have sq3_b : ParamSmoothOnCyl U (fun τ w => (δJ₀ τ).g23 (projH4 w) * J_bg.b12 (projH4 w)) :=
      hp23.mul (paramSmooth_const_tau (hp_bg b4))
    have sq3_c : ParamSmoothOnCyl U (fun τ w => (δJ₀ τ).g33 (projH4 w) * J_bg.b13 (projH4 w)) :=
      hp33.mul (paramSmooth_const_tau (hp_bg b5))
    have sq3 := (sP3.add sq3_b).add sq3_c
    have sb12 := ((((paramSmooth_const_tau (hp_bg b3)).mul sq2).sub
      ((paramSmooth_const_tau (hp_bg b2)).mul sq3)).neg).div_bg hΔ_cd hΔ_ne
    have sb13 := (((((paramSmooth_const_tau (hp_bg b2).neg)).mul sq2).add
      ((paramSmooth_const_tau (hp_bg b1)).mul sq3)).neg).div_bg hΔ_cd hΔ_ne
    refine ⟨mk_jetParamSmoothOnCyl _ d0 d1 d2 d3 sb12 sb13
      hzero_sm hzero_sm hzero_sm hzero_sm hzero_sm hzero_sm hzero_sm hzero_sm hzero_sm
      hzero_sm hzero_sm hzero_sm hzero_sm,
      mk_jetFieldEqOn fun w hw => ?_⟩
    have hp : projH4 w ∈ U := hmaps hw
    have hdquo_eq : pderiv4 1 (fun u => 2 * (avgPhiJet4 η δJ₀).Ω₀ u / J_bg.Ω₀ u) (projH4 w) =
        avgPhi η (fun τ u => pderiv4 1 (fun y => 2 * (δJ₀ τ).Ω₀ y / J_bg.Ω₀ y) (projH4 u)) w := by
      have hfn : (fun u => 2 * (avgPhiJet4 η δJ₀).Ω₀ u / J_bg.Ω₀ u) =
          avgPhi η (fun τ y => 2 * (δJ₀ τ).Ω₀ y / J_bg.Ω₀ y) := by
        ext u; change 2 * avgPhi η (fun τ => (δJ₀ τ).Ω₀) u / J_bg.Ω₀ u = _
        rw [← avgPhi_const_mul 2, avgPhi_div_bg]
      rw [hfn, pderiv4_avgPhi_eqOn hU hη hquo_sm 1 hp]; rfl
    have hdrift_eq :
        pderiv4 1 (fun u => 2 * (avgPhiJet4 η δJ₀).Ω₀ u / J_bg.Ω₀ u) (projH4 w) -
          (J_bg.g33 (projH4 w) * pderiv4 1 (avgPhiJet4 η δJ₀).g22 (projH4 w) +
            J_bg.g22 (projH4 w) * pderiv4 1 (avgPhiJet4 η δJ₀).g33 (projH4 w) -
            2 * J_bg.g23 (projH4 w) * pderiv4 1 (avgPhiJet4 η δJ₀).g23 (projH4 w)) /
          (2 * (J_bg.g22 (projH4 w) * J_bg.g33 (projH4 w) - (J_bg.g23 (projH4 w)) ^ 2)) =
        avgPhi η (fun τ u =>
          pderiv4 1 (fun y => 2 * (δJ₀ τ).Ω₀ y / J_bg.Ω₀ y) (projH4 u) -
            (J_bg.g33 (projH4 u) * pderiv4 1 (δJ₀ τ).g22 (projH4 u) +
              J_bg.g22 (projH4 u) * pderiv4 1 (δJ₀ τ).g33 (projH4 u) -
              2 * J_bg.g23 (projH4 u) * pderiv4 1 (δJ₀ τ).g23 (projH4 u)) /
            (2 * (J_bg.g22 (projH4 u) * J_bg.g33 (projH4 u) - (J_bg.g23 (projH4 u)) ^ 2))) w := by
      change pderiv4 1 (fun u => 2 * (avgPhiJet4 η δJ₀).Ω₀ u / J_bg.Ω₀ u) (projH4 w) -
        (J_bg.g33 (projH4 w) * pderiv4 1 (avgPhi η fun τ => (δJ₀ τ).g22) (projH4 w) +
          J_bg.g22 (projH4 w) * pderiv4 1 (avgPhi η fun τ => (δJ₀ τ).g33) (projH4 w) -
          2 * J_bg.g23 (projH4 w) * pderiv4 1 (avgPhi η fun τ => (δJ₀ τ).g23) (projH4 w)) / _ = _
      rw [hdquo_eq,
          pderiv4_avgPhi_eqOn hU hη d1 1 hp,
          pderiv4_avgPhi_eqOn hU hη d3 1 hp,
          pderiv4_avgPhi_eqOn hU hη d2 1 hp,
          avgPhi_comp_projH4, avgPhi_comp_projH4, avgPhi_comp_projH4,
          avgPhi_bg_mul (fun u => J_bg.g33 (projH4 u)),
          avgPhi_bg_mul (fun u => J_bg.g22 (projH4 u)),
          avgPhi_bg_mul (fun u => 2 * J_bg.g23 (projH4 u))]
      have heq_mul : avgPhi η (fun τ u => (2 * J_bg.g23 (projH4 u)) * pderiv4 1 (δJ₀ τ).g23 (projH4 u)) w =
          avgPhi η (fun τ u => 2 * J_bg.g23 (projH4 u) * pderiv4 1 (δJ₀ τ).g23 (projH4 u)) w := rfl
      rw [heq_mul,
          ← avgPhi_add hη ((paramSmooth_const_tau (hp_bg b3)).mul hdg22_sm)
            ((paramSmooth_const_tau (hp_bg b1)).mul hdg33_sm) hw,
          ← avgPhi_sub hη (((paramSmooth_const_tau (hp_bg b3)).mul hdg22_sm).add
            ((paramSmooth_const_tau (hp_bg b1)).mul hdg33_sm))
            (((ParamSmoothOnCyl.const_val U 2).mul (paramSmooth_const_tau (hp_bg b2))).mul hdg23_sm) hw,
          avgPhi_div_bg _ (fun u => 2 * (J_bg.g22 (projH4 u) * J_bg.g33 (projH4 u) - (J_bg.g23 (projH4 u)) ^ 2)),
          ← avgPhi_sub hη hdquo_sm htr_sm hw]
    have h8_12 :
        8 * J_bg.Ω₀ (projH4 w) * (avgPhiJet4 η δJ₀).Ω₀ (projH4 w) *
          ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 w) 1 2 =
        avgPhi η (fun τ u =>
          8 * J_bg.Ω₀ (projH4 u) * (δJ₀ τ).Ω₀ (projH4 u) *
            ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 u) 1 2) w := by
      change 8 * J_bg.Ω₀ (projH4 w) * avgPhi η (fun τ => (δJ₀ τ).Ω₀) (projH4 w) * _ = _
      rw [avgPhi_comp_projH4]
      have hmul : 8 * J_bg.Ω₀ (projH4 w) * avgPhi η (fun τ u => (δJ₀ τ).Ω₀ (projH4 u)) w *
          ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 w) 1 2 =
          (8 * J_bg.Ω₀ (projH4 w) * ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 w) 1 2) *
            avgPhi η (fun τ u => (δJ₀ τ).Ω₀ (projH4 u)) w := by ring
      rw [hmul, avgPhi_bg_mul (fun u => 8 * J_bg.Ω₀ (projH4 u) *
        ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 u) 1 2)]
      congr 1; ext τ u; ring
    have h8_13 :
        8 * J_bg.Ω₀ (projH4 w) * (avgPhiJet4 η δJ₀).Ω₀ (projH4 w) *
          ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 w) 1 3 =
        avgPhi η (fun τ u =>
          8 * J_bg.Ω₀ (projH4 u) * (δJ₀ τ).Ω₀ (projH4 u) *
            ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 u) 1 3) w := by
      change 8 * J_bg.Ω₀ (projH4 w) * avgPhi η (fun τ => (δJ₀ τ).Ω₀) (projH4 w) * _ = _
      rw [avgPhi_comp_projH4]
      have hmul : 8 * J_bg.Ω₀ (projH4 w) * avgPhi η (fun τ u => (δJ₀ τ).Ω₀ (projH4 u)) w *
          ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 w) 1 3 =
          (8 * J_bg.Ω₀ (projH4 w) * ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 w) 1 3) *
            avgPhi η (fun τ u => (δJ₀ τ).Ω₀ (projH4 u)) w := by ring
      rw [hmul, avgPhi_bg_mul (fun u => 8 * J_bg.Ω₀ (projH4 u) *
        ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 u) 1 3)]
      congr 1; ext τ u; ring
    have hq2_eq :
        ((pderiv4 1 (fun u => 2 * (avgPhiJet4 η δJ₀).Ω₀ u / J_bg.Ω₀ u) (projH4 w) -
          (J_bg.g33 (projH4 w) * pderiv4 1 (avgPhiJet4 η δJ₀).g22 (projH4 w) +
            J_bg.g22 (projH4 w) * pderiv4 1 (avgPhiJet4 η δJ₀).g33 (projH4 w) -
            2 * J_bg.g23 (projH4 w) * pderiv4 1 (avgPhiJet4 η δJ₀).g23 (projH4 w)) /
          (2 * (J_bg.g22 (projH4 w) * J_bg.g33 (projH4 w) - (J_bg.g23 (projH4 w)) ^ 2))) *
          (-(J_bg.g22 (projH4 w) * J_bg.b12 (projH4 w) + J_bg.g23 (projH4 w) * J_bg.b13 (projH4 w))) -
          4 * (J_bg.Ω₀ (projH4 w)) ^ 2 *
            linRicci4 (jetDoubleNullMetric4 J_bg.toStage0) (linJetMetric4 J_bg.toStage0 (avgPhiJet4 η δJ₀)) (projH4 w) 1 2 -
          8 * J_bg.Ω₀ (projH4 w) * (avgPhiJet4 η δJ₀).Ω₀ (projH4 w) *
            ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 w) 1 2) / μ_div +
        (avgPhiJet4 η δJ₀).g22 (projH4 w) * J_bg.b12 (projH4 w) +
        (avgPhiJet4 η δJ₀).g23 (projH4 w) * J_bg.b13 (projH4 w) =
        avgPhi η (fun τ u =>
          ((pderiv4 1 (fun y => 2 * (δJ₀ τ).Ω₀ y / J_bg.Ω₀ y) (projH4 u) -
            (J_bg.g33 (projH4 u) * pderiv4 1 (δJ₀ τ).g22 (projH4 u) +
              J_bg.g22 (projH4 u) * pderiv4 1 (δJ₀ τ).g33 (projH4 u) -
              2 * J_bg.g23 (projH4 u) * pderiv4 1 (δJ₀ τ).g23 (projH4 u)) /
            (2 * (J_bg.g22 (projH4 u) * J_bg.g33 (projH4 u) - (J_bg.g23 (projH4 u)) ^ 2))) *
            (-(J_bg.g22 (projH4 u) * J_bg.b12 (projH4 u) + J_bg.g23 (projH4 u) * J_bg.b13 (projH4 u))) -
            4 * (J_bg.Ω₀ (projH4 u)) ^ 2 *
              linRicci4 (jetDoubleNullMetric4 J_bg.toStage0) (linJetMetric4 J_bg.toStage0 (δJ₀ τ)) (projH4 u) 1 2 -
            8 * J_bg.Ω₀ (projH4 u) * (δJ₀ τ).Ω₀ (projH4 u) *
              ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 u) 1 2) / μ_div +
          (δJ₀ τ).g22 (projH4 u) * J_bg.b12 (projH4 u) +
          (δJ₀ τ).g23 (projH4 u) * J_bg.b13 (projH4 u)) w := by
      have eg22 : (avgPhiJet4 η δJ₀).g22 (projH4 w) = avgPhi η (fun τ u => (δJ₀ τ).g22 (projH4 u)) w := rfl
      have eg23 : (avgPhiJet4 η δJ₀).g23 (projH4 w) = avgPhi η (fun τ u => (δJ₀ τ).g23 (projH4 u)) w := rfl
      rw [hdrift_eq, hlin0_eq w hw 1 2, h8_12, eg22, eg23,
          avgPhi_mul_bg _ (fun u => -(J_bg.g22 (projH4 u) * J_bg.b12 (projH4 u) + J_bg.g23 (projH4 u) * J_bg.b13 (projH4 u))),
          avgPhi_bg_mul (fun u => 4 * (J_bg.Ω₀ (projH4 u)) ^ 2),
          ← avgPhi_sub hη sP2a sP2b hw,
          ← avgPhi_sub hη (sP2a.sub sP2b) sP2c hw,
          ← avgPhi_div_const _ μ_div w,
          avgPhi_mul_bg _ (fun u => J_bg.b12 (projH4 u)),
          avgPhi_mul_bg _ (fun u => J_bg.b13 (projH4 u)),
          ← avgPhi_add hη sP2 sq2_b hw,
          ← avgPhi_add hη (sP2.add sq2_b) sq2_c hw]
    have hq3_eq :
        ((pderiv4 1 (fun u => 2 * (avgPhiJet4 η δJ₀).Ω₀ u / J_bg.Ω₀ u) (projH4 w) -
          (J_bg.g33 (projH4 w) * pderiv4 1 (avgPhiJet4 η δJ₀).g22 (projH4 w) +
            J_bg.g22 (projH4 w) * pderiv4 1 (avgPhiJet4 η δJ₀).g33 (projH4 w) -
            2 * J_bg.g23 (projH4 w) * pderiv4 1 (avgPhiJet4 η δJ₀).g23 (projH4 w)) /
          (2 * (J_bg.g22 (projH4 w) * J_bg.g33 (projH4 w) - (J_bg.g23 (projH4 w)) ^ 2))) *
          (-(J_bg.g23 (projH4 w) * J_bg.b12 (projH4 w) + J_bg.g33 (projH4 w) * J_bg.b13 (projH4 w))) -
          4 * (J_bg.Ω₀ (projH4 w)) ^ 2 *
            linRicci4 (jetDoubleNullMetric4 J_bg.toStage0) (linJetMetric4 J_bg.toStage0 (avgPhiJet4 η δJ₀)) (projH4 w) 1 3 -
          8 * J_bg.Ω₀ (projH4 w) * (avgPhiJet4 η δJ₀).Ω₀ (projH4 w) *
            ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 w) 1 3) / μ_div +
        (avgPhiJet4 η δJ₀).g23 (projH4 w) * J_bg.b12 (projH4 w) +
        (avgPhiJet4 η δJ₀).g33 (projH4 w) * J_bg.b13 (projH4 w) =
        avgPhi η (fun τ u =>
          ((pderiv4 1 (fun y => 2 * (δJ₀ τ).Ω₀ y / J_bg.Ω₀ y) (projH4 u) -
            (J_bg.g33 (projH4 u) * pderiv4 1 (δJ₀ τ).g22 (projH4 u) +
              J_bg.g22 (projH4 u) * pderiv4 1 (δJ₀ τ).g33 (projH4 u) -
              2 * J_bg.g23 (projH4 u) * pderiv4 1 (δJ₀ τ).g23 (projH4 u)) /
            (2 * (J_bg.g22 (projH4 u) * J_bg.g33 (projH4 u) - (J_bg.g23 (projH4 u)) ^ 2))) *
            (-(J_bg.g23 (projH4 u) * J_bg.b12 (projH4 u) + J_bg.g33 (projH4 u) * J_bg.b13 (projH4 u))) -
            4 * (J_bg.Ω₀ (projH4 u)) ^ 2 *
              linRicci4 (jetDoubleNullMetric4 J_bg.toStage0) (linJetMetric4 J_bg.toStage0 (δJ₀ τ)) (projH4 u) 1 3 -
            8 * J_bg.Ω₀ (projH4 u) * (δJ₀ τ).Ω₀ (projH4 u) *
              ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 u) 1 3) / μ_div +
          (δJ₀ τ).g23 (projH4 u) * J_bg.b12 (projH4 u) +
          (δJ₀ τ).g33 (projH4 u) * J_bg.b13 (projH4 u)) w := by
      have eg23 : (avgPhiJet4 η δJ₀).g23 (projH4 w) = avgPhi η (fun τ u => (δJ₀ τ).g23 (projH4 u)) w := rfl
      have eg33 : (avgPhiJet4 η δJ₀).g33 (projH4 w) = avgPhi η (fun τ u => (δJ₀ τ).g33 (projH4 u)) w := rfl
      rw [hdrift_eq, hlin0_eq w hw 1 3, h8_13, eg23, eg33,
          avgPhi_mul_bg _ (fun u => -(J_bg.g23 (projH4 u) * J_bg.b12 (projH4 u) + J_bg.g33 (projH4 u) * J_bg.b13 (projH4 u))),
          avgPhi_bg_mul (fun u => 4 * (J_bg.Ω₀ (projH4 u)) ^ 2),
          ← avgPhi_sub hη sP3a sP3b hw,
          ← avgPhi_sub hη (sP3a.sub sP3b) sP3c hw,
          ← avgPhi_div_const _ μ_div w,
          avgPhi_mul_bg _ (fun u => J_bg.b12 (projH4 u)),
          avgPhi_mul_bg _ (fun u => J_bg.b13 (projH4 u)),
          ← avgPhi_add hη sP3 sq3_b hw,
          ← avgPhi_add hη (sP3.add sq3_b) sq3_c hw]
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_,
      hz_avg w, hz_avg w, hz_avg w, hz_avg w, hz_avg w, hz_avg w, hz_avg w, hz_avg w, hz_avg w,
      hz_avg w, hz_avg w, hz_avg w, hz_avg w⟩
    · change (genLinStage1Step μ_div J_bg (avgPhiJet4 η δJ₀)).b12 w =
        avgPhi η (fun τ => (genLinStage1Step μ_div J_bg (δJ₀ τ)).b12) w
      dsimp only [genLinStage1Step]
      rw [hq2_eq, hq3_eq,
          avgPhi_bg_mul (fun u => J_bg.g33 (projH4 u)),
          avgPhi_bg_mul (fun u => J_bg.g23 (projH4 u)),
          ← avgPhi_sub hη ((paramSmooth_const_tau (hp_bg b3)).mul sq2)
            ((paramSmooth_const_tau (hp_bg b2)).mul sq3) hw,
          ← avgPhi_neg,
          avgPhi_div_bg _ (fun u => J_bg.g22 (projH4 u) * J_bg.g33 (projH4 u) - (J_bg.g23 (projH4 u)) ^ 2)]
    · change (genLinStage1Step μ_div J_bg (avgPhiJet4 η δJ₀)).b13 w =
        avgPhi η (fun τ => (genLinStage1Step μ_div J_bg (δJ₀ τ)).b13) w
      dsimp only [genLinStage1Step]
      rw [hq2_eq, hq3_eq,
          avgPhi_bg_mul (fun u => -J_bg.g23 (projH4 u)),
          avgPhi_bg_mul (fun u => J_bg.g22 (projH4 u)),
          ← avgPhi_add hη ((paramSmooth_const_tau (hp_bg b2).neg).mul sq2)
            ((paramSmooth_const_tau (hp_bg b1)).mul sq3) hw,
          ← avgPhi_neg,
          avgPhi_div_bg _ (fun u => J_bg.g22 (projH4 u) * J_bg.g33 (projH4 u) - (J_bg.g23 (projH4 u)) ^ 2)]
  -- Stage 2 RHS:
  have h2rhs : ∀ {δJ₁ : ℝ → DoubleNullJetData4}, JetParamSmoothOnCyl U δJ₁ →
      (∀ i : Fin 3, ParamSmoothOnCyl U fun τ w => genLinStage2RHS J_bg (δJ₁ τ) w i) ∧
      (∀ w ∈ U, ∀ i : Fin 3,
        genLinStage2RHS J_bg (avgPhiJet4 η δJ₁) w i =
          avgPhi η (fun τ u => genLinStage2RHS J_bg (δJ₁ τ) u i) w) := by
    intro δJ₁ hδ1
    have d0 : ParamSmoothOnCyl U (fun τ => (δJ₁ τ).Ω₀) := hδ1 0
    have d1 : ParamSmoothOnCyl U (fun τ => (δJ₁ τ).g22) := hδ1 1
    have d2 : ParamSmoothOnCyl U (fun τ => (δJ₁ τ).g23) := hδ1 2
    have d3 : ParamSmoothOnCyl U (fun τ => (δJ₁ τ).g33) := hδ1 3
    obtain ⟨hRic1_cd, hst1⟩ := hst J_bg.toStage1 hJ1 rfl rfl rfl rfl
    obtain ⟨hlin1_sm, _, hlin1_eq, _⟩ := hst1 hδ1
    have hΔ_direct : ∀ w ∈ U, J_bg.g22 w * J_bg.g33 w - (J_bg.g23 w) ^ 2 ≠ 0 :=
      fun w hw => ne_of_gt (hdet0 w hw)
    have hmat := fun i j : Fin 3 =>
      linStage2Mat4_avgPhi_eqOn hU hmaps hη b1 b2 b3 hΔ_direct d1 d2 d3 i j
    have hk_cd : ∀ j : Fin 3,
        ContDiffOn ℝ smoothOrder (fun w => ![J_bg.k22 (projH4 w), J_bg.k23 (projH4 w), J_bg.k33 (projH4 w)] j) U := by
      intro j; fin_cases j
      · exact hp_bg b6
      · exact hp_bg b7
      · exact hp_bg b8
    have hterm_sm : ∀ i j : Fin 3, ParamSmoothOnCyl U (fun τ w =>
        linStage2Mat4 J_bg.g22 J_bg.g23 J_bg.g33 (δJ₁ τ).g22 (δJ₁ τ).g23 (δJ₁ τ).g33 i j (projH4 w) *
          ![J_bg.k22 (projH4 w), J_bg.k23 (projH4 w), J_bg.k33 (projH4 w)] j) :=
      fun i j => (ParamSmoothOnCyl.comp_projH4 hmaps (hmat i j).1).mul (paramSmooth_const_tau (hk_cd j))
    have hsum_sm : ∀ i : Fin 3, ParamSmoothOnCyl U (fun τ w =>
        ∑ j : Fin 3,
          linStage2Mat4 J_bg.g22 J_bg.g23 J_bg.g33 (δJ₁ τ).g22 (δJ₁ τ).g23 (δJ₁ τ).g33 i j (projH4 w) *
            ![J_bg.k22 (projH4 w), J_bg.k23 (projH4 w), J_bg.k33 (projH4 w)] j) :=
      fun i => ContDiffOn.sum fun j _ => hterm_sm i j
    have h2Ω2_cd : ContDiffOn ℝ smoothOrder (fun w => 2 * (J_bg.Ω₀ (projH4 w)) ^ 2) U :=
      contDiffOn_const.mul ((hp_bg b0).pow 2)
    have hs2b : ∀ i : Fin 3, ParamSmoothOnCyl U (fun τ w =>
        2 * (J_bg.Ω₀ (projH4 w)) ^ 2 *
          linRicci4 (jetDoubleNullMetric4 J_bg.toStage1) (linJetMetric4 J_bg.toStage1 (δJ₁ τ))
            (projH4 w) (tanPairA i) (tanPairB i)) :=
      fun i => (paramSmooth_const_tau h2Ω2_cd).mul (hlin1_sm (tanPairA i) (tanPairB i))
    have hs2c : ∀ i : Fin 3, ParamSmoothOnCyl U (fun τ w =>
        4 * J_bg.Ω₀ (projH4 w) * (δJ₁ τ).Ω₀ (projH4 w) *
          ricci4 (jetDoubleNullMetric4 J_bg.toStage1) (projH4 w) (tanPairA i) (tanPairB i)) := by
      intro i
      have hfn : (fun τ w => 4 * J_bg.Ω₀ (projH4 w) * (δJ₁ τ).Ω₀ (projH4 w) *
          ricci4 (jetDoubleNullMetric4 J_bg.toStage1) (projH4 w) (tanPairA i) (tanPairB i)) =
          fun τ w => (4 * J_bg.Ω₀ (projH4 w) *
            ricci4 (jetDoubleNullMetric4 J_bg.toStage1) (projH4 w) (tanPairA i) (tanPairB i)) *
            (δJ₁ τ).Ω₀ (projH4 w) := by ext τ w; ring
      rw [hfn]
      exact (paramSmooth_const_tau
        ((contDiffOn_const.mul (hp_bg b0)).mul (hRic1_cd (tanPairA i) (tanPairB i)))).mul
        (ParamSmoothOnCyl.comp_projH4 hmaps d0)
    refine ⟨fun i => ((hsum_sm i).sub (hs2b i)).sub (hs2c i), fun w hw i => ?_⟩
    have hp : projH4 w ∈ U := hmaps hw
    have hsum_eq :
        (∑ j : Fin 3,
          linStage2Mat4 J_bg.g22 J_bg.g23 J_bg.g33 (avgPhiJet4 η δJ₁).g22 (avgPhiJet4 η δJ₁).g23
            (avgPhiJet4 η δJ₁).g33 i j (projH4 w) *
            ![J_bg.k22 (projH4 w), J_bg.k23 (projH4 w), J_bg.k33 (projH4 w)] j) =
        avgPhi η (fun τ u =>
          ∑ j : Fin 3,
            linStage2Mat4 J_bg.g22 J_bg.g23 J_bg.g33 (δJ₁ τ).g22 (δJ₁ τ).g23 (δJ₁ τ).g33 i j (projH4 u) *
              ![J_bg.k22 (projH4 u), J_bg.k23 (projH4 u), J_bg.k33 (projH4 u)] j) w := by
      rw [avgPhi_finset_sum Finset.univ hη (fun j _ => hterm_sm i j) hw]
      refine Finset.sum_congr rfl fun j _ => ?_
      change linStage2Mat4 J_bg.g22 J_bg.g23 J_bg.g33
          (avgPhi η fun τ => (δJ₁ τ).g22) (avgPhi η fun τ => (δJ₁ τ).g23) (avgPhi η fun τ => (δJ₁ τ).g33)
          i j (projH4 w) * _ = _
      rw [(hmat i j).2 (projH4 w) hp, avgPhi_comp_projH4,
          avgPhi_mul_bg _ (fun u => ![J_bg.k22 (projH4 u), J_bg.k23 (projH4 u), J_bg.k33 (projH4 u)] j)]
    have h4_eq :
        4 * J_bg.Ω₀ (projH4 w) * (avgPhiJet4 η δJ₁).Ω₀ (projH4 w) *
          ricci4 (jetDoubleNullMetric4 J_bg.toStage1) (projH4 w) (tanPairA i) (tanPairB i) =
        avgPhi η (fun τ u =>
          4 * J_bg.Ω₀ (projH4 u) * (δJ₁ τ).Ω₀ (projH4 u) *
            ricci4 (jetDoubleNullMetric4 J_bg.toStage1) (projH4 u) (tanPairA i) (tanPairB i)) w := by
      change 4 * J_bg.Ω₀ (projH4 w) * avgPhi η (fun τ => (δJ₁ τ).Ω₀) (projH4 w) * _ = _
      rw [avgPhi_comp_projH4]
      have hmul : 4 * J_bg.Ω₀ (projH4 w) * avgPhi η (fun τ u => (δJ₁ τ).Ω₀ (projH4 u)) w *
          ricci4 (jetDoubleNullMetric4 J_bg.toStage1) (projH4 w) (tanPairA i) (tanPairB i) =
          (4 * J_bg.Ω₀ (projH4 w) *
            ricci4 (jetDoubleNullMetric4 J_bg.toStage1) (projH4 w) (tanPairA i) (tanPairB i)) *
            avgPhi η (fun τ u => (δJ₁ τ).Ω₀ (projH4 u)) w := by ring
      rw [hmul, avgPhi_bg_mul (fun u => 4 * J_bg.Ω₀ (projH4 u) *
        ricci4 (jetDoubleNullMetric4 J_bg.toStage1) (projH4 u) (tanPairA i) (tanPairB i))]
      congr 1; ext τ u; ring
    unfold genLinStage2RHS; dsimp only
    rw [hsum_eq, hlin1_eq w hw (tanPairA i) (tanPairB i), h4_eq,
        avgPhi_bg_mul (fun u => 2 * (J_bg.Ω₀ (projH4 u)) ^ 2),
        ← avgPhi_sub hη (hsum_sm i) (hs2b i) hw,
        ← avgPhi_sub hη ((hsum_sm i).sub (hs2b i)) (hs2c i) hw]
  -- Stage 2 Step:
  have h2 : ∀ (μ_k : ℝ) {δJ₁ : ℝ → DoubleNullJetData4}, JetParamSmoothOnCyl U δJ₁ →
      JetParamSmoothOnCyl U (fun τ => genLinStage2Step μ_k J_bg (δJ₁ τ)) ∧
      JetFieldEqOn U (genLinStage2Step μ_k J_bg (avgPhiJet4 η δJ₁))
        (avgPhiJet4 η fun τ => genLinStage2Step μ_k J_bg (δJ₁ τ)) := by
    intro μ_k δJ₁ hδ1
    obtain ⟨hr_sm, hr_eq⟩ := h2rhs hδ1
    refine ⟨mk_jetParamSmoothOnCyl _ (hδ1 0) (hδ1 1) (hδ1 2) (hδ1 3) (hδ1 4) (hδ1 5)
      ((hr_sm 0).div_const μ_k) ((hr_sm 1).div_const μ_k) ((hr_sm 2).div_const μ_k)
      hzero_sm hzero_sm hzero_sm hzero_sm hzero_sm hzero_sm hzero_sm hzero_sm hzero_sm hzero_sm,
      mk_jetFieldEqOn fun w hw => ⟨rfl, rfl, rfl, rfl, rfl, rfl,
        by change genLinStage2RHS J_bg (avgPhiJet4 η δJ₁) w 0 / μ_k =
             avgPhi η (fun τ z => genLinStage2RHS J_bg (δJ₁ τ) z 0 / μ_k) w
           rw [hr_eq w hw 0, avgPhi_div_const],
        by change genLinStage2RHS J_bg (avgPhiJet4 η δJ₁) w 1 / μ_k =
             avgPhi η (fun τ z => genLinStage2RHS J_bg (δJ₁ τ) z 1 / μ_k) w
           rw [hr_eq w hw 1, avgPhi_div_const],
        by change genLinStage2RHS J_bg (avgPhiJet4 η δJ₁) w 2 / μ_k =
             avgPhi η (fun τ z => genLinStage2RHS J_bg (δJ₁ τ) z 2 / μ_k) w
           rw [hr_eq w hw 2, avgPhi_div_const],
        hz_avg w, hz_avg w, hz_avg w, hz_avg w, hz_avg w, hz_avg w,
        hz_avg w, hz_avg w, hz_avg w, hz_avg w⟩⟩
  -- Stage 3 Step:
  have h3 : ∀ (μ_w : ℝ) {δJ₂ : ℝ → DoubleNullJetData4}, JetParamSmoothOnCyl U δJ₂ →
      JetParamSmoothOnCyl U (fun τ => genLinStage3Step μ_w J_bg (δJ₂ τ)) ∧
      JetFieldEqOn U (genLinStage3Step μ_w J_bg (avgPhiJet4 η δJ₂))
        (avgPhiJet4 η fun τ => genLinStage3Step μ_w J_bg (δJ₂ τ)) := by
    intro μ_w δJ₂ hδ2
    have d0 : ParamSmoothOnCyl U (fun τ => (δJ₂ τ).Ω₀) := hδ2 0
    obtain ⟨_, hst2⟩ := hst J_bg.toStage2 hJ2 rfl rfl rfl rfl
    obtain ⟨hlin2_sm, _, hlin2_eq, _⟩ := hst2 hδ2
    have hw1_sm : ParamSmoothOnCyl U (fun τ z =>
        ((1 / 2 : ℝ) *
          linRicci4 (jetDoubleNullMetric4 J_bg.toStage2) (linJetMetric4 J_bg.toStage2 (δJ₂ τ)) (projH4 z) 0 1 -
          0 * (δJ₂ τ).Ω₀ (projH4 z)) / μ_w) :=
      ((((ParamSmoothOnCyl.const_val U (1 / 2)).mul (hlin2_sm 0 1)).sub
        ((ParamSmoothOnCyl.const_val U 0).mul (ParamSmoothOnCyl.comp_projH4 hmaps d0)))).div_const μ_w
    refine ⟨mk_jetParamSmoothOnCyl _ (hδ2 0) (hδ2 1) (hδ2 2) (hδ2 3) (hδ2 4) (hδ2 5)
      (hδ2 6) (hδ2 7) (hδ2 8) hw1_sm
      hzero_sm hzero_sm hzero_sm hzero_sm hzero_sm hzero_sm hzero_sm hzero_sm hzero_sm,
      mk_jetFieldEqOn fun w hw => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_,
        hz_avg w, hz_avg w, hz_avg w, hz_avg w, hz_avg w, hz_avg w, hz_avg w, hz_avg w, hz_avg w⟩⟩
    change (genLinStage3Step μ_w J_bg (avgPhiJet4 η δJ₂)).w1 w =
      avgPhi η (fun τ => (genLinStage3Step μ_w J_bg (δJ₂ τ)).w1) w
    dsimp only [genLinStage3Step]
    simp only [zero_mul, sub_zero]
    rw [hlin2_eq w hw 0 1, ← avgPhi_const_mul (1 / 2 : ℝ), ← avgPhi_div_const _ μ_w]
  -- Stage 4 Step:
  have h4 : ∀ {δJ₃ : ℝ → DoubleNullJetData4}, JetParamSmoothOnCyl U δJ₃ →
      JetParamSmoothOnCyl U (fun τ => genLinStage4Step J_bg (δJ₃ τ)) ∧
      JetFieldEqOn U (genLinStage4Step J_bg (avgPhiJet4 η δJ₃))
        (avgPhiJet4 η fun τ => genLinStage4Step J_bg (δJ₃ τ)) := by
    intro δJ₃ hδ3
    have d1 : ParamSmoothOnCyl U (fun τ => (δJ₃ τ).g22) := hδ3 1
    have d2 : ParamSmoothOnCyl U (fun τ => (δJ₃ τ).g23) := hδ3 2
    have d3 : ParamSmoothOnCyl U (fun τ => (δJ₃ τ).g33) := hδ3 3
    obtain ⟨_, hst3⟩ := hst J_bg.toStage3 hJ3 rfl rfl rfl rfl
    obtain ⟨hlin3_sm, _, hlin3_eq, _⟩ := hst3 hδ3
    have h4Ω2_cd : ContDiffOn ℝ smoothOrder (fun w => 4 * (J_bg.Ω₀ (projH4 w)) ^ 2) U :=
      contDiffOn_const.mul ((hp_bg b0).pow 2)
    have hp22 : ParamSmoothOnCyl U (fun τ w => (δJ₃ τ).g22 (projH4 w)) :=
      ParamSmoothOnCyl.comp_projH4 hmaps d1
    have hp23 : ParamSmoothOnCyl U (fun τ w => (δJ₃ τ).g23 (projH4 w)) :=
      ParamSmoothOnCyl.comp_projH4 hmaps d2
    have hp33 : ParamSmoothOnCyl U (fun τ w => (δJ₃ τ).g33 (projH4 w)) :=
      ParamSmoothOnCyl.comp_projH4 hmaps d3
    have sq2a := (paramSmooth_const_tau h4Ω2_cd).mul (hlin3_sm 0 2)
    have sq2b : ParamSmoothOnCyl U (fun τ w => (δJ₃ τ).g22 (projH4 w) * J_bg.b22 (projH4 w)) :=
      hp22.mul (paramSmooth_const_tau (hp_bg b10))
    have sq2c : ParamSmoothOnCyl U (fun τ w => (δJ₃ τ).g23 (projH4 w) * J_bg.b23 (projH4 w)) :=
      hp23.mul (paramSmooth_const_tau (hp_bg b11))
    have sq2 := (sq2a.add sq2b).add sq2c
    have sq3a := (paramSmooth_const_tau h4Ω2_cd).mul (hlin3_sm 0 3)
    have sq3b : ParamSmoothOnCyl U (fun τ w => (δJ₃ τ).g23 (projH4 w) * J_bg.b22 (projH4 w)) :=
      hp23.mul (paramSmooth_const_tau (hp_bg b10))
    have sq3c : ParamSmoothOnCyl U (fun τ w => (δJ₃ τ).g33 (projH4 w) * J_bg.b23 (projH4 w)) :=
      hp33.mul (paramSmooth_const_tau (hp_bg b11))
    have sq3 := (sq3a.add sq3b).add sq3c
    have sb22 := ((((paramSmooth_const_tau (hp_bg b3)).mul sq2).sub
      ((paramSmooth_const_tau (hp_bg b2)).mul sq3)).neg).div_bg hΔ_cd hΔ_ne
    have sb23 := (((((paramSmooth_const_tau (hp_bg b2).neg)).mul sq2).add
      ((paramSmooth_const_tau (hp_bg b1)).mul sq3)).neg).div_bg hΔ_cd hΔ_ne
    refine ⟨mk_jetParamSmoothOnCyl _ (hδ3 0) d1 d2 d3 (hδ3 4) (hδ3 5)
      (hδ3 6) (hδ3 7) (hδ3 8) (hδ3 9) sb22 sb23
      hzero_sm hzero_sm hzero_sm hzero_sm hzero_sm hzero_sm hzero_sm,
      mk_jetFieldEqOn fun w hw => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_,
        hz_avg w, hz_avg w, hz_avg w, hz_avg w, hz_avg w, hz_avg w, hz_avg w⟩⟩
    · have eg22 : (avgPhiJet4 η δJ₃).g22 (projH4 w) = avgPhi η (fun τ u => (δJ₃ τ).g22 (projH4 u)) w := rfl
      have eg23 : (avgPhiJet4 η δJ₃).g23 (projH4 w) = avgPhi η (fun τ u => (δJ₃ τ).g23 (projH4 u)) w := rfl
      have eg33 : (avgPhiJet4 η δJ₃).g33 (projH4 w) = avgPhi η (fun τ u => (δJ₃ τ).g33 (projH4 u)) w := rfl
      change (genLinStage4Step J_bg (avgPhiJet4 η δJ₃)).b22 w =
        avgPhi η (fun τ => (genLinStage4Step J_bg (δJ₃ τ)).b22) w
      dsimp only [genLinStage4Step]
      rw [hlin3_eq w hw 0 2, hlin3_eq w hw 0 3, eg22, eg23, eg33,
          avgPhi_bg_mul (fun u => 4 * (J_bg.Ω₀ (projH4 u)) ^ 2),
          avgPhi_bg_mul (fun u => 4 * (J_bg.Ω₀ (projH4 u)) ^ 2),
          avgPhi_mul_bg _ (fun u => J_bg.b22 (projH4 u)),
          avgPhi_mul_bg _ (fun u => J_bg.b23 (projH4 u)),
          avgPhi_mul_bg _ (fun u => J_bg.b22 (projH4 u)),
          avgPhi_mul_bg _ (fun u => J_bg.b23 (projH4 u)),
          ← avgPhi_add hη sq2a sq2b hw, ← avgPhi_add hη (sq2a.add sq2b) sq2c hw,
          ← avgPhi_add hη sq3a sq3b hw, ← avgPhi_add hη (sq3a.add sq3b) sq3c hw,
          avgPhi_bg_mul (fun u => J_bg.g33 (projH4 u)),
          avgPhi_bg_mul (fun u => J_bg.g23 (projH4 u)),
          ← avgPhi_sub hη ((paramSmooth_const_tau (hp_bg b3)).mul sq2)
            ((paramSmooth_const_tau (hp_bg b2)).mul sq3) hw,
          ← avgPhi_neg,
          avgPhi_div_bg _ (fun u => J_bg.g22 (projH4 u) * J_bg.g33 (projH4 u) - (J_bg.g23 (projH4 u)) ^ 2)]
    · have eg22 : (avgPhiJet4 η δJ₃).g22 (projH4 w) = avgPhi η (fun τ u => (δJ₃ τ).g22 (projH4 u)) w := rfl
      have eg23 : (avgPhiJet4 η δJ₃).g23 (projH4 w) = avgPhi η (fun τ u => (δJ₃ τ).g23 (projH4 u)) w := rfl
      have eg33 : (avgPhiJet4 η δJ₃).g33 (projH4 w) = avgPhi η (fun τ u => (δJ₃ τ).g33 (projH4 u)) w := rfl
      change (genLinStage4Step J_bg (avgPhiJet4 η δJ₃)).b23 w =
        avgPhi η (fun τ => (genLinStage4Step J_bg (δJ₃ τ)).b23) w
      dsimp only [genLinStage4Step]
      rw [hlin3_eq w hw 0 2, hlin3_eq w hw 0 3, eg22, eg23, eg33,
          avgPhi_bg_mul (fun u => 4 * (J_bg.Ω₀ (projH4 u)) ^ 2),
          avgPhi_bg_mul (fun u => 4 * (J_bg.Ω₀ (projH4 u)) ^ 2),
          avgPhi_mul_bg _ (fun u => J_bg.b22 (projH4 u)),
          avgPhi_mul_bg _ (fun u => J_bg.b23 (projH4 u)),
          avgPhi_mul_bg _ (fun u => J_bg.b22 (projH4 u)),
          avgPhi_mul_bg _ (fun u => J_bg.b23 (projH4 u)),
          ← avgPhi_add hη sq2a sq2b hw, ← avgPhi_add hη (sq2a.add sq2b) sq2c hw,
          ← avgPhi_add hη sq3a sq3b hw, ← avgPhi_add hη (sq3a.add sq3b) sq3c hw,
          avgPhi_bg_mul (fun u => -J_bg.g23 (projH4 u)),
          avgPhi_bg_mul (fun u => J_bg.g22 (projH4 u)),
          ← avgPhi_add hη ((paramSmooth_const_tau (hp_bg b2).neg).mul sq2)
            ((paramSmooth_const_tau (hp_bg b1)).mul sq3) hw,
          ← avgPhi_neg,
          avgPhi_div_bg _ (fun u => J_bg.g22 (projH4 u) * J_bg.g33 (projH4 u) - (J_bg.g23 (projH4 u)) ^ 2)]
  -- Stage 5 RHS:
  have h5rhs : ∀ {δJ₄ : ℝ → DoubleNullJetData4}, JetParamSmoothOnCyl U δJ₄ →
      (∀ i : Fin 3, ParamSmoothOnCyl U fun τ w => genLinStage5SymRHS J_bg (δJ₄ τ) w i) ∧
      (∀ w ∈ U, ∀ i : Fin 3,
        genLinStage5SymRHS J_bg (avgPhiJet4 η δJ₄) w i =
          avgPhi η (fun τ u => genLinStage5SymRHS J_bg (δJ₄ τ) u i) w) := by
    intro δJ₄ hδ4
    have d1 : ParamSmoothOnCyl U (fun τ => (δJ₄ τ).g22) := hδ4 1
    have d2 : ParamSmoothOnCyl U (fun τ => (δJ₄ τ).g23) := hδ4 2
    have d3 : ParamSmoothOnCyl U (fun τ => (δJ₄ τ).g33) := hδ4 3
    obtain ⟨_, hst4⟩ := hst J_bg.toStage4 hJ4 rfl rfl rfl rfl
    obtain ⟨_, hplin4_sm, _, hplin4_eq⟩ := hst4 hδ4
    have hΔ_direct : ∀ w ∈ U, J_bg.g22 w * J_bg.g33 w - (J_bg.g23 w) ^ 2 ≠ 0 :=
      fun w hw => ne_of_gt (hdet0 w hw)
    have hmat := fun i j : Fin 3 =>
      linStage2Mat4_avgPhi_eqOn hU hmaps hη b1 b2 b3 hΔ_direct d1 d2 d3 i j
    have hh_cd : ∀ j : Fin 3,
        ContDiffOn ℝ smoothOrder (fun w => ![J_bg.h22 (projH4 w), J_bg.h23 (projH4 w), J_bg.h33 (projH4 w)] j) U := by
      intro j; fin_cases j
      · exact hp_bg b12
      · exact hp_bg b13
      · exact hp_bg b14
    have hterm_sm : ∀ i j : Fin 3, ParamSmoothOnCyl U (fun τ w =>
        linStage2Mat4 J_bg.g22 J_bg.g23 J_bg.g33 (δJ₄ τ).g22 (δJ₄ τ).g23 (δJ₄ τ).g33 i j (projH4 w) *
          ![J_bg.h22 (projH4 w), J_bg.h23 (projH4 w), J_bg.h33 (projH4 w)] j) :=
      fun i j => (ParamSmoothOnCyl.comp_projH4 hmaps (hmat i j).1).mul (paramSmooth_const_tau (hh_cd j))
    have hsum_sm : ∀ i : Fin 3, ParamSmoothOnCyl U (fun τ w =>
        ∑ j : Fin 3,
          linStage2Mat4 J_bg.g22 J_bg.g23 J_bg.g33 (δJ₄ τ).g22 (δJ₄ τ).g23 (δJ₄ τ).g33 i j (projH4 w) *
            ![J_bg.h22 (projH4 w), J_bg.h23 (projH4 w), J_bg.h33 (projH4 w)] j) :=
      fun i => ContDiffOn.sum fun j _ => hterm_sm i j
    have h2Ω2_cd : ContDiffOn ℝ smoothOrder (fun w => 2 * (J_bg.Ω₀ (projH4 w)) ^ 2) U :=
      contDiffOn_const.mul ((hp_bg b0).pow 2)
    have hs5b : ∀ i : Fin 3, ParamSmoothOnCyl U (fun τ w =>
        2 * (J_bg.Ω₀ (projH4 w)) ^ 2 *
          pderiv4 0
            (fun u => linRicci4 (jetDoubleNullMetric4 J_bg.toStage4) (linJetMetric4 J_bg.toStage4 (δJ₄ τ))
              u (tanPairA i) (tanPairB i)) (projH4 w)) :=
      fun i => (paramSmooth_const_tau h2Ω2_cd).mul (hplin4_sm 0 (tanPairA i) (tanPairB i))
    refine ⟨fun i => (hsum_sm i).sub (hs5b i), fun w hw i => ?_⟩
    have hp : projH4 w ∈ U := hmaps hw
    have hsum_eq :
        (∑ j : Fin 3,
          linStage2Mat4 J_bg.g22 J_bg.g23 J_bg.g33 (avgPhiJet4 η δJ₄).g22 (avgPhiJet4 η δJ₄).g23
            (avgPhiJet4 η δJ₄).g33 i j (projH4 w) *
            ![J_bg.h22 (projH4 w), J_bg.h23 (projH4 w), J_bg.h33 (projH4 w)] j) =
        avgPhi η (fun τ u =>
          ∑ j : Fin 3,
            linStage2Mat4 J_bg.g22 J_bg.g23 J_bg.g33 (δJ₄ τ).g22 (δJ₄ τ).g23 (δJ₄ τ).g33 i j (projH4 u) *
              ![J_bg.h22 (projH4 u), J_bg.h23 (projH4 u), J_bg.h33 (projH4 u)] j) w := by
      rw [avgPhi_finset_sum Finset.univ hη (fun j _ => hterm_sm i j) hw]
      refine Finset.sum_congr rfl fun j _ => ?_
      change linStage2Mat4 J_bg.g22 J_bg.g23 J_bg.g33
          (avgPhi η fun τ => (δJ₄ τ).g22) (avgPhi η fun τ => (δJ₄ τ).g23) (avgPhi η fun τ => (δJ₄ τ).g33)
          i j (projH4 w) * _ = _
      rw [(hmat i j).2 (projH4 w) hp, avgPhi_comp_projH4,
          avgPhi_mul_bg _ (fun u => ![J_bg.h22 (projH4 u), J_bg.h23 (projH4 u), J_bg.h33 (projH4 u)] j)]
    unfold genLinStage5SymRHS; dsimp only
    rw [hsum_eq, hplin4_eq w hw 0 (tanPairA i) (tanPairB i),
        avgPhi_bg_mul (fun u => 2 * (J_bg.Ω₀ (projH4 u)) ^ 2),
        ← avgPhi_sub hη (hsum_sm i) (hs5b i) hw]
  exact ⟨h1, h2rhs, h2, h3, h4, h5rhs⟩

lemma JetFieldEqOn.trans {U : Set Vec4} {J₁ J₂ J₃ : DoubleNullJetData4}
    (h12 : JetFieldEqOn U J₁ J₂) (h23 : JetFieldEqOn U J₂ J₃) :
    JetFieldEqOn U J₁ J₃ :=
  fun w hw k => (h12 w hw k).trans (h23 w hw k)

private lemma genLinStage5_avgPhi_shiftPhi4 {U : Set Vec4} (hU : IsOpen U) (hmaps : MapsTo projH4 U U)
    {η : ℝ → ℝ} (hη : Continuous η)
    {J_bg : DoubleNullJetData4} (hJ : JetSmoothOnCyl U J_bg)
    (hJ_shift : ∀ τ : ℝ, shiftPhiJet4 τ J_bg = J_bg)
    (hΩ : ∀ w ∈ U, 0 < J_bg.Ω₀ w)
    (hg22 : ∀ w ∈ U, 0 < J_bg.g22 w)
    (hdet0 : ∀ w ∈ U, 0 < J_bg.g22 w * J_bg.g33 w - (J_bg.g23 w) ^ 2)
    (μ_div μ_k μ_w : ℝ) {δJ₀ δJ_avg : DoubleNullJetData4}
    (hδ0 : JetParamSmoothOnCyl U fun τ => shiftPhiJet4 τ δJ₀)
    (havg_eq : JetFieldEqOn U δJ_avg (avgPhiJet4 η fun τ => shiftPhiJet4 τ δJ₀)) :
    (∀ i : Fin 3,
      ParamSmoothOnCyl U fun τ u =>
        genLinStage5SymRHS J_bg
          (genLinStage4Step J_bg
            (genLinStage3Step μ_w J_bg
              (genLinStage2Step μ_k J_bg
                (genLinStage1Step μ_div J_bg δJ₀)))) (shiftPhi4 τ u) i) ∧
    (∀ w ∈ U, ∀ i : Fin 3,
      genLinStage5SymRHS J_bg
        (genLinStage4Step J_bg
          (genLinStage3Step μ_w J_bg
            (genLinStage2Step μ_k J_bg
              (genLinStage1Step μ_div J_bg δJ_avg)))) w i =
        avgPhi η (fun τ u =>
          genLinStage5SymRHS J_bg
            (genLinStage4Step J_bg
              (genLinStage3Step μ_w J_bg
                (genLinStage2Step μ_k J_bg
                  (genLinStage1Step μ_div J_bg δJ₀)))) (shiftPhi4 τ u) i) w) := by
  obtain ⟨ec1, _, ec2, ec3, ec4, ec5⟩ := genLinStages_eqOn_of_eqOn hU hmaps hJ hΩ hg22 hdet0
  obtain ⟨av1, _, av2, av3, av4, av5⟩ := genLinStages_avgPhi_eqOn hU hmaps hη hJ hΩ hg22 hdet0
  obtain ⟨sm1, eq1⟩ := av1 μ_div hδ0
  have e1 := (ec1 μ_div havg_eq).trans eq1
  obtain ⟨sm2, eq2⟩ := av2 μ_k sm1
  have e2 := (ec2 μ_k e1).trans eq2
  obtain ⟨sm3, eq3⟩ := av3 μ_w sm2
  have e3 := (ec3 μ_w e2).trans eq3
  obtain ⟨sm4, eq4⟩ := av4 sm3
  have e4 := (ec4 e3).trans eq4
  obtain ⟨sm5, eq5⟩ := av5 sm4
  have hshift_eval : ∀ (τ : ℝ) (u : Vec4) (i : Fin 3),
      genLinStage5SymRHS J_bg
        (genLinStage4Step J_bg
          (genLinStage3Step μ_w J_bg
            (genLinStage2Step μ_k J_bg
              (genLinStage1Step μ_div J_bg (shiftPhiJet4 τ δJ₀))))) u i =
      genLinStage5SymRHS J_bg
        (genLinStage4Step J_bg
          (genLinStage3Step μ_w J_bg
            (genLinStage2Step μ_k J_bg
              (genLinStage1Step μ_div J_bg δJ₀)))) (shiftPhi4 τ u) i := by
    intro τ u i
    obtain ⟨s1, _, s2, s3, s4, s5⟩ := genLinStages_shiftPhi4 τ (hJ_shift τ)
    rw [s1 μ_div δJ₀, s2 μ_k _, s3 μ_w _, s4 _, s5 _ u i]
  have hfn : ∀ i : Fin 3,
      (fun τ u =>
        genLinStage5SymRHS J_bg
          (genLinStage4Step J_bg
            (genLinStage3Step μ_w J_bg
              (genLinStage2Step μ_k J_bg
                (genLinStage1Step μ_div J_bg δJ₀)))) (shiftPhi4 τ u) i) =
      (fun τ u =>
        genLinStage5SymRHS J_bg
          (genLinStage4Step J_bg
            (genLinStage3Step μ_w J_bg
              (genLinStage2Step μ_k J_bg
                (genLinStage1Step μ_div J_bg (shiftPhiJet4 τ δJ₀))))) u i) := by
    intro i; ext τ u; exact (hshift_eval τ u i).symm
  refine ⟨fun i => by rw [hfn i]; exact sm5 i, fun w hw i => ?_⟩
  rw [ec5 e4 w hw i, eq5 w hw i, hfn i]

private lemma genLinStage2_avgPhi_shiftPhi4 {U : Set Vec4} (hU : IsOpen U) (hmaps : MapsTo projH4 U U)
    {η : ℝ → ℝ} (hη : Continuous η)
    {J_bg : DoubleNullJetData4} (hJ : JetSmoothOnCyl U J_bg)
    (hJ_shift : ∀ τ : ℝ, shiftPhiJet4 τ J_bg = J_bg)
    (hΩ : ∀ w ∈ U, 0 < J_bg.Ω₀ w)
    (hg22 : ∀ w ∈ U, 0 < J_bg.g22 w)
    (hdet0 : ∀ w ∈ U, 0 < J_bg.g22 w * J_bg.g33 w - (J_bg.g23 w) ^ 2)
    (μ_div : ℝ) {δJ₀ δJ_avg : DoubleNullJetData4}
    (hδ0 : JetParamSmoothOnCyl U fun τ => shiftPhiJet4 τ δJ₀)
    (havg_eq : JetFieldEqOn U δJ_avg (avgPhiJet4 η fun τ => shiftPhiJet4 τ δJ₀)) :
    (∀ i : Fin 3,
      ParamSmoothOnCyl U fun τ u =>
        genLinStage2RHS J_bg (genLinStage1Step μ_div J_bg δJ₀) (shiftPhi4 τ u) i) ∧
    (∀ w ∈ U, ∀ i : Fin 3,
      genLinStage2RHS J_bg (genLinStage1Step μ_div J_bg δJ_avg) w i =
        avgPhi η (fun τ u =>
          genLinStage2RHS J_bg (genLinStage1Step μ_div J_bg δJ₀) (shiftPhi4 τ u) i) w) := by
  obtain ⟨ec1, ec2, _, _, _, _⟩ := genLinStages_eqOn_of_eqOn hU hmaps hJ hΩ hg22 hdet0
  obtain ⟨av1, av2, _, _, _, _⟩ := genLinStages_avgPhi_eqOn hU hmaps hη hJ hΩ hg22 hdet0
  obtain ⟨sm1, eq1⟩ := av1 μ_div hδ0
  have e1 := (ec1 μ_div havg_eq).trans eq1
  obtain ⟨sm2, eq2⟩ := av2 sm1
  have hshift_eval : ∀ (τ : ℝ) (u : Vec4) (i : Fin 3),
      genLinStage2RHS J_bg (genLinStage1Step μ_div J_bg (shiftPhiJet4 τ δJ₀)) u i =
        genLinStage2RHS J_bg (genLinStage1Step μ_div J_bg δJ₀) (shiftPhi4 τ u) i := by
    intro τ u i
    obtain ⟨s1, s2, _, _, _, _⟩ := genLinStages_shiftPhi4 τ (hJ_shift τ)
    rw [s1 μ_div δJ₀, s2 _ u i]
  have hfn : ∀ i : Fin 3,
      (fun τ u => genLinStage2RHS J_bg (genLinStage1Step μ_div J_bg δJ₀) (shiftPhi4 τ u) i) =
      (fun τ u => genLinStage2RHS J_bg (genLinStage1Step μ_div J_bg (shiftPhiJet4 τ δJ₀)) u i) := by
    intro i; ext τ u; exact (hshift_eval τ u i).symm
  refine ⟨fun i => by rw [hfn i]; exact sm2 i, fun w hw i => ?_⟩
  rw [ec2 e1 w hw i, eq2 w hw i, hfn i]

def azimModeRe (m : ℤ) (c : ℝ → ℂ) (w : Vec4) : ℝ :=
  (c (w 2) * Complex.exp (Complex.I * (m : ℂ) * (w 3 : ℂ))).re

def azimModeIm (m : ℤ) (c : ℝ → ℂ) (w : Vec4) : ℝ :=
  (c (w 2) * Complex.exp (Complex.I * (m : ℂ) * (w 3 : ℂ))).im


lemma mapsTo_projH4_cylBand4 : MapsTo projH4 cylBand4 cylBand4 := by
  intro w hw
  change |(projH4 w) 2| < 1
  rw [projH4_two]
  exact hw

private lemma shiftPhiJet4_cylUnitKerrVacJet (b τ : ℝ) :
    shiftPhiJet4 τ (cylUnitKerrVacJet b) = cylUnitKerrVacJet b := by
  refine doubleNullJetData4_ext ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl rfl rfl rfl <;>
    (ext w; dsimp [cylUnitKerrVacJet, shiftPhiJet4]; simp [kerrExpWeight_shiftPhi4])

lemma cylUnitKerrVacJet_pos_on_band (b : ℝ) :
    (∀ w ∈ cylBand4, 0 < (cylUnitKerrVacJet b).Ω₀ w) ∧
    (∀ w ∈ cylBand4, 0 < (cylUnitKerrVacJet b).g22 w) ∧
    (∀ w ∈ cylBand4,
      0 < (cylUnitKerrVacJet b).g22 w * (cylUnitKerrVacJet b).g33 w -
        ((cylUnitKerrVacJet b).g23 w) ^ 2) := by
  have h1mz2 : ∀ w ∈ cylBand4, 0 < 1 - (w 2) ^ 2 := by
    intro w hw
    have hlt := abs_lt.mp (show |w 2| < 1 from hw)
    nlinarith [hlt.1, hlt.2]
  refine ⟨fun w _ => by dsimp [cylUnitKerrVacJet, kerrExpWeight]; exact Real.exp_pos _,
    fun w hw => ?_, fun w hw => ?_⟩
  · dsimp [cylUnitKerrVacJet, cylKerrG22_1D]
    have h1 := h1mz2 w hw
    positivity
  · dsimp [cylUnitKerrVacJet, cylKerrG22_1D, cylKerrG33_1D]
    have h1 := h1mz2 w hw
    have hg22 : 0 < 4 * (1 + b ^ 2 * (w 2) ^ 2) / ((1 + b ^ 2) ^ 2 * (1 - (w 2) ^ 2)) := by
      positivity
    have hg33 : 0 < 4 * (1 - (w 2) ^ 2) / (1 + b ^ 2 * (w 2) ^ 2) := by
      positivity
    nlinarith

lemma jetSmoothOnCyl_cylUnitKerrVacJet (b : ℝ) (hb : |b| < 1) :
    JetSmoothOnCyl cylBand4 (cylUnitKerrVacJet b) := by
  have hkap_ne : unitKerrKappa b ≠ 0 := (unitKerrKappa_pos hb).ne'
  have hb2_ne : 1 + b ^ 2 ≠ 0 := by positivity
  have h1mz2_ne : ∀ w ∈ cylBand4, 1 - (w 2) ^ 2 ≠ 0 := by
    intro w hw
    have hlt := abs_lt.mp (show |w 2| < 1 from hw)
    nlinarith [hlt.1, hlt.2]
  have hz2m1_ne : ∀ w ∈ cylBand4, (w 2) ^ 2 - 1 ≠ 0 := by
    intro w hw
    have h := h1mz2_ne w hw
    intro h0; apply h; linarith
  have hSig_ne : ∀ w ∈ cylBand4, 1 + b ^ 2 * (w 2) ^ 2 ≠ 0 := fun w _ => by positivity
  have hc1 := contDiffOn_coord4 (n := smoothOrder) 1 cylBand4
  have hc2 := contDiffOn_coord4 (n := smoothOrder) 2 cylBand4
  have hE : ∀ α : ℝ, ContDiffOn ℝ smoothOrder (kerrExpWeight b α) cylBand4 := fun α => by
    unfold kerrExpWeight
    exact Real.contDiff_exp.comp_contDiffOn
      ((contDiffOn_const.mul contDiffOn_const).mul (hc1.sub contDiffOn_const))
  have h1mz2 : ContDiffOn ℝ smoothOrder (fun w : Vec4 => 1 - (w 2) ^ 2) cylBand4 :=
    contDiffOn_const.sub (hc2.pow 2)
  have hz2m1 : ContDiffOn ℝ smoothOrder (fun w : Vec4 => (w 2) ^ 2 - 1) cylBand4 :=
    (hc2.pow 2).sub contDiffOn_const
  have hSig : ContDiffOn ℝ smoothOrder (fun w : Vec4 => 1 + b ^ 2 * (w 2) ^ 2) cylBand4 :=
    contDiffOn_const.add (contDiffOn_const.mul (hc2.pow 2))
  have c0 : ContDiffOn ℝ smoothOrder (cylUnitKerrVacJet b).Ω₀ cylBand4 := hE (1 / 2)
  have c1 : ContDiffOn ℝ smoothOrder (cylUnitKerrVacJet b).g22 cylBand4 := by
    dsimp [cylUnitKerrVacJet, cylKerrG22_1D]
    exact (contDiffOn_const.mul hSig).div (contDiffOn_const.mul h1mz2) fun w hw =>
      mul_ne_zero (pow_ne_zero 2 hb2_ne) (h1mz2_ne w hw)
  have c2 : ContDiffOn ℝ smoothOrder (cylUnitKerrVacJet b).g23 cylBand4 := contDiffOn_const
  have c3 : ContDiffOn ℝ smoothOrder (cylUnitKerrVacJet b).g33 cylBand4 := by
    dsimp [cylUnitKerrVacJet, cylKerrG33_1D]
    exact (contDiffOn_const.mul h1mz2).div hSig hSig_ne
  have c4 : ContDiffOn ℝ smoothOrder (cylUnitKerrVacJet b).b12 cylBand4 := by
    dsimp [cylUnitKerrVacJet, cylKerrB12_1D]
    exact (hE 1).mul ((((contDiffOn_const.mul hc2).mul h1mz2)).div (hSig.pow 2) fun w hw =>
      pow_ne_zero 2 (hSig_ne w hw))
  have c5 : ContDiffOn ℝ smoothOrder (cylUnitKerrVacJet b).b13 cylBand4 := by
    dsimp [cylUnitKerrVacJet, cylKerrB13_1D]
    exact (hE 1).mul
      (((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ =>
          -b * ((b ^ 4 - b ^ 2) * z ^ 2 - b ^ 2 - 3)).comp_contDiffOn hc2).div
        (contDiffOn_const.mul hSig) fun w hw => mul_ne_zero two_ne_zero (hSig_ne w hw))
  have c6 : ContDiffOn ℝ smoothOrder (cylUnitKerrVacJet b).k22 cylBand4 := by
    dsimp [cylUnitKerrVacJet, cylKerrK22_1D]
    exact (hE 1).mul (contDiffOn_const.div (h1mz2.mul hSig) fun w hw =>
      mul_ne_zero (h1mz2_ne w hw) (hSig_ne w hw))
  have c7 : ContDiffOn ℝ smoothOrder (cylUnitKerrVacJet b).k23 cylBand4 := by
    dsimp [cylUnitKerrVacJet, cylKerrK23_1D]
    exact (hE 1).mul (((contDiffOn_const.mul hc2).mul h1mz2).div (hSig.pow 2) fun w hw =>
      pow_ne_zero 2 (hSig_ne w hw))
  have c8 : ContDiffOn ℝ smoothOrder (cylUnitKerrVacJet b).k33 cylBand4 := by
    dsimp [cylUnitKerrVacJet, cylKerrK33_1D]
    exact (hE 1).mul
      (((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ =>
          4 * (1 - z ^ 2) *
            ((b ^ 6 - b ^ 4) * z ^ 4 + (-b ^ 6 - 2 * b ^ 4 - 5 * b ^ 2) * z ^ 2 +
              (b ^ 4 + b ^ 2 - 2))).comp_contDiffOn hc2).div
        (hSig.pow 3) fun w hw => pow_ne_zero 3 (hSig_ne w hw))
  have c9 : ContDiffOn ℝ smoothOrder (cylUnitKerrVacJet b).w1 cylBand4 := by
    dsimp [cylUnitKerrVacJet, cylKerrW1_1D]
    exact (hE 1).mul
      (((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ =>
          3 * b ^ 10 * z ^ 6 - 3 * b ^ 10 * z ^ 4 - 6 * b ^ 8 * z ^ 6 + 12 * b ^ 8 * z ^ 4 -
            18 * b ^ 8 * z ^ 2 + 3 * b ^ 6 * z ^ 6 + 9 * b ^ 6 * z ^ 4 - 45 * b ^ 6 * z ^ 2 +
            b ^ 6 + 30 * b ^ 4 * z ^ 4 - 48 * b ^ 4 * z ^ 2 - 6 * b ^ 4 + 15 * b ^ 2 * z ^ 2 -
            15 * b ^ 2 + 4).comp_contDiffOn hc2).div
        (contDiffOn_const.mul (hSig.pow 3)) fun w hw =>
          mul_ne_zero (mul_ne_zero (by norm_num) hkap_ne) (pow_ne_zero 3 (hSig_ne w hw)))
  have c10 : ContDiffOn ℝ smoothOrder (cylUnitKerrVacJet b).b22 cylBand4 := by
    dsimp [cylUnitKerrVacJet, cylKerrB22_1D]
    exact (hE 2).mul
      (((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ =>
          b ^ 2 * z * (1 + b ^ 2) ^ 2 * (z ^ 2 - 1) *
            (3 * b ^ 10 * z ^ 6 - 3 * b ^ 10 * z ^ 4 - 6 * b ^ 8 * z ^ 6 + 12 * b ^ 8 * z ^ 4 -
              30 * b ^ 8 * z ^ 2 + 3 * b ^ 6 * z ^ 6 + 9 * b ^ 6 * z ^ 4 - 81 * b ^ 6 * z ^ 2 +
              5 * b ^ 6 + 30 * b ^ 4 * z ^ 4 - 84 * b ^ 4 * z ^ 2 + 6 * b ^ 4 +
              3 * b ^ 2 * z ^ 2 - 3 * b ^ 2 + 8)).comp_contDiffOn hc2).div
        (contDiffOn_const.mul (hSig.pow 5)) fun w hw =>
          mul_ne_zero (mul_ne_zero (by norm_num) hkap_ne) (pow_ne_zero 5 (hSig_ne w hw)))
  have c11 : ContDiffOn ℝ smoothOrder (cylUnitKerrVacJet b).b23 cylBand4 := by
    dsimp [cylUnitKerrVacJet, cylKerrB23_1D]
    exact (hE 2).mul
      (((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ =>
          -b *
            (3 * b ^ 14 * z ^ 8 - 3 * b ^ 14 * z ^ 6 - 9 * b ^ 12 * z ^ 8 + 12 * b ^ 12 * z ^ 6 -
              21 * b ^ 12 * z ^ 4 + 9 * b ^ 10 * z ^ 8 - 6 * b ^ 10 * z ^ 6 - 30 * b ^ 10 * z ^ 4 -
              b ^ 10 * z ^ 2 - 3 * b ^ 8 * z ^ 8 + 36 * b ^ 8 * z ^ 6 - 12 * b ^ 8 * z ^ 4 +
              28 * b ^ 8 * z ^ 2 + b ^ 8 - 39 * b ^ 6 * z ^ 6 + 54 * b ^ 6 * z ^ 4 +
              102 * b ^ 6 * z ^ 2 + 3 * b ^ 6 - 87 * b ^ 4 * z ^ 4 + 116 * b ^ 4 * z ^ 2 +
              21 * b ^ 4 - 53 * b ^ 2 * z ^ 2 + 25 * b ^ 2 - 18)).comp_contDiffOn hc2).div
        (contDiffOn_const.mul (hSig.pow 4)) fun w hw =>
          mul_ne_zero (mul_ne_zero (by norm_num) hkap_ne) (pow_ne_zero 4 (hSig_ne w hw)))
  have c12 : ContDiffOn ℝ smoothOrder (cylUnitKerrVacJet b).h22 cylBand4 := by
    dsimp [cylUnitKerrVacJet, cylKerrH22_1D]
    exact (hE 2).mul
      (((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ =>
          2 *
            (b ^ 10 * z ^ 8 - 5 * b ^ 10 * z ^ 6 + 4 * b ^ 10 * z ^ 4 - b ^ 8 * z ^ 8 -
              4 * b ^ 8 * z ^ 2 + 5 * b ^ 6 * z ^ 6 + 2 * b ^ 6 * z ^ 4 - 21 * b ^ 6 * z ^ 2 +
              18 * b ^ 4 * z ^ 4 - 28 * b ^ 4 * z ^ 2 - 2 * b ^ 4 + 5 * b ^ 2 * z ^ 2 -
              7 * b ^ 2 + 1)).comp_contDiffOn hc2).div
        ((contDiffOn_const.mul hz2m1).mul (hSig.pow 4)) fun w hw =>
          mul_ne_zero (mul_ne_zero hkap_ne (hz2m1_ne w hw)) (pow_ne_zero 4 (hSig_ne w hw)))
  have c13 : ContDiffOn ℝ smoothOrder (cylUnitKerrVacJet b).h23 cylBand4 := by
    dsimp [cylUnitKerrVacJet, cylKerrH23_1D]
    exact (hE 2).mul
      (((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ =>
          b ^ 3 * z * (z ^ 2 - 1) *
            (2 * b ^ 10 * z ^ 6 + b ^ 10 * z ^ 4 - 4 * b ^ 8 * z ^ 6 + 15 * b ^ 8 * z ^ 4 -
              22 * b ^ 8 * z ^ 2 + 2 * b ^ 6 * z ^ 6 + 11 * b ^ 6 * z ^ 4 - 48 * b ^ 6 * z ^ 2 -
              7 * b ^ 6 + 21 * b ^ 4 * z ^ 4 - 38 * b ^ 4 * z ^ 2 - 13 * b ^ 4 +
              12 * b ^ 2 * z ^ 2 - 5 * b ^ 2 + 9)).comp_contDiffOn hc2).div
        (contDiffOn_const.mul (hSig.pow 5)) fun w hw =>
          mul_ne_zero hkap_ne (pow_ne_zero 5 (hSig_ne w hw)))
  have c14 : ContDiffOn ℝ smoothOrder (cylUnitKerrVacJet b).h33 cylBand4 := by
    dsimp [cylUnitKerrVacJet, cylKerrH33_1D]
    exact (hE 2).mul
      (((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ =>
          -(z ^ 2 - 1) *
            (b ^ 16 * z ^ 10 - 2 * b ^ 16 * z ^ 8 + b ^ 16 * z ^ 6 - 3 * b ^ 14 * z ^ 10 +
              5 * b ^ 14 * z ^ 8 - 17 * b ^ 14 * z ^ 6 + 15 * b ^ 14 * z ^ 4 +
              3 * b ^ 12 * z ^ 10 - 3 * b ^ 12 * z ^ 8 - 44 * b ^ 12 * z ^ 6 +
              59 * b ^ 12 * z ^ 4 - 5 * b ^ 12 * z ^ 2 - b ^ 10 * z ^ 10 +
              15 * b ^ 10 * z ^ 8 - 64 * b ^ 10 * z ^ 6 + 116 * b ^ 10 * z ^ 4 -
              15 * b ^ 10 * z ^ 2 - 3 * b ^ 10 - 15 * b ^ 8 * z ^ 8 - 13 * b ^ 8 * z ^ 6 +
              132 * b ^ 8 * z ^ 4 - 5 * b ^ 8 * z ^ 2 - 9 * b ^ 8 - 55 * b ^ 6 * z ^ 6 +
              101 * b ^ 6 * z ^ 4 + 43 * b ^ 6 * z ^ 2 - 9 * b ^ 6 - 39 * b ^ 4 * z ^ 4 +
              62 * b ^ 4 * z ^ 2 + 7 * b ^ 4 - 16 * b ^ 2 * z ^ 2 + 16 * b ^ 2 -
              2)).comp_contDiffOn hc2).div
        (contDiffOn_const.mul (hSig.pow 6)) fun w hw =>
          mul_ne_zero hkap_ne (pow_ne_zero 6 (hSig_ne w hw)))
  have cz : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (0 : ℝ)) cylBand4 := contDiffOn_const
  intro k
  exact match k with
  | ⟨0, _⟩ => c0 | ⟨1, _⟩ => c1 | ⟨2, _⟩ => c2 | ⟨3, _⟩ => c3 | ⟨4, _⟩ => c4
  | ⟨5, _⟩ => c5 | ⟨6, _⟩ => c6 | ⟨7, _⟩ => c7 | ⟨8, _⟩ => c8 | ⟨9, _⟩ => c9
  | ⟨10, _⟩ => c10 | ⟨11, _⟩ => c11 | ⟨12, _⟩ => c12 | ⟨13, _⟩ => c13 | ⟨14, _⟩ => c14
  | ⟨15, _⟩ => cz | ⟨16, _⟩ => cz | ⟨17, _⟩ => cz | ⟨18, _⟩ => cz
  | ⟨_ + 19, h⟩ => absurd h (by omega)

def cylMode1D (m : ℤ) (F : Vec4 → ℝ) (z : ℝ) : ℂ :=
  azimCoeff m (fun φ => F (mkVec4 0 1 z φ))

lemma cylMode1D_props {F : Vec4 → ℝ}
    (hcd : ContDiffOn ℝ smoothOrder F cylBand4)
    (hdep : ∀ x y : Vec4, x 2 = y 2 → x 3 = y 3 → F x = F y)
    (hpi : ∀ w : Vec4, F (w + Real.pi • basisVec4 3) = F w) :
    ParamSmoothOnCyl cylBand4 (fun τ w => F (shiftPhi4 τ w)) ∧
    (∀ (m : ℤ),
      (∀ w ∈ cylBand4,
        avgPhi (fun τ => Real.cos ((m : ℝ) * τ)) (fun τ u => F (shiftPhi4 τ u)) w =
          azimModeRe m (cylMode1D m F) w ∧
        avgPhi (fun τ => Real.sin ((m : ℝ) * τ)) (fun τ u => F (shiftPhi4 τ u)) w =
          azimModeIm m (cylMode1D m F) w) ∧
      ContDiffOn ℝ smoothOrder (azimModeRe m (cylMode1D m F)) cylBand4 ∧
      ContDiffOn ℝ smoothOrder (azimModeIm m (cylMode1D m F)) cylBand4 ∧
      ContDiffOn ℝ smoothOrder (fun z => (cylMode1D m F z).re) (Set.Ioo (-1 : ℝ) 1) ∧
      ContDiffOn ℝ smoothOrder (fun z => (cylMode1D m F z).im) (Set.Ioo (-1 : ℝ) 1)) ∧
    ((∀ k : ℤ, ∀ z ∈ Set.Ioo (-1 : ℝ) 1, cylMode1D (2 * k) F z = 0) →
      ∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ, F (mkVec4 0 1 z φ) = 0) := by
  have hps : ParamSmoothOnCyl cylBand4 (fun τ w => F (shiftPhi4 τ w)) := by
    have hsh : ContDiff ℝ smoothOrder (fun q : Pt2 × Vec4 => shiftPhi4 q.1.1 q.2) :=
      contDiff_snd.sub ((contDiff_fst.comp contDiff_fst).smul contDiff_const)
    exact hcd.comp hsh.contDiffOn fun q hq => by
      change |(shiftPhi4 q.1.1 q.2) 2| < 1
      rw [shiftPhi4_two_coord]
      exact hq.2
  have hfz_cont : ∀ {z : ℝ}, |z| < 1 → Continuous (fun φ : ℝ => F (mkVec4 0 1 z φ)) := by
    intro z hz
    have hlin : Continuous (fun φ : ℝ => mkVec4 0 1 z 0 + φ • basisVec4 3) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hfn : (fun φ : ℝ => F (mkVec4 0 1 z φ)) =
        fun φ : ℝ => F (mkVec4 0 1 z 0 + φ • basisVec4 3) := by
      ext φ; congr 1; ext i; fin_cases i <;> simp [mkVec4, basisVec4_apply]
    rw [hfn]
    exact hcd.continuousOn.comp_continuous hlin fun φ => by
      change |(mkVec4 0 1 z 0 + φ • basisVec4 3) 2| < 1
      simpa [mkVec4, basisVec4_apply] using hz
  have hfz_pi : ∀ (z φ : ℝ), F (mkVec4 0 1 z (φ + Real.pi)) = F (mkVec4 0 1 z φ) := by
    intro z φ
    have heq : mkVec4 0 1 z (φ + Real.pi) = mkVec4 0 1 z φ + Real.pi • basisVec4 3 := by
      ext i; fin_cases i <;> simp [mkVec4, basisVec4_apply]
    rw [heq, hpi]
  refine ⟨hps, fun m => ?_, fun hzero z hz φ => ?_⟩
  · have hηc : Continuous (fun τ : ℝ => Real.cos ((m : ℝ) * τ)) := by fun_prop
    have hηs : Continuous (fun τ : ℝ => Real.sin ((m : ℝ) * τ)) := by fun_prop
    have heval : ∀ w ∈ cylBand4,
        avgPhi (fun τ => Real.cos ((m : ℝ) * τ)) (fun τ u => F (shiftPhi4 τ u)) w =
          azimModeRe m (cylMode1D m F) w ∧
        avgPhi (fun τ => Real.sin ((m : ℝ) * τ)) (fun τ u => F (shiftPhi4 τ u)) w =
          azimModeIm m (cylMode1D m F) w := by
      intro w hw
      have hw2 : |w 2| < 1 := hw
      have hper : Function.Periodic (fun φ : ℝ => F (mkVec4 0 1 (w 2) φ)) (2 * Real.pi) := by
        intro φ; dsimp only
        have h2 : φ + 2 * Real.pi = (φ + Real.pi) + Real.pi := by ring
        rw [h2, hfz_pi, hfz_pi]
      obtain ⟨hc, hs⟩ := avgPhi_cos_sin_eq_azimCoeff m (hfz_cont hw2) hper (w 3)
      have hsh_eq : ∀ τ : ℝ, F (shiftPhi4 τ w) = F (mkVec4 0 1 (w 2) (w 3 - τ)) := fun τ =>
        hdep _ _ (by simp) (by simp)
      refine ⟨?_, ?_⟩
      · unfold avgPhi azimModeRe cylMode1D
        simp_rw [hsh_eq]; exact hc
      · unfold avgPhi azimModeIm cylMode1D
        simp_rw [hsh_eq]; exact hs
    have hcd_re : ContDiffOn ℝ smoothOrder (azimModeRe m (cylMode1D m F)) cylBand4 :=
      (contDiffOn_avgPhi isOpen_cylBand4 hηc hps).congr fun w hw => (heval w hw).1.symm
    have hcd_im : ContDiffOn ℝ smoothOrder (azimModeIm m (cylMode1D m F)) cylBand4 :=
      (contDiffOn_avgPhi isOpen_cylBand4 hηs hps).congr fun w hw => (heval w hw).2.symm
    let embZ : ℝ → Vec4 := fun z => mkVec4 0 1 0 0 + z • basisVec4 2
    have hembZ_cd : ContDiff ℝ smoothOrder embZ :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have hembZ_maps : MapsTo embZ (Set.Ioo (-1 : ℝ) 1) cylBand4 := by
      intro z hz
      change |(embZ z) 2| < 1
      have h2 : (embZ z) 2 = z := by simp [embZ, mkVec4, basisVec4_apply]
      rw [h2, abs_lt]; exact hz
    have hre_1d : ContDiffOn ℝ smoothOrder (fun z => (cylMode1D m F z).re) (Set.Ioo (-1 : ℝ) 1) := by
      refine (hcd_re.comp hembZ_cd.contDiffOn hembZ_maps).congr fun z _ => ?_
      change (cylMode1D m F z).re = azimModeRe m (cylMode1D m F) (embZ z)
      unfold azimModeRe
      have h2 : (embZ z) 2 = z := by simp [embZ, mkVec4, basisVec4_apply]
      have h3 : (embZ z) 3 = 0 := by simp [embZ, mkVec4, basisVec4_apply]
      rw [h2, h3]; simp
    have him_1d : ContDiffOn ℝ smoothOrder (fun z => (cylMode1D m F z).im) (Set.Ioo (-1 : ℝ) 1) := by
      refine (hcd_im.comp hembZ_cd.contDiffOn hembZ_maps).congr fun z _ => ?_
      change (cylMode1D m F z).im = azimModeIm m (cylMode1D m F) (embZ z)
      unfold azimModeIm
      have h2 : (embZ z) 2 = z := by simp [embZ, mkVec4, basisVec4_apply]
      have h3 : (embZ z) 3 = 0 := by simp [embZ, mkVec4, basisVec4_apply]
      rw [h2, h3]; simp
    exact ⟨heval, hcd_re, hcd_im, hre_1d, him_1d⟩
  · have hz_abs : |z| < 1 := abs_lt.mpr hz
    exact eq_zero_of_forall_even_azimCoeff_eq_zero (hfz_cont hz_abs) (hfz_pi z)
      (fun k => hzero k z hz) φ

lemma cylPSub_azimMode_zero_of_cyl (b : ℝ) (hb : |b| < 1)
    {Hc22 Hc23 Hc33 : Vec4 → ℝ}
    (hcd22 : ContDiffOn ℝ smoothOrder Hc22 cylBand4)
    (hcd23 : ContDiffOn ℝ smoothOrder Hc23 cylBand4)
    (hcd33 : ContDiffOn ℝ smoothOrder Hc33 cylBand4)
    (hdep22 : ∀ x y : Vec4, x 2 = y 2 → x 3 = y 3 → Hc22 x = Hc22 y)
    (hdep23 : ∀ x y : Vec4, x 2 = y 2 → x 3 = y 3 → Hc23 x = Hc23 y)
    (hdep33 : ∀ x y : Vec4, x 2 = y 2 → x 3 = y 3 → Hc33 x = Hc33 y)
    (hpi : ∀ w : Vec4,
      Hc22 (w + Real.pi • basisVec4 3) = Hc22 w ∧
      Hc23 (w + Real.pi • basisVec4 3) = Hc23 w ∧
      Hc33 (w + Real.pi • basisVec4 3) = Hc33 w)
    (htr : ∀ w : Vec4, |w 2| < 1 →
      cylKerrG33_1D b (w 2) * Hc22 w + cylKerrG22_1D b (w 2) * Hc33 w = 0)
    (hf5 : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
      let w := mkVec4 0 1 z φ
      (cylKerrG22_1D b z)⁻¹ * cylF5RHS b (cylPSubInitJet b Hc22 Hc23 Hc33) w 0 -
        (cylKerrG33_1D b z)⁻¹ * cylF5RHS b (cylPSubInitJet b Hc22 Hc23 Hc33) w 2 = 0 ∧
      cylF5RHS b (cylPSubInitJet b Hc22 Hc23 Hc33) w 1 = 0)
    (k : ℤ) :
    let m : ℤ := 2 * k
    let c22 := cylMode1D m Hc22
    let c23 := cylMode1D m Hc23
    let c33 := cylMode1D m Hc33
    let δJ_re := cylPSubInitJet b (azimModeRe m c22) (azimModeRe m c23) (azimModeRe m c33)
    let δJ_im := cylPSubInitJet b (azimModeIm m c22) (azimModeIm m c23) (azimModeIm m c33)
    ContDiffOn ℝ smoothOrder (fun z => (c22 z).re) (Set.Ioo (-1 : ℝ) 1) ∧
    ContDiffOn ℝ smoothOrder (fun z => (c22 z).im) (Set.Ioo (-1 : ℝ) 1) ∧
    ContDiffOn ℝ smoothOrder (fun z => (c23 z).re) (Set.Ioo (-1 : ℝ) 1) ∧
    ContDiffOn ℝ smoothOrder (fun z => (c23 z).im) (Set.Ioo (-1 : ℝ) 1) ∧
    ContDiffOn ℝ smoothOrder (fun z => (c33 z).re) (Set.Ioo (-1 : ℝ) 1) ∧
    ContDiffOn ℝ smoothOrder (fun z => (c33 z).im) (Set.Ioo (-1 : ℝ) 1) ∧
    (∀ z ∈ Set.Ioo (-1 : ℝ) 1,
      (cylKerrG33_1D b z : ℂ) * c22 z + (cylKerrG22_1D b z : ℂ) * c33 z = 0) ∧
    (∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
      let w := mkVec4 0 1 z φ
      ((cylKerrG22_1D b z)⁻¹ * cylF5RHS b δJ_re w 0 -
        (cylKerrG33_1D b z)⁻¹ * cylF5RHS b δJ_re w 2 = 0 ∧
       cylF5RHS b δJ_re w 1 = 0) ∧
      ((cylKerrG22_1D b z)⁻¹ * cylF5RHS b δJ_im w 0 -
        (cylKerrG33_1D b z)⁻¹ * cylF5RHS b δJ_im w 2 = 0 ∧
       cylF5RHS b δJ_im w 1 = 0)) := by
  intro m c22 c23 c33 δJ_re δJ_im
  obtain ⟨ps22, hm22, _⟩ := cylMode1D_props hcd22 hdep22 fun w => (hpi w).1
  obtain ⟨ps23, hm23, _⟩ := cylMode1D_props hcd23 hdep23 fun w => (hpi w).2.1
  obtain ⟨ps33, hm33, _⟩ := cylMode1D_props hcd33 hdep33 fun w => (hpi w).2.2
  obtain ⟨ev22, _, _, re22, im22⟩ := hm22 m
  obtain ⟨ev23, _, _, re23, im23⟩ := hm23 m
  obtain ⟨ev33, _, _, re33, im33⟩ := hm33 m
  obtain ⟨hΩ, hg22_pos, hdet0⟩ := cylUnitKerrVacJet_pos_on_band b
  have hJ_bg := jetSmoothOnCyl_cylUnitKerrVacJet b hb
  let δJ₀ := cylPSubInitJet b Hc22 Hc23 Hc33
  have hwt_cd : ContDiffOn ℝ smoothOrder (fun u : Vec4 => unitKerrKappa b * kerrExpWeight b (-2) u) cylBand4 := by
    unfold kerrExpWeight
    exact contDiffOn_const.mul (Real.contDiff_exp.comp_contDiffOn
      ((contDiffOn_const.mul contDiffOn_const).mul
        ((contDiffOn_coord4 (n := smoothOrder) 1 cylBand4).sub contDiffOn_const)))
  have hδ0_ps : JetParamSmoothOnCyl cylBand4 (fun τ => shiftPhiJet4 τ δJ₀) := by
    have hmul : ∀ {F : Vec4 → ℝ}, ParamSmoothOnCyl cylBand4 (fun τ w => F (shiftPhi4 τ w)) →
        ParamSmoothOnCyl cylBand4
          (fun τ w => unitKerrKappa b * kerrExpWeight b (-2) (shiftPhi4 τ w) * F (shiftPhi4 τ w)) := by
      intro F hF
      have hfn : (fun τ w => unitKerrKappa b * kerrExpWeight b (-2) (shiftPhi4 τ w) * F (shiftPhi4 τ w)) =
          fun τ w => (unitKerrKappa b * kerrExpWeight b (-2) w) * F (shiftPhi4 τ w) := by
        ext τ w; rw [kerrExpWeight_shiftPhi4]
      rw [hfn]
      exact (paramSmooth_const_tau hwt_cd).mul hF
    have hz : ParamSmoothOnCyl cylBand4 (fun _ _ => (0 : ℝ)) := ParamSmoothOnCyl.const_val _ 0
    exact mk_jetParamSmoothOnCyl _ hz (hmul ps22) (hmul ps23) (hmul ps33)
      hz hz hz hz hz hz hz hz hz hz hz hz hz hz hz
  have htr_mode : ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
      (cylKerrG33_1D b z : ℂ) * c22 z + (cylKerrG22_1D b z : ℂ) * c33 z = 0 := by
    intro z hz
    have hz_abs : |z| < 1 := abs_lt.mpr hz
    have h22_cont : Continuous (fun φ : ℝ => Hc22 (mkVec4 0 1 z φ)) := by
      have hlin : Continuous (fun φ : ℝ => mkVec4 0 1 z 0 + φ • basisVec4 3) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hfn : (fun φ : ℝ => Hc22 (mkVec4 0 1 z φ)) =
          fun φ : ℝ => Hc22 (mkVec4 0 1 z 0 + φ • basisVec4 3) := by
        ext φ; congr 1; ext i; fin_cases i <;> simp [mkVec4, basisVec4_apply]
      rw [hfn]; exact hcd22.continuousOn.comp_continuous hlin fun _ => by
        change |(mkVec4 0 1 z 0 + _ • basisVec4 3) 2| < 1; simpa [mkVec4, basisVec4_apply] using hz_abs
    have h33_cont : Continuous (fun φ : ℝ => Hc33 (mkVec4 0 1 z φ)) := by
      have hlin : Continuous (fun φ : ℝ => mkVec4 0 1 z 0 + φ • basisVec4 3) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hfn : (fun φ : ℝ => Hc33 (mkVec4 0 1 z φ)) =
          fun φ : ℝ => Hc33 (mkVec4 0 1 z 0 + φ • basisVec4 3) := by
        ext φ; congr 1; ext i; fin_cases i <;> simp [mkVec4, basisVec4_apply]
      rw [hfn]; exact hcd33.continuousOn.comp_continuous hlin fun _ => by
        change |(mkVec4 0 1 z 0 + _ • basisVec4 3) 2| < 1; simpa [mkVec4, basisVec4_apply] using hz_abs
    have hi22 : IntervalIntegrable
        (fun φ : ℝ => Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * (Hc22 (mkVec4 0 1 z φ) : ℂ))
        volume 0 (2 * Real.pi) :=
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_ofReal.comp h22_cont)).intervalIntegrable _ _
    have hi33 : IntervalIntegrable
        (fun φ : ℝ => Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * (Hc33 (mkVec4 0 1 z φ) : ℂ))
        volume 0 (2 * Real.pi) :=
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_ofReal.comp h33_cont)).intervalIntegrable _ _
    dsimp only [c22, c33, cylMode1D, azimCoeff]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hi22.const_mul _) (hi33.const_mul _)]
    have hzero : ∀ φ : ℝ,
        (cylKerrG33_1D b z : ℂ) *
            (Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * (Hc22 (mkVec4 0 1 z φ) : ℂ)) +
          (cylKerrG22_1D b z : ℂ) *
            (Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * (Hc33 (mkVec4 0 1 z φ) : ℂ)) = 0 := by
      intro φ
      have ht := htr (mkVec4 0 1 z φ) (by simpa [mkVec4_two] using hz_abs)
      simp only [mkVec4_two] at ht
      have htc : (cylKerrG33_1D b z : ℂ) * (Hc22 (mkVec4 0 1 z φ) : ℂ) +
          (cylKerrG22_1D b z : ℂ) * (Hc33 (mkVec4 0 1 z φ) : ℂ) = 0 := by
        exact_mod_cast ht
      calc _ = Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) *
              ((cylKerrG33_1D b z : ℂ) * (Hc22 (mkVec4 0 1 z φ) : ℂ) +
                (cylKerrG22_1D b z : ℂ) * (Hc33 (mkVec4 0 1 z φ) : ℂ)) := by ring
        _ = 0 := by rw [htc, mul_zero]
    simp_rw [hzero]; simp
  have hrun : ∀ (η : ℝ → ℝ) (hη : Continuous η) (δJ_m : DoubleNullJetData4),
      JetFieldEqOn cylBand4 δJ_m (avgPhiJet4 η fun τ => shiftPhiJet4 τ δJ₀) →
      ∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
        let w := mkVec4 0 1 z φ
        (cylKerrG22_1D b z)⁻¹ * cylF5RHS b δJ_m w 0 -
          (cylKerrG33_1D b z)⁻¹ * cylF5RHS b δJ_m w 2 = 0 ∧
        cylF5RHS b δJ_m w 1 = 0 := by
    intro η hη δJ_m havg z hz φ
    let w := mkVec4 0 1 z φ
    have hw : w ∈ cylBand4 := by
      change |w 2| < 1; simpa [w, mkVec4_two, abs_lt] using hz
    obtain ⟨hsm5, heq5⟩ := genLinStage5_avgPhi_shiftPhi4 isOpen_cylBand4 mapsTo_projH4_cylBand4
      hη hJ_bg (shiftPhiJet4_cylUnitKerrVacJet b) hΩ hg22_pos hdet0
      (-2 * unitKerrKappa b) (-unitKerrKappa b) (-unitKerrKappa b) hδ0_ps havg
    have hev : ∀ i : Fin 3, cylF5RHS b δJ_m w i =
        avgPhi η (fun τ u => cylF5RHS b δJ₀ (shiftPhi4 τ u) i) w := fun i => heq5 w hw i
    have hsh_w : ∀ τ : ℝ, shiftPhi4 τ w = mkVec4 0 1 z (φ - τ) := fun τ => by
      ext j; fin_cases j <;> simp [w, shiftPhi4, mkVec4, basisVec4_apply]
    refine ⟨?_, ?_⟩
    · rw [hev 0, hev 2, ← avgPhi_const_mul, ← avgPhi_const_mul]
      unfold cylF5RHS
      rw [← avgPhi_sub hη ((ParamSmoothOnCyl.const_val _ _).mul (hsm5 0))
              ((ParamSmoothOnCyl.const_val _ _).mul (hsm5 2)) hw]
      unfold avgPhi
      have hz0 : ∀ τ : ℝ,
          η τ * ((cylKerrG22_1D b z)⁻¹ * cylF5RHS b δJ₀ (shiftPhi4 τ w) 0 -
            (cylKerrG33_1D b z)⁻¹ * cylF5RHS b δJ₀ (shiftPhi4 τ w) 2) = 0 := fun τ => by
        rw [hsh_w τ, (hf5 z hz (φ - τ)).1, mul_zero]
      unfold cylF5RHS at hz0
      simp_rw [hz0]; simp
    · rw [hev 1]
      unfold avgPhi
      have hz1 : ∀ τ : ℝ, η τ * cylF5RHS b δJ₀ (shiftPhi4 τ w) 1 = 0 := fun τ => by
        rw [hsh_w τ, (hf5 z hz (φ - τ)).2, mul_zero]
      simp_rw [hz1]; simp
  have havg_re : JetFieldEqOn cylBand4 δJ_re
      (avgPhiJet4 (fun τ => Real.cos ((m : ℝ) * τ)) fun τ => shiftPhiJet4 τ δJ₀) := by
    apply mk_jetFieldEqOn; intro w hw
    have hz0 : (0 : ℝ) = avgPhi (fun τ => Real.cos ((m : ℝ) * τ)) (fun _ _ => (0 : ℝ)) w :=
      (avgPhi_zero _ w).symm
    refine ⟨hz0, ?_, ?_, ?_, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0,
      hz0, hz0, hz0, hz0⟩
    · dsimp [δJ_re, avgPhiJet4, shiftPhiJet4, δJ₀, cylPSubInitJet]
      rw [← (ev22 w hw).1]; unfold avgPhi; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ => by beta_reduce; rw [kerrExpWeight_shiftPhi4]; ring
    · dsimp [δJ_re, avgPhiJet4, shiftPhiJet4, δJ₀, cylPSubInitJet]
      rw [← (ev23 w hw).1]; unfold avgPhi; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ => by beta_reduce; rw [kerrExpWeight_shiftPhi4]; ring
    · dsimp [δJ_re, avgPhiJet4, shiftPhiJet4, δJ₀, cylPSubInitJet]
      rw [← (ev33 w hw).1]; unfold avgPhi; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ => by beta_reduce; rw [kerrExpWeight_shiftPhi4]; ring
  have havg_im : JetFieldEqOn cylBand4 δJ_im
      (avgPhiJet4 (fun τ => Real.sin ((m : ℝ) * τ)) fun τ => shiftPhiJet4 τ δJ₀) := by
    apply mk_jetFieldEqOn; intro w hw
    have hz0 : (0 : ℝ) = avgPhi (fun τ => Real.sin ((m : ℝ) * τ)) (fun _ _ => (0 : ℝ)) w :=
      (avgPhi_zero _ w).symm
    refine ⟨hz0, ?_, ?_, ?_, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0,
      hz0, hz0, hz0, hz0⟩
    · dsimp [δJ_im, avgPhiJet4, shiftPhiJet4, δJ₀, cylPSubInitJet]
      rw [← (ev22 w hw).2]; unfold avgPhi; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ => by beta_reduce; rw [kerrExpWeight_shiftPhi4]; ring
    · dsimp [δJ_im, avgPhiJet4, shiftPhiJet4, δJ₀, cylPSubInitJet]
      rw [← (ev23 w hw).2]; unfold avgPhi; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ => by beta_reduce; rw [kerrExpWeight_shiftPhi4]; ring
    · dsimp [δJ_im, avgPhiJet4, shiftPhiJet4, δJ₀, cylPSubInitJet]
      rw [← (ev33 w hw).2]; unfold avgPhi; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ => by beta_reduce; rw [kerrExpWeight_shiftPhi4]; ring
  exact ⟨re22, im22, re23, im23, re33, im33, htr_mode, fun z hz φ =>
    ⟨hrun _ (by fun_prop) δJ_re havg_re z hz φ,
     hrun _ (by fun_prop) δJ_im havg_im z hz φ⟩⟩

lemma cylQShear_azimMode_zero_of_cyl (b : ℝ) (hb : |b| < 1)
    {Hc22 Hc23 Hc33 ωc : Vec4 → ℝ}
    (hcd22 : ContDiffOn ℝ smoothOrder Hc22 cylBand4)
    (hcd23 : ContDiffOn ℝ smoothOrder Hc23 cylBand4)
    (hcd33 : ContDiffOn ℝ smoothOrder Hc33 cylBand4)
    (hcdω : ContDiffOn ℝ smoothOrder ωc cylBand4)
    (hdep22 : ∀ x y : Vec4, x 2 = y 2 → x 3 = y 3 → Hc22 x = Hc22 y)
    (hdep23 : ∀ x y : Vec4, x 2 = y 2 → x 3 = y 3 → Hc23 x = Hc23 y)
    (hdep33 : ∀ x y : Vec4, x 2 = y 2 → x 3 = y 3 → Hc33 x = Hc33 y)
    (hdepω : ∀ x y : Vec4, x 2 = y 2 → x 3 = y 3 → ωc x = ωc y)
    (hpi : ∀ w : Vec4,
      Hc22 (w + Real.pi • basisVec4 3) = Hc22 w ∧
      Hc23 (w + Real.pi • basisVec4 3) = Hc23 w ∧
      Hc33 (w + Real.pi • basisVec4 3) = Hc33 w ∧
      ωc (w + Real.pi • basisVec4 3) = ωc w)
    (htr : ∀ w : Vec4, |w 2| < 1 →
      cylKerrG33_1D b (w 2) * Hc22 w + cylKerrG22_1D b (w 2) * Hc33 w = 0)
    (hf2 : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ (φ : ℝ) (i : Fin 3),
      let w := mkVec4 0 1 z φ
      cylF2RHS b (cylQShearSym2InitJet b Hc22 Hc23 Hc33) w i +
        cylF2RHS b (cylQShearOmegaInitJet b ωc) w i = 0)
    (k : ℤ) :
    let m : ℤ := 2 * k
    let c22 := cylMode1D m Hc22
    let c23 := cylMode1D m Hc23
    let c33 := cylMode1D m Hc33
    let cω := cylMode1D m ωc
    let δJs_re := cylQShearSym2InitJet b (azimModeRe m c22) (azimModeRe m c23) (azimModeRe m c33)
    let δJo_re := cylQShearOmegaInitJet b (azimModeRe m cω)
    let δJs_im := cylQShearSym2InitJet b (azimModeIm m c22) (azimModeIm m c23) (azimModeIm m c33)
    let δJo_im := cylQShearOmegaInitJet b (azimModeIm m cω)
    ContDiffOn ℝ smoothOrder (fun z => (c22 z).re) (Set.Ioo (-1 : ℝ) 1) ∧
    ContDiffOn ℝ smoothOrder (fun z => (c22 z).im) (Set.Ioo (-1 : ℝ) 1) ∧
    ContDiffOn ℝ smoothOrder (fun z => (c23 z).re) (Set.Ioo (-1 : ℝ) 1) ∧
    ContDiffOn ℝ smoothOrder (fun z => (c23 z).im) (Set.Ioo (-1 : ℝ) 1) ∧
    ContDiffOn ℝ smoothOrder (fun z => (c33 z).re) (Set.Ioo (-1 : ℝ) 1) ∧
    ContDiffOn ℝ smoothOrder (fun z => (c33 z).im) (Set.Ioo (-1 : ℝ) 1) ∧
    ContDiffOn ℝ smoothOrder (fun z => (cω z).re) (Set.Ioo (-1 : ℝ) 1) ∧
    ContDiffOn ℝ smoothOrder (fun z => (cω z).im) (Set.Ioo (-1 : ℝ) 1) ∧
    (∀ z ∈ Set.Ioo (-1 : ℝ) 1,
      (cylKerrG33_1D b z : ℂ) * c22 z + (cylKerrG22_1D b z : ℂ) * c33 z = 0) ∧
    (∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ (φ : ℝ) (i : Fin 3),
      let w := mkVec4 0 1 z φ
      cylF2RHS b δJs_re w i + cylF2RHS b δJo_re w i = 0 ∧
      cylF2RHS b δJs_im w i + cylF2RHS b δJo_im w i = 0) := by
  intro m c22 c23 c33 cω δJs_re δJo_re δJs_im δJo_im
  obtain ⟨ps22, hm22, _⟩ := cylMode1D_props hcd22 hdep22 fun w => (hpi w).1
  obtain ⟨ps23, hm23, _⟩ := cylMode1D_props hcd23 hdep23 fun w => (hpi w).2.1
  obtain ⟨ps33, hm33, _⟩ := cylMode1D_props hcd33 hdep33 fun w => (hpi w).2.2.1
  obtain ⟨psω, hmω, _⟩ := cylMode1D_props hcdω hdepω fun w => (hpi w).2.2.2
  obtain ⟨ev22, _, _, re22, im22⟩ := hm22 m
  obtain ⟨ev23, _, _, re23, im23⟩ := hm23 m
  obtain ⟨ev33, _, _, re33, im33⟩ := hm33 m
  obtain ⟨evω, _, _, reω, imω⟩ := hmω m
  obtain ⟨hΩ, hg22_pos, hdet0⟩ := cylUnitKerrVacJet_pos_on_band b
  have hJ_bg := jetSmoothOnCyl_cylUnitKerrVacJet b hb
  let δJs₀ := cylQShearSym2InitJet b Hc22 Hc23 Hc33
  let δJo₀ := cylQShearOmegaInitJet b ωc
  have hE1_cd : ContDiffOn ℝ smoothOrder (kerrExpWeight b (-1)) cylBand4 := by
    unfold kerrExpWeight
    exact Real.contDiff_exp.comp_contDiffOn
      ((contDiffOn_const.mul contDiffOn_const).mul
        ((contDiffOn_coord4 (n := smoothOrder) 1 cylBand4).sub contDiffOn_const))
  have hEhalf_cd : ContDiffOn ℝ smoothOrder
      (fun u : Vec4 => (1 / 2 : ℝ) * kerrExpWeight b (-1 / 2) u) cylBand4 := by
    unfold kerrExpWeight
    exact contDiffOn_const.mul (Real.contDiff_exp.comp_contDiffOn
      ((contDiffOn_const.mul contDiffOn_const).mul
        ((contDiffOn_coord4 (n := smoothOrder) 1 cylBand4).sub contDiffOn_const)))
  have hz : ParamSmoothOnCyl cylBand4 (fun _ _ => (0 : ℝ)) := ParamSmoothOnCyl.const_val _ 0
  have hδs_ps : JetParamSmoothOnCyl cylBand4 (fun τ => shiftPhiJet4 τ δJs₀) := by
    have hmul : ∀ {F : Vec4 → ℝ}, ParamSmoothOnCyl cylBand4 (fun τ w => F (shiftPhi4 τ w)) →
        ParamSmoothOnCyl cylBand4
          (fun τ w => kerrExpWeight b (-1) (shiftPhi4 τ w) * F (shiftPhi4 τ w)) := by
      intro F hF
      have hfn : (fun τ w => kerrExpWeight b (-1) (shiftPhi4 τ w) * F (shiftPhi4 τ w)) =
          fun τ w => kerrExpWeight b (-1) w * F (shiftPhi4 τ w) := by
        ext τ w; rw [kerrExpWeight_shiftPhi4]
      rw [hfn]; exact (paramSmooth_const_tau hE1_cd).mul hF
    exact mk_jetParamSmoothOnCyl _ hz (hmul ps22) (hmul ps23) (hmul ps33)
      hz hz hz hz hz hz hz hz hz hz hz hz hz hz hz
  have hδo_ps : JetParamSmoothOnCyl cylBand4 (fun τ => shiftPhiJet4 τ δJo₀) := by
    have hmul : ParamSmoothOnCyl cylBand4
        (fun τ w => (1 / 2 : ℝ) * kerrExpWeight b (-1 / 2) (shiftPhi4 τ w) * ωc (shiftPhi4 τ w)) := by
      have hfn : (fun τ w => (1 / 2 : ℝ) * kerrExpWeight b (-1 / 2) (shiftPhi4 τ w) * ωc (shiftPhi4 τ w)) =
          fun τ w => ((1 / 2 : ℝ) * kerrExpWeight b (-1 / 2) w) * ωc (shiftPhi4 τ w) := by
        ext τ w; rw [kerrExpWeight_shiftPhi4]
      rw [hfn]; exact (paramSmooth_const_tau hEhalf_cd).mul psω
    exact mk_jetParamSmoothOnCyl _ hmul hz hz hz
      hz hz hz hz hz hz hz hz hz hz hz hz hz hz hz
  have htr_mode : ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
      (cylKerrG33_1D b z : ℂ) * c22 z + (cylKerrG22_1D b z : ℂ) * c33 z = 0 := by
    intro z hz
    have hz_abs : |z| < 1 := abs_lt.mpr hz
    have h22_cont : Continuous (fun φ : ℝ => Hc22 (mkVec4 0 1 z φ)) := by
      have hlin : Continuous (fun φ : ℝ => mkVec4 0 1 z 0 + φ • basisVec4 3) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hfn : (fun φ : ℝ => Hc22 (mkVec4 0 1 z φ)) =
          fun φ : ℝ => Hc22 (mkVec4 0 1 z 0 + φ • basisVec4 3) := by
        ext φ; congr 1; ext i; fin_cases i <;> simp [mkVec4, basisVec4_apply]
      rw [hfn]; exact hcd22.continuousOn.comp_continuous hlin fun _ => by
        change |(mkVec4 0 1 z 0 + _ • basisVec4 3) 2| < 1; simpa [mkVec4, basisVec4_apply] using hz_abs
    have h33_cont : Continuous (fun φ : ℝ => Hc33 (mkVec4 0 1 z φ)) := by
      have hlin : Continuous (fun φ : ℝ => mkVec4 0 1 z 0 + φ • basisVec4 3) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hfn : (fun φ : ℝ => Hc33 (mkVec4 0 1 z φ)) =
          fun φ : ℝ => Hc33 (mkVec4 0 1 z 0 + φ • basisVec4 3) := by
        ext φ; congr 1; ext i; fin_cases i <;> simp [mkVec4, basisVec4_apply]
      rw [hfn]; exact hcd33.continuousOn.comp_continuous hlin fun _ => by
        change |(mkVec4 0 1 z 0 + _ • basisVec4 3) 2| < 1; simpa [mkVec4, basisVec4_apply] using hz_abs
    have hi22 : IntervalIntegrable
        (fun φ : ℝ => Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * (Hc22 (mkVec4 0 1 z φ) : ℂ))
        volume 0 (2 * Real.pi) :=
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_ofReal.comp h22_cont)).intervalIntegrable _ _
    have hi33 : IntervalIntegrable
        (fun φ : ℝ => Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * (Hc33 (mkVec4 0 1 z φ) : ℂ))
        volume 0 (2 * Real.pi) :=
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_ofReal.comp h33_cont)).intervalIntegrable _ _
    dsimp only [c22, c33, cylMode1D, azimCoeff]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hi22.const_mul _) (hi33.const_mul _)]
    have hzero : ∀ φ : ℝ,
        (cylKerrG33_1D b z : ℂ) *
            (Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * (Hc22 (mkVec4 0 1 z φ) : ℂ)) +
          (cylKerrG22_1D b z : ℂ) *
            (Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * (Hc33 (mkVec4 0 1 z φ) : ℂ)) = 0 := by
      intro φ
      have ht := htr (mkVec4 0 1 z φ) (by simpa [mkVec4_two] using hz_abs)
      simp only [mkVec4_two] at ht
      have htc : (cylKerrG33_1D b z : ℂ) * (Hc22 (mkVec4 0 1 z φ) : ℂ) +
          (cylKerrG22_1D b z : ℂ) * (Hc33 (mkVec4 0 1 z φ) : ℂ) = 0 := by exact_mod_cast ht
      calc _ = Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) *
              ((cylKerrG33_1D b z : ℂ) * (Hc22 (mkVec4 0 1 z φ) : ℂ) +
                (cylKerrG22_1D b z : ℂ) * (Hc33 (mkVec4 0 1 z φ) : ℂ)) := by ring
        _ = 0 := by rw [htc, mul_zero]
    simp_rw [hzero]; simp
  have hrun : ∀ (η : ℝ → ℝ) (hη : Continuous η) (δJs_m δJo_m : DoubleNullJetData4),
      JetFieldEqOn cylBand4 δJs_m (avgPhiJet4 η fun τ => shiftPhiJet4 τ δJs₀) →
      JetFieldEqOn cylBand4 δJo_m (avgPhiJet4 η fun τ => shiftPhiJet4 τ δJo₀) →
      ∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ (φ : ℝ) (i : Fin 3),
        let w := mkVec4 0 1 z φ
        cylF2RHS b δJs_m w i + cylF2RHS b δJo_m w i = 0 := by
    intro η hη δJs_m δJo_m havgs havgo z hz φ i
    let w := mkVec4 0 1 z φ
    have hw : w ∈ cylBand4 := by
      change |w 2| < 1; simpa [w, mkVec4_two, abs_lt] using hz
    obtain ⟨hsms, heqs⟩ := genLinStage2_avgPhi_shiftPhi4 isOpen_cylBand4 mapsTo_projH4_cylBand4
      hη hJ_bg (shiftPhiJet4_cylUnitKerrVacJet b) hΩ hg22_pos hdet0
      (-unitKerrKappa b) hδs_ps havgs
    obtain ⟨hsmo, heqo⟩ := genLinStage2_avgPhi_shiftPhi4 isOpen_cylBand4 mapsTo_projH4_cylBand4
      hη hJ_bg (shiftPhiJet4_cylUnitKerrVacJet b) hΩ hg22_pos hdet0
      (-unitKerrKappa b) hδo_ps havgo
    change genLinStage2RHS _ _ w i + genLinStage2RHS _ _ w i = 0
    rw [heqs w hw i, heqo w hw i, ← avgPhi_add hη (hsms i) (hsmo i) hw]
    unfold avgPhi
    have hsh_w : ∀ τ : ℝ, shiftPhi4 τ w = mkVec4 0 1 z (φ - τ) := fun τ => by
      ext j; fin_cases j <;> simp [w, shiftPhi4, mkVec4, basisVec4_apply]
    have hz_sum : ∀ τ : ℝ,
        η τ * (cylF2RHS b δJs₀ (shiftPhi4 τ w) i + cylF2RHS b δJo₀ (shiftPhi4 τ w) i) = 0 := fun τ => by
      rw [hsh_w τ, hf2 z hz (φ - τ) i, mul_zero]
    unfold cylF2RHS at hz_sum
    simp_rw [hz_sum]; simp
  have havgs_re : JetFieldEqOn cylBand4 δJs_re
      (avgPhiJet4 (fun τ => Real.cos ((m : ℝ) * τ)) fun τ => shiftPhiJet4 τ δJs₀) := by
    apply mk_jetFieldEqOn; intro w hw
    have hz0 : (0 : ℝ) = avgPhi (fun τ => Real.cos ((m : ℝ) * τ)) (fun _ _ => (0 : ℝ)) w :=
      (avgPhi_zero _ w).symm
    refine ⟨hz0, ?_, ?_, ?_, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0,
      hz0, hz0, hz0, hz0⟩
    · dsimp [δJs_re, avgPhiJet4, shiftPhiJet4, δJs₀, cylQShearSym2InitJet]
      rw [← (ev22 w hw).1]; unfold avgPhi; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ => by beta_reduce; rw [kerrExpWeight_shiftPhi4]; ring
    · dsimp [δJs_re, avgPhiJet4, shiftPhiJet4, δJs₀, cylQShearSym2InitJet]
      rw [← (ev23 w hw).1]; unfold avgPhi; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ => by beta_reduce; rw [kerrExpWeight_shiftPhi4]; ring
    · dsimp [δJs_re, avgPhiJet4, shiftPhiJet4, δJs₀, cylQShearSym2InitJet]
      rw [← (ev33 w hw).1]; unfold avgPhi; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ => by beta_reduce; rw [kerrExpWeight_shiftPhi4]; ring
  have havgo_re : JetFieldEqOn cylBand4 δJo_re
      (avgPhiJet4 (fun τ => Real.cos ((m : ℝ) * τ)) fun τ => shiftPhiJet4 τ δJo₀) := by
    apply mk_jetFieldEqOn; intro w hw
    have hz0 : (0 : ℝ) = avgPhi (fun τ => Real.cos ((m : ℝ) * τ)) (fun _ _ => (0 : ℝ)) w :=
      (avgPhi_zero _ w).symm
    refine ⟨?_, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0,
      hz0, hz0, hz0, hz0⟩
    dsimp [δJo_re, avgPhiJet4, shiftPhiJet4, δJo₀, cylQShearOmegaInitJet]
    rw [← (evω w hw).1]; unfold avgPhi; rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun τ _ => by beta_reduce; rw [kerrExpWeight_shiftPhi4]; ring
  have havgs_im : JetFieldEqOn cylBand4 δJs_im
      (avgPhiJet4 (fun τ => Real.sin ((m : ℝ) * τ)) fun τ => shiftPhiJet4 τ δJs₀) := by
    apply mk_jetFieldEqOn; intro w hw
    have hz0 : (0 : ℝ) = avgPhi (fun τ => Real.sin ((m : ℝ) * τ)) (fun _ _ => (0 : ℝ)) w :=
      (avgPhi_zero _ w).symm
    refine ⟨hz0, ?_, ?_, ?_, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0,
      hz0, hz0, hz0, hz0⟩
    · dsimp [δJs_im, avgPhiJet4, shiftPhiJet4, δJs₀, cylQShearSym2InitJet]
      rw [← (ev22 w hw).2]; unfold avgPhi; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ => by beta_reduce; rw [kerrExpWeight_shiftPhi4]; ring
    · dsimp [δJs_im, avgPhiJet4, shiftPhiJet4, δJs₀, cylQShearSym2InitJet]
      rw [← (ev23 w hw).2]; unfold avgPhi; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ => by beta_reduce; rw [kerrExpWeight_shiftPhi4]; ring
    · dsimp [δJs_im, avgPhiJet4, shiftPhiJet4, δJs₀, cylQShearSym2InitJet]
      rw [← (ev33 w hw).2]; unfold avgPhi; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ => by beta_reduce; rw [kerrExpWeight_shiftPhi4]; ring
  have havgo_im : JetFieldEqOn cylBand4 δJo_im
      (avgPhiJet4 (fun τ => Real.sin ((m : ℝ) * τ)) fun τ => shiftPhiJet4 τ δJo₀) := by
    apply mk_jetFieldEqOn; intro w hw
    have hz0 : (0 : ℝ) = avgPhi (fun τ => Real.sin ((m : ℝ) * τ)) (fun _ _ => (0 : ℝ)) w :=
      (avgPhi_zero _ w).symm
    refine ⟨?_, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0,
      hz0, hz0, hz0, hz0⟩
    dsimp [δJo_im, avgPhiJet4, shiftPhiJet4, δJo₀, cylQShearOmegaInitJet]
    rw [← (evω w hw).2]; unfold avgPhi; rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun τ _ => by beta_reduce; rw [kerrExpWeight_shiftPhi4]; ring
  exact ⟨re22, im22, re23, im23, re33, im33, reω, imω, htr_mode, fun z hz φ i =>
    ⟨hrun _ (by fun_prop) δJs_re δJo_re havgs_re havgo_re z hz φ i,
     hrun _ (by fun_prop) δJs_im δJo_im havgs_im havgo_im z hz φ i⟩⟩

end TruthMines.SubextremalKerrHorizonGluing
