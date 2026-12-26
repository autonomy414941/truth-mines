module

public import TruthMines.Results.SubextremalKerrHorizonGluing.StageOneSymbol

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option backward.isDefEq.respectTransparency false

private lemma stage2TopMod_jet2 (b : ℝ) (hb : |b| < 1) (c : Bool)
    {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    (l : Fin 6) (hl : l = 3 ∨ l = 4 ∨ l = 5)
    (c_g α_g : ℝ) {Sω S22 S23 S33 : Pt2 → ℝ}
    (hSω : ContDiff ℝ smoothOrder Sω) (hS22 : ContDiff ℝ smoothOrder S22)
    (hS23 : ContDiff ℝ smoothOrder S23) (hS33 : ContDiff ℝ smoothOrder S33) :
    let z₀ := slicePt4 p₀
    let J_bg := unitKerrVacJet b hb c
    let J₁ := J_bg.toStage1
    let ω_in := fun q => Sω q * taylorMon2 l p₀ q
    let H22 := fun q => S22 q * taylorMon2 l p₀ q
    let H23 := fun q => S23 q * taylorMon2 l p₀ q
    let H33 := fun q => S33 q * taylorMon2 l p₀ q
    let δJ₀ := stage1TopPertJet b c_g α_g ω_in H22 H23 H33
    let μ_div := α_g * unitKerrKappa b
    let δJ₁ := linStage1Step μ_div b hb c δJ₀
    let g₁_mod := stage2TopMod b hb c c_g α_g ω_in H22 H23 H33
    (∀ a d : Fin 4, ContDiffOn ℝ smoothOrder (fun z => g₁_mod z a d) (cylH4 0 2)) ∧
    (∀ a d : Fin 4, Jet4ZeroAt 1 z₀ (fun z => g₁_mod z a d)) ∧
    (∀ i : Fin 3,
      linStage2RHS b hb c δJ₁ z₀ i =
        -2 * linRicci4 (jetDoubleNullMetric4 J₁) g₁_mod z₀ (tanPairA i) (tanPairB i)) := by
    intro z₀ J_bg J₁ ω_in H22 H23 H33 δJ₀ μ_div δJ₁ g₁_mod
    have hopen := isOpen_cylH4 0 2
    have hz₀_cyl : z₀ ∈ cylH4 0 2 := (slicePt4_mem_cylH4_of_disk4 hp₀).1
    have hv1 : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := by norm_num
    let J₀ := J_bg.toStage0
    let g₀ := jetDoubleNullMetric4 J₀
    obtain ⟨_, _, hst1_f, _⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb c
    obtain ⟨hbg_Ω, hbg_22, hbg_23, hbg_33, hbg_b12, hbg_b13, _⟩ :=
      contDiffOn_unitKerrVacJet_fields b hb c
    obtain ⟨hU1_open, hH1_mem, hg1_cd, hg1_det, _⟩ := unitKerrStage_domain_and_smooth b hb c J₁
      (fun k => (unitKerrVacJet_forall_nat_cd b hb c k).toStage1) rfl
    have hz₀_U1 : z₀ ∈ jetDoubleNullDomain4 0 2 J₁ := hH1_mem z₀ hz₀_cyl (slicePt4_zero p₀)
    have hsub1 : jetDoubleNullDomain4 0 2 J₁ ⊆ cylH4 0 2 := fun _ hw => hw.1
    have hp : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f (cylH4 0 2) →
        ContDiffOn ℝ smoothOrder (fun z => f (projH4 z)) (cylH4 0 2) :=
      fun hf => hf.comp contDiff_projH4.contDiffOn fun _ hw => projH4_mem_cylH4.mpr hw
    have hu : ContDiffOn ℝ smoothOrder (fun z : Vec4 => z 0) (cylH4 0 2) :=
      (coordCLM4 0).contDiff.contDiffOn
    have hbg_Ω_z0 : J_bg.Ω₀ z₀ = 1 := unitKerrVacJet_Ω₀_slicePt4 b hb c p₀
    have hω_cd : ContDiff ℝ smoothOrder ω_in := hSω.mul (contDiff_taylorMon2 l p₀)
    have hH22_cd : ContDiff ℝ smoothOrder H22 := hS22.mul (contDiff_taylorMon2 l p₀)
    have hH23_cd : ContDiff ℝ smoothOrder H23 := hS23.mul (contDiff_taylorMon2 l p₀)
    have hH33_cd : ContDiff ℝ smoothOrder H33 := hS33.mul (contDiff_taylorMon2 l p₀)
    obtain ⟨hω0, _, _, _, _, _, _, hω_xy⟩ := mul_taylorMon2_top_derivs l hl p₀ hSω
    obtain ⟨h22_0, _, _, _, _, _, _, h22_xy⟩ := mul_taylorMon2_top_derivs l hl p₀ hS22
    obtain ⟨h23_0, _, _, _, _, _, _, h23_xy⟩ := mul_taylorMon2_top_derivs l hl p₀ hS23
    obtain ⟨h33_0, _, _, _, _, _, _, h33_xy⟩ := mul_taylorMon2_top_derivs l hl p₀ hS33
    have ew_α : ContDiffOn ℝ smoothOrder (kerrExpWeight b α_g) (cylH4 0 2) :=
      (contDiff_kerrExpWeight b α_g).contDiffOn
    have hH_j1 : ∀ {H : Pt2 → ℝ}, ContDiff ℝ smoothOrder H → XYJetZeroAt 1 p₀ (liftPt2_4 H) →
        Jet4ZeroAt 1 z₀ (liftPt2_4 H) := fun {H} hH hxy => by
      have := Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1 (contDiff_liftPt2_4 hH).contDiffOn hxy
      simpa [z₀, slicePt4, liftPt2_4_comp_projH4] using this
    obtain ⟨hδJ₀_sm, _⟩ := stage1Top_linChristoffel_1 b hb c c_g α_g hω_cd hH22_cd hH23_cd hH33_cd
    have hδJ₁_sm : JetSmoothOn4 δJ₁ := jetSmoothOn4_linStage1Step μ_div b hb c hδJ₀_sm
    let qA := stage1TopQ b hb c c_g α_g ω_in H22 H23 H33
    have hqA_props := stage1Top_qA_props b hb c hp₀ l hl c_g α_g hSω hS22 hS23 hS33
    let q2 := qA 2
    let q3 := qA 3
    obtain ⟨hq2_cd, hq2_z0, _⟩ := hqA_props 2 (Or.inl rfl)
    obtain ⟨hq3_cd, hq3_z0, _⟩ := hqA_props 3 (Or.inr rfl)
    have hg₁_mod_cd : ∀ a d : Fin 4, ContDiffOn ℝ smoothOrder (fun z => g₁_mod z a d) (cylH4 0 2) := by
      intro a d
      fin_cases a <;> fin_cases d <;>
        simp only [g₁_mod, stage2TopMod, q2, q3, qA, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      all_goals
        first
        | exact contDiffOn_const
        | exact (contDiff_const.mul (contDiff_liftPt2_4 hω_cd)).contDiffOn
        | exact hu.mul (hp hq2_cd)
        | exact hu.mul (hp hq3_cd)
        | exact (contDiff_const.mul (contDiff_liftPt2_4 hH22_cd)).contDiffOn
        | exact (contDiff_const.mul (contDiff_liftPt2_4 hH23_cd)).contDiffOn
        | exact (contDiff_const.mul (contDiff_liftPt2_4 hH33_cd)).contDiffOn
    have hg₁_mod_jet1 : ∀ a d : Fin 4, Jet4ZeroAt 1 z₀ (fun z => g₁_mod z a d) := by
      have uq_j1 : ∀ {q : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder q (cylH4 0 2) → q z₀ = 0 →
          Jet4ZeroAt 1 z₀ (fun z => z 0 * q (projH4 z)) := fun {q} hq hqz => by
        have h0 : Jet4ZeroAt 0 z₀ (fun z => q (projH4 z)) := by
          dsimp [Jet4ZeroAt]; rw [projH4_slicePt4]; exact hqz
        exact h0.coord0_mul hopen hz₀_cyl (slicePt4_zero p₀) (hp hq)
      intro a d
      fin_cases a <;> fin_cases d <;>
        simp only [g₁_mod, stage2TopMod, q2, q3, qA, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      all_goals
        first
        | exact Jet4ZeroAt.zero _ _
        | exact (hH_j1 hω_cd hω_xy).const_mul hopen hz₀_cyl (-2) (contDiff_liftPt2_4 hω_cd).contDiffOn
        | exact uq_j1 hq2_cd hq2_z0
        | exact uq_j1 hq3_cd hq3_z0
        | exact (hH_j1 hH22_cd h22_xy).const_mul hopen hz₀_cyl c_g (contDiff_liftPt2_4 hH22_cd).contDiffOn
        | exact (hH_j1 hH23_cd h23_xy).const_mul hopen hz₀_cyl c_g (contDiff_liftPt2_4 hH23_cd).contDiffOn
        | exact (hH_j1 hH33_cd h33_xy).const_mul hopen hz₀_cyl c_g (contDiff_liftPt2_4 hH33_cd).contDiffOn
    -- Show `linJetMetric4 J₁ δJ₁ - g₁_mod` vanishes to order `2` at `z₀`!
    have hgb1_cancel : ∀ z : Vec4,
        -(J_bg.g22 (projH4 z) * δJ₁.b12 (projH4 z) + J_bg.g23 (projH4 z) * δJ₁.b13 (projH4 z)) =
          q2 (projH4 z) ∧
        -(J_bg.g23 (projH4 z) * δJ₁.b12 (projH4 z) + J_bg.g33 (projH4 z) * δJ₁.b13 (projH4 z)) =
          q3 (projH4 z) := by
      intro z
      have hΔz : (unitKerrVacJet b hb c).g22 (projH4 z) * (unitKerrVacJet b hb c).g33 (projH4 z) -
          ((unitKerrVacJet b hb c).g23 (projH4 z)) ^ 2 ≠ 0 := by
        obtain ⟨e1, e2, e3⟩ := unitKerrVacJet_g_eq b hb c (projH4 z)
        rw [e1, e2, e3, unitKerrHor_det_eq]; exact ne_of_gt (unitKerrHorDet_pos b _)
      have halg : ∀ (a22 a23 a33 x2 x3 : ℝ), a22 * a33 - a23 ^ 2 ≠ 0 →
          -(a22 * (-(a33 * x2 - a23 * x3) / (a22 * a33 - a23 ^ 2)) +
            a23 * (-(-a23 * x2 + a22 * x3) / (a22 * a33 - a23 ^ 2))) = x2 ∧
          -(a23 * (-(a33 * x2 - a23 * x3) / (a22 * a33 - a23 ^ 2)) +
            a33 * (-(-a23 * x2 + a22 * x3) / (a22 * a33 - a23 ^ 2))) = x3 := by
        intro a22 a23 a33 x2 x3 hd
        have calc_div : ∀ u v w : ℝ, -(u / (a22 * a33 - a23 ^ 2) + v / (a22 * a33 - a23 ^ 2)) = w ↔
            -(u + v) = w * (a22 * a33 - a23 ^ 2) := fun u v w => by
          rw [← add_div, ← neg_div, div_eq_iff hd]
        simp only [mul_div_assoc', calc_div]
        constructor <;> ring
      have hb12_eq : δJ₁.b12 (projH4 z) =
          -(J_bg.g33 (projH4 z) * q2 z - J_bg.g23 (projH4 z) * q3 z) /
            (J_bg.g22 (projH4 z) * J_bg.g33 (projH4 z) - (J_bg.g23 (projH4 z)) ^ 2) := by
        dsimp only [J_bg, δJ₁, linStage1Step, q2, q3, qA, stage1TopQ, stage1TopDrift, δJ₀, stage1TopPertJet, g₀, J₀]
        simp only [projH4_idem, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        ring
      have hb13_eq : δJ₁.b13 (projH4 z) =
          -(-J_bg.g23 (projH4 z) * q2 z + J_bg.g22 (projH4 z) * q3 z) /
            (J_bg.g22 (projH4 z) * J_bg.g33 (projH4 z) - (J_bg.g23 (projH4 z)) ^ 2) := by
        dsimp only [J_bg, δJ₁, linStage1Step, q2, q3, qA, stage1TopQ, stage1TopDrift, δJ₀, stage1TopPertJet, g₀, J₀]
        simp only [projH4_idem, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        ring
      have hq2_p : q2 (projH4 z) = q2 z := by dsimp [q2, qA, stage1TopQ, stage1TopDrift]; simp [projH4_idem]
      have hq3_p : q3 (projH4 z) = q3 z := by dsimp [q3, qA, stage1TopQ, stage1TopDrift]; simp [projH4_idem]
      rw [hq2_p, hq3_p, hb12_eq, hb13_eq]
      exact halg (J_bg.g22 (projH4 z)) (J_bg.g23 (projH4 z)) (J_bg.g33 (projH4 z)) (q2 z) (q3 z) hΔz
    obtain ⟨_, _, _, _, h1_b12, h1_b13, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 hδJ₁_sm
    have hb12_z0 : δJ₁.b12 (projH4 z₀) = 0 := by
      have heq : δJ₁.b12 (projH4 z₀) =
          -(J_bg.g33 (projH4 z₀) * qA 2 z₀ - J_bg.g23 (projH4 z₀) * qA 3 z₀) /
            (J_bg.g22 (projH4 z₀) * J_bg.g33 (projH4 z₀) - (J_bg.g23 (projH4 z₀)) ^ 2) := by
        dsimp only [J_bg, δJ₁, linStage1Step, qA, stage1TopQ, stage1TopDrift, δJ₀, stage1TopPertJet, g₀, J₀]
        simp only [projH4_idem, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        ring
      rw [heq]; dsimp only [qA, z₀, ω_in, H22, H23, H33]; rw [hq2_z0, hq3_z0]; ring
    have hb13_z0 : δJ₁.b13 (projH4 z₀) = 0 := by
      have heq : δJ₁.b13 (projH4 z₀) =
          -(-J_bg.g23 (projH4 z₀) * qA 2 z₀ + J_bg.g22 (projH4 z₀) * qA 3 z₀) /
            (J_bg.g22 (projH4 z₀) * J_bg.g33 (projH4 z₀) - (J_bg.g23 (projH4 z₀)) ^ 2) := by
        dsimp only [J_bg, δJ₁, linStage1Step, qA, stage1TopQ, stage1TopDrift, δJ₀, stage1TopPertJet, g₀, J₀]
        simp only [projH4_idem, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        ring
      rw [heq]; dsimp only [qA, z₀, ω_in, H22, H23, H33]; rw [hq2_z0, hq3_z0]; ring
    have hsub1_jet2 : ∀ a d : Fin 4,
        Jet4ZeroAt 2 z₀ (fun z => linJetMetric4 J₁ δJ₁ z a d - g₁_mod z a d) := by
      have hfreeze_H : ∀ {H : Pt2 → ℝ}, ContDiff ℝ smoothOrder H → XYJetZeroAt 1 p₀ (liftPt2_4 H) →
          Jet4ZeroAt 2 z₀ (fun z => c_g * kerrExpWeight b α_g z * liftPt2_4 H z - c_g * liftPt2_4 H z) := by
        intro H hH hxy
        have hrew : (fun z => c_g * kerrExpWeight b α_g z * liftPt2_4 H z - c_g * liftPt2_4 H z) =
            fun z => (c_g * (kerrExpWeight b α_g z - 1)) * liftPt2_4 H z := by ext z; ring
        rw [hrew]
        exact Jet4ZeroAt.mul_of_zero_left hopen hz₀_cyl
          (contDiffOn_const.mul (ew_α.sub contDiffOn_const))
          (contDiff_liftPt2_4 hH).contDiffOn
          (by dsimp [z₀]; rw [kerrExpWeight_slicePt4]; ring)
          (hH_j1 hH hxy)
      have hu2_zero_j2 : ∀ {F : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder F (cylH4 0 2) → F z₀ = 0 →
          Jet4ZeroAt 2 z₀ (fun z => (z 0) ^ 2 * F z) := fun {F} hF hFz => by
        have h0 : Jet4ZeroAt 0 z₀ F := hFz
        have h1 := h0.coord0_mul hopen hz₀_cyl (slicePt4_zero p₀) hF
        have h2 := h1.coord0_mul hopen hz₀_cyl (slicePt4_zero p₀) (hu.mul hF)
        have hr : (fun z => (z 0) ^ 2 * F z) = fun z => z 0 * (z 0 * F z) := by ext z; ring
        rw [hr]; exact h2
      have h11_j2 : Jet4ZeroAt 2 z₀ (fun z => linJetMetric4 J₁ δJ₁ z 1 1 - 0) := by
        let F11 : Vec4 → ℝ := fun z =>
          let p := projH4 z
          c_g * kerrExpWeight b α_g z * liftPt2_4 H22 z * (J_bg.b12 p) ^ 2 +
          2 * J_bg.g22 p * J_bg.b12 p * δJ₁.b12 p +
          2 * c_g * kerrExpWeight b α_g z * liftPt2_4 H23 z * J_bg.b12 p * J_bg.b13 p +
          2 * J_bg.g23 p * δJ₁.b12 p * J_bg.b13 p +
          2 * J_bg.g23 p * J_bg.b12 p * δJ₁.b13 p +
          c_g * kerrExpWeight b α_g z * liftPt2_4 H33 z * (J_bg.b13 p) ^ 2 +
          2 * J_bg.g33 p * J_bg.b13 p * δJ₁.b13 p
        have hF11_cd : ContDiffOn ℝ smoothOrder F11 (cylH4 0 2) := by
          have cH22 := (((contDiffOn_const (c := c_g)).mul ew_α).mul (contDiff_liftPt2_4 hH22_cd).contDiffOn).mul ((hp hbg_b12).pow 2)
          have cb1 := ((((contDiffOn_const (c := (2 : ℝ))).mul (hp hbg_22)).mul (hp hbg_b12)).mul (hp h1_b12))
          have cH23 := (((((contDiffOn_const (c := 2 * c_g)).mul ew_α).mul (contDiff_liftPt2_4 hH23_cd).contDiffOn).mul (hp hbg_b12)).mul (hp hbg_b13))
          have cb2 := ((((contDiffOn_const (c := (2 : ℝ))).mul (hp hbg_23)).mul (hp h1_b12)).mul (hp hbg_b13))
          have cb3 := ((((contDiffOn_const (c := (2 : ℝ))).mul (hp hbg_23)).mul (hp hbg_b12)).mul (hp h1_b13))
          have cH33 := (((contDiffOn_const (c := c_g)).mul ew_α).mul (contDiff_liftPt2_4 hH33_cd).contDiffOn).mul ((hp hbg_b13).pow 2)
          have cb4 := ((((contDiffOn_const (c := (2 : ℝ))).mul (hp hbg_33)).mul (hp hbg_b13)).mul (hp h1_b13))
          have hr : F11 = fun z =>
              (((((c_g * kerrExpWeight b α_g z * liftPt2_4 H22 z * (J_bg.b12 (projH4 z)) ^ 2 +
                   2 * J_bg.g22 (projH4 z) * J_bg.b12 (projH4 z) * δJ₁.b12 (projH4 z)) +
                  (2 * c_g * kerrExpWeight b α_g z) * liftPt2_4 H23 z * J_bg.b12 (projH4 z) * J_bg.b13 (projH4 z)) +
                 2 * J_bg.g23 (projH4 z) * δJ₁.b12 (projH4 z) * J_bg.b13 (projH4 z)) +
                2 * J_bg.g23 (projH4 z) * J_bg.b12 (projH4 z) * δJ₁.b13 (projH4 z)) +
               c_g * kerrExpWeight b α_g z * liftPt2_4 H33 z * (J_bg.b13 (projH4 z)) ^ 2) +
              2 * J_bg.g33 (projH4 z) * J_bg.b13 (projH4 z) * δJ₁.b13 (projH4 z) := by
            ext z; rfl
          rw [hr]; exact (((((cH22.add cb1).add cH23).add cb2).add cb3).add cH33).add cb4
        have hF11_z0 : F11 z₀ = 0 := by
          dsimp only [F11]
          have e22 : liftPt2_4 H22 z₀ = 0 := by
            change H22 ((slicePt4 p₀) 2, (slicePt4 p₀) 3) = 0
            have hpt0 : ((slicePt4 p₀) 2, (slicePt4 p₀) 3) = p₀ := by ext <;> simp [slicePt4, mkVec4]
            rw [hpt0]; exact h22_0
          have e23 : liftPt2_4 H23 z₀ = 0 := by
            change H23 ((slicePt4 p₀) 2, (slicePt4 p₀) 3) = 0
            have hpt0 : ((slicePt4 p₀) 2, (slicePt4 p₀) 3) = p₀ := by ext <;> simp [slicePt4, mkVec4]
            rw [hpt0]; exact h23_0
          have e33 : liftPt2_4 H33 z₀ = 0 := by
            change H33 ((slicePt4 p₀) 2, (slicePt4 p₀) 3) = 0
            have hpt0 : ((slicePt4 p₀) 2, (slicePt4 p₀) 3) = p₀ := by ext <;> simp [slicePt4, mkVec4]
            rw [hpt0]; exact h33_0
          rw [e22, e23, e33, hb12_z0, hb13_z0]; ring
        have hrew : (fun z => linJetMetric4 J₁ δJ₁ z 1 1 - 0) = fun z => (z 0) ^ 2 * F11 z := by
          ext z
          simp [linJetMetric4, jetBeta2, jetBeta3, jetGamma22, jetGamma23, jetGamma33,
            J₁, DoubleNullJetData4.toStage1, δJ₁, linStage1Step, δJ₀, stage1TopPertJet, zeroJetData4,
            F11, liftPt2_4, kerrExpWeight_projH4]
          ring
        rw [hrew]; exact hu2_zero_j2 hF11_cd hF11_z0
      have hu_H_j2 : ∀ (W : Vec4 → ℝ) {H : Pt2 → ℝ},
          ContDiffOn ℝ smoothOrder W (cylH4 0 2) → ContDiff ℝ smoothOrder H →
          XYJetZeroAt 1 p₀ (liftPt2_4 H) →
          Jet4ZeroAt 2 z₀ (fun z => z 0 * (W z * liftPt2_4 H z)) := fun W {H} hW hH hxy =>
        (Jet4ZeroAt.mul hopen hz₀_cyl hW (contDiff_liftPt2_4 hH).contDiffOn (hH_j1 hH hxy)).coord0_mul
          hopen hz₀_cyl (slicePt4_zero p₀) (hW.mul (contDiff_liftPt2_4 hH).contDiffOn)
      have h12_j2 : Jet4ZeroAt 2 z₀ (fun z => linJetMetric4 J₁ δJ₁ z 1 2 - z 0 * q2 (projH4 z)) := by
        have hrew : (fun z => linJetMetric4 J₁ δJ₁ z 1 2 - z 0 * q2 (projH4 z)) =
            fun z => z 0 * ((-c_g * kerrExpWeight b α_g z * J_bg.b12 (projH4 z)) * liftPt2_4 H22 z) +
              z 0 * ((-c_g * kerrExpWeight b α_g z * J_bg.b13 (projH4 z)) * liftPt2_4 H23 z) := by
          ext z
          have hcanc := (hgb1_cancel z).1
          simp only [linJetMetric4, jetBeta2, jetBeta3, jetGamma22, jetGamma23,
            J₁, DoubleNullJetData4.toStage1, δJ₁, linStage1Step, δJ₀, stage1TopPertJet, zeroJetData4,
            liftPt2_4, kerrExpWeight_projH4, projH4_two, projH4_three] at hcanc ⊢
          simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
          linear_combination (z 0) * hcanc
        rw [hrew]
        have w1 := ((contDiffOn_const (c := -c_g)).mul ew_α).mul (hp hbg_b12)
        have w2 := ((contDiffOn_const (c := -c_g)).mul ew_α).mul (hp hbg_b13)
        exact (hu_H_j2 _ w1 hH22_cd h22_xy).add hopen hz₀_cyl
          (hu.mul (w1.mul (contDiff_liftPt2_4 hH22_cd).contDiffOn))
          (hu.mul (w2.mul (contDiff_liftPt2_4 hH23_cd).contDiffOn))
          (hu_H_j2 _ w2 hH23_cd h23_xy)
      have h13_j2 : Jet4ZeroAt 2 z₀ (fun z => linJetMetric4 J₁ δJ₁ z 1 3 - z 0 * q3 (projH4 z)) := by
        have hrew : (fun z => linJetMetric4 J₁ δJ₁ z 1 3 - z 0 * q3 (projH4 z)) =
            fun z => z 0 * ((-c_g * kerrExpWeight b α_g z * J_bg.b12 (projH4 z)) * liftPt2_4 H23 z) +
              z 0 * ((-c_g * kerrExpWeight b α_g z * J_bg.b13 (projH4 z)) * liftPt2_4 H33 z) := by
          ext z
          have hcanc := (hgb1_cancel z).2
          simp only [linJetMetric4, jetBeta2, jetBeta3, jetGamma23, jetGamma33,
            J₁, DoubleNullJetData4.toStage1, δJ₁, linStage1Step, δJ₀, stage1TopPertJet, zeroJetData4,
            liftPt2_4, kerrExpWeight_projH4, projH4_two, projH4_three] at hcanc ⊢
          simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
          linear_combination (z 0) * hcanc
        rw [hrew]
        have w1 := ((contDiffOn_const (c := -c_g)).mul ew_α).mul (hp hbg_b12)
        have w2 := ((contDiffOn_const (c := -c_g)).mul ew_α).mul (hp hbg_b13)
        exact (hu_H_j2 _ w1 hH23_cd h23_xy).add hopen hz₀_cyl
          (hu.mul (w1.mul (contDiff_liftPt2_4 hH23_cd).contDiffOn))
          (hu.mul (w2.mul (contDiff_liftPt2_4 hH33_cd).contDiffOn))
          (hu_H_j2 _ w2 hH33_cd h33_xy)
      have h01_zero : ∀ z : Vec4, linJetMetric4 J₁ δJ₁ z 0 1 - (-2 * liftPt2_4 ω_in z) = 0 := by
        intro z
        have hΩ_cancel : J_bg.Ω₀ (projH4 z) * kerrExpWeight b (-1 / 2) (projH4 z) = 1 := by
          rw [unitKerrVacJet_Ω₀_eq, kerrExpWeight_projH4, kerrExpWeight_projH4, kerrExpWeight_mul,
              show (1 / 2 : ℝ) + (-1 / 2) = 0 by ring, kerrExpWeight_zero]
        simp only [linJetMetric4, J₁, DoubleNullJetData4.toStage1, δJ₁, linStage1Step, δJ₀,
          stage1TopPertJet, zeroJetData4, liftPt2_4, projH4_two, projH4_three,
          Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.tail_cons]
        simp only [Real.exp_zero, mul_one, mul_zero, add_zero]
        linear_combination (-2 * ω_in (z 2, z 3)) * hΩ_cancel
      have hz_j2 : Jet4ZeroAt 2 z₀ (fun _ : Vec4 => (0 : ℝ)) := Jet4ZeroAt.zero _ _
      intro a d
      fin_cases a <;> fin_cases d <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
      · refine hz_j2.congr_on hopen hz₀_cyl fun z _ => by simp [linJetMetric4, g₁_mod, stage2TopMod, q2, q3, qA]
      · refine hz_j2.congr_on hopen hz₀_cyl fun z _ => ?_
        dsimp only [g₁_mod, stage2TopMod]; simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
        exact (h01_zero z).symm
      · refine hz_j2.congr_on hopen hz₀_cyl fun z _ => by simp [linJetMetric4, g₁_mod, stage2TopMod, q2, q3, qA]
      · refine hz_j2.congr_on hopen hz₀_cyl fun z _ => by simp [linJetMetric4, g₁_mod, stage2TopMod, q2, q3, qA]
      · refine hz_j2.congr_on hopen hz₀_cyl fun z _ => ?_
        have hsym : linJetMetric4 J₁ δJ₁ z 1 0 = linJetMetric4 J₁ δJ₁ z 0 1 := by simp [linJetMetric4]
        dsimp only [g₁_mod, stage2TopMod]; simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
        rw [hsym]; exact (h01_zero z).symm
      · refine h11_j2.congr_on hopen hz₀_cyl fun z _ => by simp [g₁_mod, stage2TopMod, q2, q3, qA]
      · refine h12_j2.congr_on hopen hz₀_cyl fun z _ => by simp [g₁_mod, stage2TopMod, q2, q3, qA]
      · refine h13_j2.congr_on hopen hz₀_cyl fun z _ => by simp [g₁_mod, stage2TopMod, q2, q3, qA]
      · refine hz_j2.congr_on hopen hz₀_cyl fun z _ => by simp [linJetMetric4, g₁_mod, stage2TopMod, q2, q3, qA]
      · refine h12_j2.congr_on hopen hz₀_cyl fun z _ => by simp [linJetMetric4, g₁_mod, stage2TopMod, q2, q3, qA]
      · refine (hfreeze_H hH22_cd h22_xy).congr_on hopen hz₀_cyl fun z _ => by
          simp [linJetMetric4, g₁_mod, stage2TopMod, J₁, DoubleNullJetData4.toStage1, δJ₁, linStage1Step,
            δJ₀, stage1TopPertJet, zeroJetData4, liftPt2_4]
      · refine (hfreeze_H hH23_cd h23_xy).congr_on hopen hz₀_cyl fun z _ => by
          simp [linJetMetric4, g₁_mod, stage2TopMod, J₁, DoubleNullJetData4.toStage1, δJ₁, linStage1Step,
            δJ₀, stage1TopPertJet, zeroJetData4, liftPt2_4]
      · refine hz_j2.congr_on hopen hz₀_cyl fun z _ => by simp [linJetMetric4, g₁_mod, stage2TopMod, q2, q3, qA]
      · refine h13_j2.congr_on hopen hz₀_cyl fun z _ => by simp [linJetMetric4, g₁_mod, stage2TopMod, q2, q3, qA]
      · refine (hfreeze_H hH23_cd h23_xy).congr_on hopen hz₀_cyl fun z _ => by
          simp [linJetMetric4, g₁_mod, stage2TopMod, J₁, DoubleNullJetData4.toStage1, δJ₁, linStage1Step,
            δJ₀, stage1TopPertJet, zeroJetData4, liftPt2_4]
      · refine (hfreeze_H hH33_cd h33_xy).congr_on hopen hz₀_cyl fun z _ => by
          simp [linJetMetric4, g₁_mod, stage2TopMod, J₁, DoubleNullJetData4.toStage1, δJ₁, linStage1Step,
            δJ₀, stage1TopPertJet, zeroJetData4, liftPt2_4]
    -- Evaluate `linStage2RHS b hb c δJ₁ z₀ i` via `linRicci4_eq_of_jet4ZeroAt_one`:
    have hrhs2_eq : ∀ i : Fin 3,
        linStage2RHS b hb c δJ₁ z₀ i =
          -2 * linRicci4 (jetDoubleNullMetric4 J₁) g₁_mod z₀ (tanPairA i) (tanPairB i) := by
      intro i
      have hd1_g_z0 : pderiv4 1 δJ₁.g22 z₀ = 0 ∧ pderiv4 1 δJ₁.g23 z₀ = 0 ∧ pderiv4 1 δJ₁.g33 z₀ = 0 := by
        have mk0 : ∀ {H : Pt2 → ℝ}, ContDiff ℝ smoothOrder H → H p₀ = 0 →
            pderiv4 1 (fun w => c_g * kerrExpWeight b α_g w * H (w 2, w 3)) z₀ = 0 := fun {H} hH hH0 => by
          have hr : (fun w : Vec4 => c_g * kerrExpWeight b α_g w * H (w 2, w 3)) =
              fun w => kerrExpWeight b α_g w * (c_g * liftPt2_4 H w) := by ext w; dsimp [liftPt2_4]; ring
          rw [hr, pderiv4_mul
                ((contDiff_kerrExpWeight b α_g).differentiable (by simp [smoothOrder]) z₀)
                ((contDiff_const.mul (contDiff_liftPt2_4 hH)).differentiable (by simp [smoothOrder]) z₀) 1,
              pderiv4_const_mul ((contDiff_liftPt2_4 hH).differentiable (by simp [smoothOrder]) z₀) c_g 1,
              pderiv4_one_liftPt2_4]
          simp [z₀, liftPt2_4, slicePt4, hH0]
        exact ⟨mk0 hH22_cd h22_0, mk0 hH23_cd h23_0, mk0 hH33_cd h33_0⟩
      have hpz : projH4 z₀ = z₀ := projH4_slicePt4 p₀
      have hm0 : ∀ j : Fin 3,
          linStage2Mat4 (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
            (unitKerrVacJet b hb c).g33 δJ₁.g22 δJ₁.g23 δJ₁.g33 i j (projH4 z₀) = 0 := by
        intro j
        unfold linStage2Mat4
        simp only [projH4_idem, hpz, hd1_g_z0.1, hd1_g_z0.2.1, hd1_g_z0.2.2]
        fin_cases i <;> fin_cases j <;>
          (simp only [linStage2MatEntry, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            Fin.val_zero, Fin.val_one]; ring)
      have hdΩ_z0 : δJ₁.Ω₀ z₀ = 0 := by
        change 1 / 2 * kerrExpWeight b (-1 / 2) z₀ * ω_in ((slicePt4 p₀) 2, (slicePt4 p₀) 3) = 0
        have hpt0 : ((slicePt4 p₀) 2, (slicePt4 p₀) 3) = p₀ := by ext <;> simp [slicePt4, mkVec4]
        rw [hpt0, show ω_in p₀ = 0 from hω0]; ring
      have hΩ1 : (unitKerrVacJet b hb c).Ω₀ z₀ = 1 := hbg_Ω_z0
      unfold linStage2RHS
      dsimp only
      simp_rw [hm0, zero_mul, Finset.sum_const_zero]
      rw [hpz, hΩ1, hdΩ_z0]
      simp only [one_pow, mul_one, mul_zero, zero_mul, sub_zero, zero_sub]
      rw [linRicci4_eq_of_sub_jet4ZeroAt_two hU1_open hz₀_U1
            (fun r s => (hg1_cd r s).mono hsub1) hg1_det
            (fun r s => (contDiffOn_linJetMetric4_of_jetSmoothOn4 hst1_f hδJ₁_sm r s).mono hsub1)
            (fun r s => (hg₁_mod_cd r s).mono hsub1)
            (fun r s => (hsub1_jet2 r s).congr_on hU1_open hz₀_U1 fun _ _ => rfl)]
      ring
    exact ⟨hg₁_mod_cd, hg₁_mod_jet1, hrhs2_eq⟩

/-- **Exact Stage 1–2 Top-Order (`l ∈ {3, 4, 5}`) Planar Symbols**:
Evaluates `kerrF2OmegaPointwise`, `kerrF2Sym2Pointwise`, and `kerrKFullPointwise` at
`p₀ ∈ stereoDisk2 4` on `S * taylorMon2 l p₀` (`l ∈ {3, 4, 5}`):
1. `kerrF2OmegaPointwise(S * M)_i(p₀) = +4 * S(p₀) * (dxx / dxy / dyy)`;
2. `kerrF2Sym2Pointwise(H)_{A B}(p₀) = -g_ℋ^{C D}(2 ∂_A ∂_C H_{B D} + 2 ∂_B ∂_C H_{A D} - ∂_C ∂_D H_{A B} - 3 ∂_A ∂_B H_{C D})`;
3. `kerrKFullPointwise(H)_i(p₀) = -kerrF2Sym2Pointwise(H)_i(p₀)`. -/
theorem kerrStage12_pointwise_top_eval (b : ℝ) (hb : |b| < 1) (c : Bool)
    {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    (l : Fin 6) (hl : l = 3 ∨ l = 4 ∨ l = 5) :
    let g22 := unitKerrHorG22 b p₀
    let g23 := unitKerrHorG23 b p₀
    let g33 := unitKerrHorG33 b p₀
    let Δ₀ := g22 * g33 - g23 ^ 2
    let dxx := if l = 3 then (1 : ℝ) else 0
    let dxy := if l = 4 then (1 : ℝ) else 0
    let dyy := if l = 5 then (1 : ℝ) else 0
    (∀ {S : Pt2 → ℝ}, ContDiff ℝ smoothOrder S →
      let ω_in := fun q => S q * taylorMon2 l p₀ q
      kerrF2OmegaPointwise b hb c ω_in 0 p₀ = 4 * S p₀ * dxx ∧
      kerrF2OmegaPointwise b hb c ω_in 1 p₀ = 4 * S p₀ * dxy ∧
      kerrF2OmegaPointwise b hb c ω_in 2 p₀ = 4 * S p₀ * dyy) ∧
    (∀ {S22 S23 S33 : Pt2 → ℝ},
      ContDiff ℝ smoothOrder S22 → ContDiff ℝ smoothOrder S23 → ContDiff ℝ smoothOrder S33 →
      let H22 := fun q => S22 q * taylorMon2 l p₀ q
      let H23 := fun q => S23 q * taylorMon2 l p₀ q
      let H33 := fun q => S33 q * taylorMon2 l p₀ q
      let F0 := (2 * g23 * (S22 p₀ * dxy) + g22 * (S22 p₀ * dyy) -
                  2 * g23 * (S23 p₀ * dxx) - 4 * g22 * (S23 p₀ * dxy) +
                  3 * g22 * (S33 p₀ * dxx)) / Δ₀
      let F1 := (g33 * (S22 p₀ * dxy) + 2 * g23 * (S22 p₀ * dyy) -
                  g33 * (S23 p₀ * dxx) - 4 * g23 * (S23 p₀ * dxy) - g22 * (S23 p₀ * dyy) +
                  2 * g23 * (S33 p₀ * dxx) + g22 * (S33 p₀ * dxy)) / Δ₀
      let F2 := (3 * g33 * (S22 p₀ * dyy) - 4 * g33 * (S23 p₀ * dxy) - 2 * g23 * (S23 p₀ * dyy) +
                  g33 * (S33 p₀ * dxx) + 2 * g23 * (S33 p₀ * dxy)) / Δ₀
      (kerrF2Sym2Pointwise b hb c H22 H23 H33 0 p₀ = F0 ∧
       kerrF2Sym2Pointwise b hb c H22 H23 H33 1 p₀ = F1 ∧
       kerrF2Sym2Pointwise b hb c H22 H23 H33 2 p₀ = F2) ∧
      (kerrKFullPointwise b hb c H22 H23 H33 0 p₀ = -F0 ∧
       kerrKFullPointwise b hb c H22 H23 H33 1 p₀ = -F1 ∧
       kerrKFullPointwise b hb c H22 H23 H33 2 p₀ = -F2)) := by
  intro g22 g23 g33 Δ₀ dxx dxy dyy
  have hopen := isOpen_cylH4 0 2
  have hdiff_cyl : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f (cylH4 0 2) →
      ∀ w ∈ cylH4 0 2, DifferentiableAt ℝ f w :=
    fun hf w hw => (hf.contDiffAt (hopen.mem_nhds hw)).differentiableAt (by simp [smoothOrder])
  let z₀ := slicePt4 p₀
  have hz₀_cyl : z₀ ∈ cylH4 0 2 := (slicePt4_mem_cylH4_of_disk4 hp₀).1
  let J_bg := unitKerrVacJet b hb c
  let J₀ := J_bg.toStage0
  let J₁ := J_bg.toStage1
  let g₀ := jetDoubleNullMetric4 J₀
  obtain ⟨hU1_open, hH1_mem, hg1_cd, hg1_det, _⟩ := unitKerrStage_domain_and_smooth b hb c J₁
    (fun k => (unitKerrVacJet_forall_nat_cd b hb c k).toStage1) rfl
  have hz₀_U1 : z₀ ∈ jetDoubleNullDomain4 0 2 J₁ := hH1_mem z₀ hz₀_cyl (slicePt4_zero p₀)
  have hsub1 : jetDoubleNullDomain4 0 2 J₁ ⊆ cylH4 0 2 := fun _ hw => hw.1
  have hbg_Ω_z0 : J_bg.Ω₀ z₀ = 1 := unitKerrVacJet_Ω₀_slicePt4 b hb c p₀
  obtain ⟨hbg_g22_z0, hbg_g23_z0, hbg_g33_z0⟩ := unitKerrVacJet_g_eq b hb c z₀
  simp only [z₀, slicePt4_two, slicePt4_three, Prod.mk.eta] at hbg_g22_z0 hbg_g23_z0 hbg_g33_z0
  have hΔ_pos : 0 < unitKerrHorG22 b p₀ * unitKerrHorG33 b p₀ - (unitKerrHorG23 b p₀) ^ 2 := by
    rw [unitKerrHor_det_eq]; exact unitKerrHorDet_pos b p₀
  have hΔ_ne : unitKerrHorG22 b p₀ * unitKerrHorG33 b p₀ - (unitKerrHorG23 b p₀) ^ 2 ≠ 0 :=
    ne_of_gt hΔ_pos
  have hκ_ne : unitKerrKappa b ≠ 0 := ne_of_gt (unitKerrKappa_pos hb)
  have hinv1_z0 : (jetDoubleNullMetric4 J₁ z₀)⁻¹ = invStage0Mat4 J_bg z₀ := by
    rw [inv_jetDoubleNullMetric4_eq_invStage0Mat4 J₁ z₀
      (by dsimp [J₁, DoubleNullJetData4.toStage1]; rw [projH4_slicePt4, hbg_Ω_z0]; norm_num)
      (by dsimp [J₁, DoubleNullJetData4.toStage1]; rw [projH4_slicePt4, hbg_g22_z0, hbg_g23_z0, hbg_g33_z0]; exact hΔ_ne)
      (Or.inl (slicePt4_zero p₀))]
    rfl
  have eval_stage12 : ∀ (c_g α_g : ℝ), α_g ≠ 0 →
      ∀ (Sω S22 S23 S33 : Pt2 → ℝ),
      ContDiff ℝ smoothOrder Sω → ContDiff ℝ smoothOrder S22 →
      ContDiff ℝ smoothOrder S23 → ContDiff ℝ smoothOrder S33 →
      let ω_in := fun q => Sω q * taylorMon2 l p₀ q
      let H22 := fun q => S22 q * taylorMon2 l p₀ q
      let H23 := fun q => S23 q * taylorMon2 l p₀ q
      let H33 := fun q => S33 q * taylorMon2 l p₀ q
      let δJ₀ := stage1TopPertJet b c_g α_g ω_in H22 H23 H33
      let μ_div := α_g * unitKerrKappa b
      let δJ₁ := linStage1Step μ_div b hb c δJ₀
      linStage2RHS b hb c δJ₁ z₀ 0 =
        ((2 - 2 * (unitKerrKappa b / μ_div)) * Sω p₀ * dxx) +
        c_g * ((2 * g23 * (S22 p₀ * dxy) + g22 * (S22 p₀ * dyy) -
                2 * g23 * (S23 p₀ * dxx) - 4 * g22 * (S23 p₀ * dxy) +
                3 * g22 * (S33 p₀ * dxx)) / Δ₀) ∧
      linStage2RHS b hb c δJ₁ z₀ 1 =
        ((2 - 2 * (unitKerrKappa b / μ_div)) * Sω p₀ * dxy) +
        c_g * ((g33 * (S22 p₀ * dxy) + 2 * g23 * (S22 p₀ * dyy) -
                g33 * (S23 p₀ * dxx) - 4 * g23 * (S23 p₀ * dxy) - g22 * (S23 p₀ * dyy) +
                2 * g23 * (S33 p₀ * dxx) + g22 * (S33 p₀ * dxy)) / Δ₀) ∧
      linStage2RHS b hb c δJ₁ z₀ 2 =
        ((2 - 2 * (unitKerrKappa b / μ_div)) * Sω p₀ * dyy) +
        c_g * ((3 * g33 * (S22 p₀ * dyy) - 4 * g33 * (S23 p₀ * dxy) - 2 * g23 * (S23 p₀ * dyy) +
                g33 * (S33 p₀ * dxx) + 2 * g23 * (S33 p₀ * dxy)) / Δ₀) := by
    intro c_g α_g hα_ne Sω S22 S23 S33 hSω hS22 hS23 hS33 ω_in H22 H23 H33 δJ₀ μ_div δJ₁
    have hω_cd : ContDiff ℝ smoothOrder ω_in := hSω.mul (contDiff_taylorMon2 l p₀)
    have hH22_cd : ContDiff ℝ smoothOrder H22 := hS22.mul (contDiff_taylorMon2 l p₀)
    have hH23_cd : ContDiff ℝ smoothOrder H23 := hS23.mul (contDiff_taylorMon2 l p₀)
    have hH33_cd : ContDiff ℝ smoothOrder H33 := hS33.mul (contDiff_taylorMon2 l p₀)
    obtain ⟨hω0, hωX, hωY, hωXX, hωXY, _, hωYY, _⟩ := mul_taylorMon2_top_derivs l hl p₀ hSω
    obtain ⟨h22_0, _, _, h22_XX, h22_XY, _, h22_YY, h22_xy⟩ := mul_taylorMon2_top_derivs l hl p₀ hS22
    obtain ⟨h23_0, _, _, h23_XX, h23_XY, _, h23_YY, h23_xy⟩ := mul_taylorMon2_top_derivs l hl p₀ hS23
    obtain ⟨h33_0, _, _, h33_XX, h33_XY, _, h33_YY, h33_xy⟩ := mul_taylorMon2_top_derivs l hl p₀ hS33
    have ew_α : ContDiffOn ℝ smoothOrder (kerrExpWeight b α_g) (cylH4 0 2) :=
      (contDiff_kerrExpWeight b α_g).contDiffOn
    let γC := stage1TopGammaC b hb c c_g α_g H22 H23 H33
    let qA := stage1TopQ b hb c c_g α_g ω_in H22 H23 H33
    let q2 := qA 2
    let q3 := qA 3
    let g₁_mod := stage2TopMod b hb c c_g α_g ω_in H22 H23 H33
    obtain ⟨hRic1A_formula_raw, _, hd2_γC_raw, hpE_Ric1A, hinv_C_cd, _⟩ :=
      stage1Top_ric1A_eval b hb c hp₀ l hl c_g α_g hSω hS22 hS23 hS33
    have hRic1A_formula : ∀ (A : Fin 4), (A = 2 ∨ A = 3) → ∀ w : Vec4,
        linRicci4 g₀ (linJetMetric4 J₀ δJ₀) w 1 A =
          (1 / 2 : ℝ) * unitKerrKappa b * kerrExpWeight b (-1) w * pderiv4 A (liftPt2_4 ω_in) w +
          (pderiv4 2 (γC 2 A) w - pderiv4 A (γC 2 2) w) +
          (pderiv4 3 (γC 3 A) w - pderiv4 A (γC 3 3) w) +
          ∑ C ∈ ({2, 3} : Finset (Fin 4)), ∑ D ∈ ({2, 3} : Finset (Fin 4)),
            (christoffel4 g₀ w C C D * γC D A w - christoffel4 g₀ w C A D * γC D C w) :=
      hRic1A_formula_raw
    have hd2_γC : ∀ (E D C B : Fin 4), (E = 2 ∨ E = 3) → (D = 2 ∨ D = 3) →
        (C = 2 ∨ C = 3) → (B = 2 ∨ B = 3) →
        pderiv4 E (pderiv4 D (γC C B)) z₀ =
          (1 / 2 : ℝ) * (α_g * unitKerrKappa b * c_g) *
            (invStage0Mat4 J_bg z₀ C 2 *
              pderiv4 E (pderiv4 D (if B = 2 then liftPt2_4 H22 else liftPt2_4 H23)) z₀ +
             invStage0Mat4 J_bg z₀ C 3 *
              pderiv4 E (pderiv4 D (if B = 2 then liftPt2_4 H23 else liftPt2_4 H33)) z₀) :=
      hd2_γC_raw
    have hqA_props := stage1Top_qA_props b hb c hp₀ l hl c_g α_g hSω hS22 hS23 hS33
    obtain ⟨hq2_cd, hq2_z0, hq2_d⟩ := hqA_props 2 (Or.inl rfl)
    obtain ⟨hq3_cd, hq3_z0, hq3_d⟩ := hqA_props 3 (Or.inr rfl)
    obtain ⟨hg₁_mod_cd, hg₁_mod_jet1, hrhs2_eq⟩ :=
      stage2TopMod_jet2 b hb c hp₀ l hl c_g α_g hSω hS22 hS23 hS33
    have eval_ric1 : ∀ A B : Fin 4,
        linRicci4 (jetDoubleNullMetric4 J₁) g₁_mod z₀ A B =
          (1 / 2 : ℝ) * ∑ σ : Fin 4, ∑ ρ : Fin 4, invStage0Mat4 J_bg z₀ σ ρ *
            (pderiv4 σ (fun z => christoffelB4 g₁_mod z ρ B A) z₀ -
             pderiv4 B (fun z => christoffelB4 g₁_mod z ρ σ A) z₀) := by
      intro A B
      rw [linRicci4_eq_of_jet4ZeroAt_one hU1_open hz₀_U1
            (fun r s => (hg1_cd r s).mono hsub1) hg1_det
            (fun r s => (hg₁_mod_cd r s).mono hsub1)
            (fun r s => (hg₁_mod_jet1 r s).congr_on hU1_open hz₀_U1 fun _ _ => rfl),
          hinv1_z0]
    have hd2_B_g₁ : ∀ (α ρ r s : Fin 4),
        pderiv4 α (fun z => christoffelB4 g₁_mod z ρ r s) z₀ =
          pderiv4 α (pderiv4 r (fun z => g₁_mod z s ρ)) z₀ +
          pderiv4 α (pderiv4 s (fun z => g₁_mod z r ρ)) z₀ -
          pderiv4 α (pderiv4 ρ (fun z => g₁_mod z r s)) z₀ := by
      intro α ρ r s
      have hd1 : ∀ k i j : Fin 4, DifferentiableAt ℝ (pderiv4 k (fun z => g₁_mod z i j)) z₀ :=
        fun k i j => hdiff_cyl (contDiffOn_smooth_pderiv4 hopen k (hg₁_mod_cd i j)) z₀ hz₀_cyl
      change pderiv4 α (fun z =>
        pderiv4 r (fun w => g₁_mod w s ρ) z +
        pderiv4 s (fun w => g₁_mod w r ρ) z -
        pderiv4 ρ (fun w => g₁_mod w r s) z) z₀ = _
      rw [pderiv4_sub ((hd1 r s ρ).fun_add (hd1 s r ρ)) (hd1 ρ r s) α,
          pderiv4_add (hd1 r s ρ) (hd1 s r ρ) α]
    have hd2_const_lift : ∀ (c₀ : ℝ) {G : Pt2 → ℝ} (hG : ContDiff ℝ smoothOrder G) (α β : Fin 4),
        pderiv4 α (pderiv4 β (fun z => c₀ * liftPt2_4 G z)) z₀ =
          if α = 2 ∧ β = 2 then c₀ * pderivX (pderivX G) p₀
          else if (α = 2 ∧ β = 3) ∨ (α = 3 ∧ β = 2) then c₀ * pderivX (pderivY G) p₀
          else if α = 3 ∧ β = 3 then c₀ * pderivY (pderivY G) p₀
          else 0 := by
      intro c₀ G hG α β
      have hcommG : pderivY (pderivX G) p₀ = pderivX (pderivY G) p₀ :=
        (pderivX_pderivY_comm hG p₀).symm
      have heq1 : pderiv4 β (fun z => c₀ * liftPt2_4 G z) =
          fun z => c₀ * pderiv4 β (liftPt2_4 G) z := by
        ext z; exact pderiv4_const_mul ((contDiff_liftPt2_4 hG).differentiable (by simp [smoothOrder]) z) c₀ β
      rw [heq1]
      fin_cases α <;> fin_cases β <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          or_self, or_true, or_false, and_self, and_true, and_false, ↓reduceIte,
          pderiv4_zero_liftPt2_4, pderiv4_one_liftPt2_4,
          pderiv4_two_liftPt2_4 hG, pderiv4_three_liftPt2_4 hG,
          pderiv4_two_liftPt2_4 (contDiff_smooth_pderivX hG),
          pderiv4_three_liftPt2_4 (contDiff_smooth_pderivX hG),
          pderiv4_two_liftPt2_4 (contDiff_smooth_pderivY hG),
          pderiv4_three_liftPt2_4 (contDiff_smooth_pderivY hG),
          mul_zero, pderiv4_zero_fn]
      · rw [pderiv4_const_mul ((contDiff_liftPt2_4 (contDiff_smooth_pderivX hG)).differentiable (by simp [smoothOrder]) z₀) c₀ 0,
            pderiv4_zero_liftPt2_4]; ring
      · rw [pderiv4_const_mul ((contDiff_liftPt2_4 (contDiff_smooth_pderivY hG)).differentiable (by simp [smoothOrder]) z₀) c₀ 0,
            pderiv4_zero_liftPt2_4]; ring
      · rw [pderiv4_const_mul ((contDiff_liftPt2_4 (contDiff_smooth_pderivX hG)).differentiable (by simp [smoothOrder]) z₀) c₀ 1,
            pderiv4_one_liftPt2_4]; ring
      · rw [pderiv4_const_mul ((contDiff_liftPt2_4 (contDiff_smooth_pderivY hG)).differentiable (by simp [smoothOrder]) z₀) c₀ 1,
            pderiv4_one_liftPt2_4]; ring
      · rw [pderiv4_const_mul ((contDiff_liftPt2_4 (contDiff_smooth_pderivX hG)).differentiable (by simp [smoothOrder]) z₀) c₀ 2,
            pderiv4_two_liftPt2_4 (contDiff_smooth_pderivX hG)]; simp [z₀]
      · rw [pderiv4_const_mul ((contDiff_liftPt2_4 (contDiff_smooth_pderivY hG)).differentiable (by simp [smoothOrder]) z₀) c₀ 2,
            pderiv4_two_liftPt2_4 (contDiff_smooth_pderivY hG)]; simp [z₀]
      · rw [pderiv4_const_mul ((contDiff_liftPt2_4 (contDiff_smooth_pderivX hG)).differentiable (by simp [smoothOrder]) z₀) c₀ 3,
            pderiv4_three_liftPt2_4 (contDiff_smooth_pderivX hG)]; simp [z₀, hcommG]
      · rw [pderiv4_const_mul ((contDiff_liftPt2_4 (contDiff_smooth_pderivY hG)).differentiable (by simp [smoothOrder]) z₀) c₀ 3,
            pderiv4_three_liftPt2_4 (contDiff_smooth_pderivY hG)]; simp [z₀]
    have hd2_lift_1 : ∀ {G : Pt2 → ℝ} (hG : ContDiff ℝ smoothOrder G) (α β : Fin 4),
        pderiv4 α (pderiv4 β (liftPt2_4 G)) z₀ =
          if α = 2 ∧ β = 2 then pderivX (pderivX G) p₀
          else if (α = 2 ∧ β = 3) ∨ (α = 3 ∧ β = 2) then pderivX (pderivY G) p₀
          else if α = 3 ∧ β = 3 then pderivY (pderivY G) p₀
          else 0 := by
      intro G hG α β
      have := hd2_const_lift 1 hG α β
      simpa only [one_mul] using this
    have hd2_g₁ : ∀ (α β r s : Fin 4),
        pderiv4 α (pderiv4 β (fun z => g₁_mod z r s)) z₀ =
          if (r = 0 ∧ s = 1) ∨ (r = 1 ∧ s = 0) then
            pderiv4 α (pderiv4 β (fun z => (-2 : ℝ) * liftPt2_4 ω_in z)) z₀
          else if (r = 1 ∧ s = 2) ∨ (r = 2 ∧ s = 1) then
            (if α = 0 ∧ β ≠ 0 then pderiv4 β q2 z₀ else 0) +
            (if β = 0 ∧ α ≠ 0 then pderiv4 α q2 z₀ else 0)
          else if (r = 1 ∧ s = 3) ∨ (r = 3 ∧ s = 1) then
            (if α = 0 ∧ β ≠ 0 then pderiv4 β q3 z₀ else 0) +
            (if β = 0 ∧ α ≠ 0 then pderiv4 α q3 z₀ else 0)
          else if r = 2 ∧ s = 2 then
            pderiv4 α (pderiv4 β (fun z => c_g * liftPt2_4 H22 z)) z₀
          else if (r = 2 ∧ s = 3) ∨ (r = 3 ∧ s = 2) then
            pderiv4 α (pderiv4 β (fun z => c_g * liftPt2_4 H23 z)) z₀
          else if r = 3 ∧ s = 3 then
            pderiv4 α (pderiv4 β (fun z => c_g * liftPt2_4 H33 z)) z₀
          else 0 := by
      intro α β r s
      fin_cases r <;> fin_cases s <;>
        simp only [g₁_mod, stage2TopMod, q2, q3, qA, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          or_self, or_true, or_false, and_self, and_true, and_false, ↓reduceIte]
      all_goals
        first
        | simp only [pderiv4_zero_fn]
        | rfl
        | exact pderiv4_two_coord0_mul_at_slicePt4 hp₀ hq2_cd hq2_z0 α β
        | exact pderiv4_two_coord0_mul_at_slicePt4 hp₀ hq3_cd hq3_z0 α β
    have hq_eval : ∀ (E A : Fin 4), (E = 2 ∨ E = 3) → (A = 2 ∨ A = 3) →
        pderiv4 E (if A = 2 then q2 else q3) z₀ =
          (-4 / μ_div) * (
            (1 / 2 : ℝ) * unitKerrKappa b * pderiv4 E (pderiv4 A (liftPt2_4 ω_in)) z₀ +
            (pderiv4 E (pderiv4 2 (γC 2 A)) z₀ - pderiv4 E (pderiv4 A (γC 2 2)) z₀) +
            (pderiv4 E (pderiv4 3 (γC 3 A)) z₀ - pderiv4 E (pderiv4 A (γC 3 3)) z₀)) := by
      intro E A hE hA
      rcases hA with rfl | rfl
      · simp only [Fin.isValue, ↓reduceIte]; rw [hq2_d E hE, hpE_Ric1A E 2 hE (Or.inl rfl)]
      · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; rw [hq3_d E hE, hpE_Ric1A E 3 hE (Or.inr rfl)]
    have hbg_Ω_s : (unitKerrVacJet b hb c).Ω₀ (slicePt4 p₀) = 1 := hbg_Ω_z0
    have hq22 := hq_eval 2 2 (Or.inl rfl) (Or.inl rfl)
    have hq32 := hq_eval 3 2 (Or.inr rfl) (Or.inl rfl)
    have hq23 := hq_eval 2 3 (Or.inl rfl) (Or.inr rfl)
    have hq33 := hq_eval 3 3 (Or.inr rfl) (Or.inr rfl)
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte] at hq22 hq32 hq23 hq33
    have hq1_zero : pderiv4 1 q2 z₀ = 0 ∧ pderiv4 1 q3 z₀ = 0 := by
      have mk1 : ∀ A : Fin 4, (A = 2 ∨ A = 3) → pderiv4 1 (qA A) z₀ = 0 := by
        intro A hA
        have hline : HasDerivAt (fun s : ℝ => qA A (z₀ + s • basisVec4 1)) 0 0 := by
          -- Every term of `qA A (z₀ + s • basisVec4 1)` vanishes identically for `|s| < 1`!
          have hev : (fun s : ℝ => qA A (z₀ + s • basisVec4 1)) =ᶠ[𝓝 0] fun _ => 0 := by
            filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with s hs
            have hpt : ∀ {G : Pt2 → ℝ}, G p₀ = 0 →
                G ((projH4 (z₀ + s • basisVec4 1)) 2, (projH4 (z₀ + s • basisVec4 1)) 3) = 0 := by
              intro G hG0
              have h23 : ((projH4 (z₀ + s • basisVec4 1)) 2, (projH4 (z₀ + s • basisVec4 1)) 3) = p₀ := by
                ext <;> simp [z₀, slicePt4, projH4, projH4CLM, mkVec4, basisVec4_apply]
              rw [h23]; exact hG0
            have hRic_s : linRicci4 g₀ (linJetMetric4 J₀ δJ₀) (projH4 (z₀ + s • basisVec4 1)) 1 A = 0 := by
              let ws := projH4 (z₀ + s • basisVec4 1)
              have hws_23 : (ws 2, ws 3) = p₀ := by
                ext <;> simp [ws, z₀, slicePt4, projH4, projH4CLM, mkVec4, basisVec4_apply]
              rw [hRic1A_formula A hA ws]
              have hp_om_s : pderiv4 A (liftPt2_4 ω_in) ws = 0 := by
                rcases hA with rfl | rfl
                · rw [pderiv4_two_liftPt2_4 hω_cd]; simpa [liftPt2_4, hws_23] using hωX
                · rw [pderiv4_three_liftPt2_4 hω_cd]; simpa [liftPt2_4, hws_23] using hωY
              have hγ_s : ∀ C B : Fin 4, (C = 2 ∨ C = 3) → (B = 2 ∨ B = 3) →
                  γC C B ws = 0 ∧ ∀ D : Fin 4, (D = 2 ∨ D = 3) → pderiv4 D (γC C B) ws = 0 := by
                intro C B hC hB
                have hws_cyl : ws ∈ cylH4 0 2 := by
                  have h1 : |s| < 1 := by simpa [Real.dist_eq] using hs
                  have habs := abs_lt.mp h1
                  refine ⟨⟨?_, ?_⟩, ?_⟩
                  · simp [ws, z₀, slicePt4, projH4, projH4CLM, mkVec4, basisVec4_apply]; linarith
                  · simp [ws, z₀, slicePt4, projH4, projH4CLM, mkVec4, basisVec4_apply]; linarith
                  · change (ws 2, ws 3) ∈ stereoDisk2 4; rw [hws_23]; exact hp₀
                have h1_xy : XYJetZeroAt 1 p₀ (fun w => if B = 2 then liftPt2_4 H22 w else liftPt2_4 H23 w) := by
                  rcases hB with rfl | rfl
                  · simpa only [↓reduceIte] using h22_xy
                  · have hne : (3 : Fin 4) ≠ 2 := by decide
                    simpa only [hne, ↓reduceIte] using h23_xy
                have h2_xy : XYJetZeroAt 1 p₀ (fun w => if B = 2 then liftPt2_4 H23 w else liftPt2_4 H33 w) := by
                  rcases hB with rfl | rfl
                  · simpa only [↓reduceIte] using h23_xy
                  · have hne : (3 : Fin 4) ≠ 2 := by decide
                    simpa only [hne, ↓reduceIte] using h33_xy
                have hws_eq : ws = mkVec4 0 (1 + s) p₀.1 p₀.2 := by
                  ext m; fin_cases m <;> simp [ws, z₀, slicePt4, projH4, projH4CLM, mkVec4, basisVec4_apply]
                have hv_s : 1 + s ∈ Ioo (0 : ℝ) 2 := by
                  have h1 : |s| < 1 := by simpa [Real.dist_eq] using hs
                  have habs := abs_lt.mp h1
                  exact ⟨by linarith, by linarith⟩
                have hj1 : Jet4ZeroAt 1 ws (γC C B) := by
                  rw [hws_eq] at hws_cyl ⊢
                  have i2 := hinv_C_cd C 2 hC (Or.inl rfl)
                  have i3 := hinv_C_cd C 3 hC (Or.inr rfl)
                  have c1 : ContDiffOn ℝ smoothOrder
                      (fun w => if B = 2 then liftPt2_4 H22 w else liftPt2_4 H23 w) (cylH4 0 2) := by
                    rcases hB with rfl | rfl <;>
                      simp [(contDiff_liftPt2_4 hH22_cd).contDiffOn, (contDiff_liftPt2_4 hH23_cd).contDiffOn]
                  have c2 : ContDiffOn ℝ smoothOrder
                      (fun w => if B = 2 then liftPt2_4 H23 w else liftPt2_4 H33 w) (cylH4 0 2) := by
                    rcases hB with rfl | rfl <;>
                      simp [(contDiff_liftPt2_4 hH23_cd).contDiffOn, (contDiff_liftPt2_4 hH33_cd).contDiffOn]
                  have j_1 : Jet4ZeroAt 1 (mkVec4 0 (1 + s) p₀.1 p₀.2)
                      (fun w => if B = 2 then liftPt2_4 H22 w else liftPt2_4 H23 w) := by
                    have := Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv_s c1 h1_xy
                    rcases hB with rfl | rfl <;> simpa [liftPt2_4_comp_projH4] using this
                  have j_2 : Jet4ZeroAt 1 (mkVec4 0 (1 + s) p₀.1 p₀.2)
                      (fun w => if B = 2 then liftPt2_4 H23 w else liftPt2_4 H33 w) := by
                    have := Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv_s c2 h2_xy
                    rcases hB with rfl | rfl <;> simpa [liftPt2_4_comp_projH4] using this
                  have hfac : ContDiffOn ℝ smoothOrder
                      (fun w => (1 / 2 : ℝ) * (α_g * unitKerrKappa b * c_g) * kerrExpWeight b α_g w) (cylH4 0 2) :=
                    contDiffOn_const.mul ew_α
                  have hsum_cd := (i2.mul c1).add (i3.mul c2)
                  have hsum_j1 := (Jet4ZeroAt.mul hopen hws_cyl i2 c1 j_1).add hopen hws_cyl
                    (i2.mul c1) (i3.mul c2) (Jet4ZeroAt.mul hopen hws_cyl i3 c2 j_2)
                  exact Jet4ZeroAt.mul hopen hws_cyl hfac hsum_cd hsum_j1
                exact ⟨hj1.1, fun D _ => hj1.2 D⟩
              rw [hp_om_s,
                  (hγ_s 2 A (Or.inl rfl) hA).2 2 (Or.inl rfl),
                  (hγ_s 2 2 (Or.inl rfl) (Or.inl rfl)).2 A hA,
                  (hγ_s 3 A (Or.inr rfl) hA).2 3 (Or.inr rfl),
                  (hγ_s 3 3 (Or.inr rfl) (Or.inr rfl)).2 A hA]
              have hγ_s0 : ∀ C B : Fin 4, (C = 2 ∨ C = 3) → (B = 2 ∨ B = 3) → γC C B ws = 0 :=
                fun C B hC hB => (hγ_s C B hC hB).1
              simp only [Finset.sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
                Finset.sum_singleton,
                hγ_s0 2 A (Or.inl rfl) hA, hγ_s0 3 A (Or.inr rfl) hA,
                hγ_s0 2 2 (Or.inl rfl) (Or.inl rfl), hγ_s0 3 2 (Or.inr rfl) (Or.inl rfl),
                hγ_s0 2 3 (Or.inl rfl) (Or.inr rfl), hγ_s0 3 3 (Or.inr rfl) (Or.inr rfl)]
              ring
            have hquot_s : pderiv4 1 (fun w => 2 * δJ₀.Ω₀ w / J_bg.Ω₀ w) (projH4 (z₀ + s • basisVec4 1)) = 0 := by
              have e := congrFun (show (fun z => pderiv4 1 (fun w => 2 * δJ₀.Ω₀ w / J_bg.Ω₀ w) (projH4 z)) =
                  fun z => (-unitKerrKappa b * kerrExpWeight b (-1) z) * liftPt2_4 ω_in z by
                ext z
                have hqe : (fun w => 2 * δJ₀.Ω₀ w / J_bg.Ω₀ w) =
                    fun w => kerrExpWeight b (-1) w * liftPt2_4 ω_in w := by
                  ext w; dsimp only [δJ₀, stage1TopPertJet, zeroJetData4, liftPt2_4]; rw [unitKerrVacJet_Ω₀_eq]
                  have he1 : kerrExpWeight b (1 / 2) w ≠ 0 := ne_of_gt (Real.exp_pos _)
                  have hm : kerrExpWeight b (-1) w * kerrExpWeight b (1 / 2) w = kerrExpWeight b (-1 / 2) w := by
                    rw [kerrExpWeight_mul]; congr 1; ring
                  rw [div_eq_iff he1]; linear_combination (ω_in (w 2, w 3)) * hm.symm
                rw [hqe, pderiv4_mul
                      ((contDiff_kerrExpWeight b (-1)).differentiable (by simp [smoothOrder]) (projH4 z))
                      ((contDiff_liftPt2_4 hω_cd).differentiable (by simp [smoothOrder]) (projH4 z)) 1,
                    pderiv4_one_kerrExpWeight, pderiv4_one_liftPt2_4]
                simp [liftPt2_4, kerrExpWeight_projH4]) (z₀ + s • basisVec4 1)
              change pderiv4 1 (fun w => 2 * δJ₀.Ω₀ w / J_bg.Ω₀ w) (projH4 (z₀ + s • basisVec4 1)) =
                (-unitKerrKappa b * kerrExpWeight b (-1) (z₀ + s • basisVec4 1)) *
                  liftPt2_4 ω_in (z₀ + s • basisVec4 1) at e
              rw [e]
              have : liftPt2_4 ω_in (z₀ + s • basisVec4 1) = 0 := by
                change ω_in ((z₀ + s • basisVec4 1).ofLp 2, (z₀ + s • basisVec4 1).ofLp 3) = 0
                have h23 : ((z₀ + s • basisVec4 1).ofLp 2, (z₀ + s • basisVec4 1).ofLp 3) = p₀ := by
                  ext <;> simp [z₀, slicePt4, mkVec4, basisVec4_apply]
                rw [h23]; exact hω0
              rw [this, mul_zero]
            have hdg_s : ∀ {H : Pt2 → ℝ}, ContDiff ℝ smoothOrder H → H p₀ = 0 →
                pderiv4 1 (fun w => c_g * kerrExpWeight b α_g w * H (w 2, w 3))
                  (projH4 (z₀ + s • basisVec4 1)) = 0 := by
              intro H hH hH0
              have hr : (fun w : Vec4 => c_g * kerrExpWeight b α_g w * H (w 2, w 3)) =
                  fun w => kerrExpWeight b α_g w * (c_g * liftPt2_4 H w) := by ext w; dsimp [liftPt2_4]; ring
              rw [hr, pderiv4_mul
                    ((contDiff_kerrExpWeight b α_g).differentiable (by simp [smoothOrder]) _)
                    ((contDiff_const.mul (contDiff_liftPt2_4 hH)).differentiable (by simp [smoothOrder]) _) 1,
                  pderiv4_const_mul ((contDiff_liftPt2_4 hH).differentiable (by simp [smoothOrder]) _) c_g 1,
                  pderiv4_one_liftPt2_4]
              have : liftPt2_4 H (projH4 (z₀ + s • basisVec4 1)) = 0 := hpt hH0
              rw [this]; simp
            dsimp only [qA, stage1TopQ, stage1TopDrift]
            rw [hquot_s, hRic_s]
            dsimp only [δJ₀, stage1TopPertJet, zeroJetData4]
            rw [hdg_s hH22_cd h22_0, hdg_s hH23_cd h23_0, hdg_s hH33_cd h33_0,
                hpt (G := ω_in) hω0, hpt (G := H22) h22_0,
                hpt (G := H23) h23_0, hpt (G := H33) h33_0]
            split_ifs <;> ring
          exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
        exact pderiv4_eq_of_hasDerivAt (hdiff_cyl (hqA_props A hA).1 z₀ hz₀_cyl) hline
      exact ⟨mk1 2 (Or.inl rfl), mk1 3 (Or.inr rfl)⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hrhs2_eq 0]; dsimp only [tanPairA, tanPairB]
      rw [eval_ric1 2 2]
      simp only [Fin.sum_univ_four, invStage0Mat4, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        zero_mul, add_zero, zero_add]
      simp only [hd2_B_g₁, hd2_g₁,
        Fin.isValue, Fin.reduceEq, or_self, or_true, or_false,
        and_self, and_true, and_false, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte,
        hq1_zero.1, hq1_zero.2, hq22, hq32, hq23, hq33,
        hd2_γC 2 2 2 2 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl),
        hd2_γC 2 3 3 2 (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl),
        hd2_γC 2 2 3 3 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)]
      simp only [Fin.isValue, Fin.reduceEq, or_self, or_true, or_false,
        and_self, and_true, and_false, ↓reduceIte,
        hd2_const_lift (-2) hω_cd, hd2_lift_1 hω_cd,
        hd2_const_lift c_g hH22_cd, hd2_const_lift c_g hH23_cd, hd2_const_lift c_g hH33_cd,
        hd2_lift_1 hH22_cd, hd2_lift_1 hH23_cd, hd2_lift_1 hH33_cd]
      dsimp only [J_bg, z₀, invStage0Mat4, μ_div]
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, projH4_slicePt4, hbg_Ω_s,
        hbg_g22_z0, hbg_g23_z0, hbg_g33_z0]
      dsimp only [ω_in, H22, H23, H33]
      repeat' first
        | rw [hωXX] | rw [hωXY] | rw [hωYY]
        | rw [h22_XX] | rw [h22_XY] | rw [h22_YY]
        | rw [h23_XX] | rw [h23_XY] | rw [h23_YY]
        | rw [h33_XX] | rw [h33_XY] | rw [h33_YY]
      dsimp only [g22, g23, g33, Δ₀, dxx, dxy, dyy]
      field_simp [hΔ_ne, hα_ne, hκ_ne]; ring
    · rw [hrhs2_eq 1]; dsimp only [tanPairA, tanPairB]
      rw [eval_ric1 2 3]
      simp only [Fin.sum_univ_four, invStage0Mat4, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        zero_mul, add_zero, zero_add]
      simp only [hd2_B_g₁, hd2_g₁,
        Fin.isValue, Fin.reduceEq, or_self, or_true, or_false,
        and_self, and_true, and_false, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte,
        hq1_zero.1, hq1_zero.2, hq22, hq32, hq23, hq33,
        hd2_γC 3 2 2 2 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl),
        hd2_γC 3 3 3 2 (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl),
        hd2_γC 3 2 3 3 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl),
        hd2_γC 2 2 2 3 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl),
        hd2_γC 2 3 2 2 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl),
        hd2_γC 2 3 3 3 (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)]
      simp only [Fin.isValue, Fin.reduceEq, or_self, or_true, or_false,
        and_self, and_true, and_false, ↓reduceIte,
        hd2_const_lift (-2) hω_cd, hd2_lift_1 hω_cd,
        hd2_const_lift c_g hH22_cd, hd2_const_lift c_g hH23_cd, hd2_const_lift c_g hH33_cd,
        hd2_lift_1 hH22_cd, hd2_lift_1 hH23_cd, hd2_lift_1 hH33_cd]
      dsimp only [J_bg, z₀, invStage0Mat4, μ_div]
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, projH4_slicePt4, hbg_Ω_s,
        hbg_g22_z0, hbg_g23_z0, hbg_g33_z0]
      dsimp only [ω_in, H22, H23, H33]
      repeat' first
        | rw [hωXX] | rw [hωXY] | rw [hωYY]
        | rw [h22_XX] | rw [h22_XY] | rw [h22_YY]
        | rw [h23_XX] | rw [h23_XY] | rw [h23_YY]
        | rw [h33_XX] | rw [h33_XY] | rw [h33_YY]
      dsimp only [g22, g23, g33, Δ₀, dxx, dxy, dyy]
      field_simp [hΔ_ne, hα_ne, hκ_ne]; ring
    · rw [hrhs2_eq 2]; dsimp only [tanPairA, tanPairB]
      rw [eval_ric1 3 3]
      simp only [Fin.sum_univ_four, invStage0Mat4, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        zero_mul, add_zero, zero_add]
      simp only [hd2_B_g₁, hd2_g₁,
        Fin.isValue, Fin.reduceEq, or_self, or_true, or_false,
        and_self, and_true, and_false, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte,
        hq1_zero.1, hq1_zero.2, hq22, hq32, hq23, hq33,
        hd2_γC 3 2 2 3 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl),
        hd2_γC 3 3 2 2 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl),
        hd2_γC 3 3 3 3 (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)]
      simp only [Fin.isValue, Fin.reduceEq, or_self, or_true, or_false,
        and_self, and_true, and_false, ↓reduceIte,
        hd2_const_lift (-2) hω_cd, hd2_lift_1 hω_cd,
        hd2_const_lift c_g hH22_cd, hd2_const_lift c_g hH23_cd, hd2_const_lift c_g hH33_cd,
        hd2_lift_1 hH22_cd, hd2_lift_1 hH23_cd, hd2_lift_1 hH33_cd]
      dsimp only [J_bg, z₀, invStage0Mat4, μ_div]
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, projH4_slicePt4, hbg_Ω_s,
        hbg_g22_z0, hbg_g23_z0, hbg_g33_z0]
      dsimp only [ω_in, H22, H23, H33]
      repeat' first
        | rw [hωXX] | rw [hωXY] | rw [hωYY]
        | rw [h22_XX] | rw [h22_XY] | rw [h22_YY]
        | rw [h23_XX] | rw [h23_XY] | rw [h23_YY]
        | rw [h33_XX] | rw [h33_XY] | rw [h33_YY]
      dsimp only [g22, g23, g33, Δ₀, dxx, dxy, dyy]
      field_simp [hΔ_ne, hα_ne, hκ_ne]; ring
  constructor
  · intro S hS
    have h := eval_stage12 1 (-1) (by norm_num) S (fun _ => 0) (fun _ => 0) (fun _ => 0)
      hS contDiff_const contDiff_const contDiff_const
    dsimp only [z₀, stage1TopPertJet, zeroJetData4] at h
    simp only [zero_mul, mul_zero, one_mul, neg_one_mul] at h
    unfold kerrF2OmegaPointwise qShearOmegaInitJet
    dsimp only [zeroJetData4]
    exact ⟨h.1.trans (by field_simp [hκ_ne]; ring),
           h.2.1.trans (by field_simp [hκ_ne]; ring),
           h.2.2.trans (by field_simp [hκ_ne]; ring)⟩
  · intro S22 S23 S33 hS22 hS23 hS33
    constructor
    · have h := eval_stage12 1 (-1) (by norm_num) (fun _ => 0) S22 S23 S33
        contDiff_const hS22 hS23 hS33
      dsimp only [z₀, stage1TopPertJet, zeroJetData4] at h
      simp only [zero_mul, mul_zero, one_mul, neg_one_mul] at h
      unfold kerrF2Sym2Pointwise qShearSym2InitJet
      dsimp only [zeroJetData4]
      exact ⟨h.1.trans (by ring), h.2.1.trans (by ring), h.2.2.trans (by ring)⟩
    · have h := eval_stage12 (unitKerrKappa b) (-2) (by norm_num) (fun _ => 0) S22 S23 S33
        contDiff_const hS22 hS23 hS33
      dsimp only [z₀, stage1TopPertJet, zeroJetData4] at h
      simp only [zero_mul, mul_zero] at h
      unfold kerrKFullPointwise linStage2Step pSubInitJet
      dsimp only [zeroJetData4]
      exact ⟨by rw [h.1]; field_simp [hκ_ne]; ring,
             by rw [h.2.1]; field_simp [hκ_ne]; ring,
             by rw [h.2.2]; field_simp [hκ_ne]; ring⟩

/-- **`+1` Sobolev Smoothing of `kerrKFullCLM + kerrF2Sym2CLM`**:
Because `kerrKFullPointwise` and `-kerrF2Sym2Pointwise` share the exact same 2nd-order symbol,
`kerrKFullCLM b hb r + kerrF2Sym2CLM b hb r` is a 1st-order operator factoring through
`sym2KillingIncl (r + 1) r`! -/
theorem factorsThroughSym2KillingIncl_kerrKFullCLM_add_kerrF2Sym2CLM
    (b : ℝ) (hb : |b| < 1) (r : ℕ) :
    FactorsThroughSym2KillingIncl r (kerrKFullCLM b hb r + kerrF2Sym2CLM b hb r) := by
  have hsum_eq :
      kerrKFullCLM b hb r + kerrF2Sym2CLM b hb r =
      mkSym2KillingCLM fun a₂ d₂ =>
        ∑ a₁ : Fin 3, ∑ d₁ : Fin 3,
          (extendChartDiffOpCLM 2 6 r (kerrKFullSlotCoeff b hb a₁ d₁ a₂ d₂)
              (fun c l => ((contDiffOn_kerrSlotCoeffs b hb).1 a₁ d₁ a₂ d₂ c l).2.1)
              dirs2 dirs2_length_le +
           extendChartDiffOpCLM 2 6 r (kerrF2Sym2SlotCoeff b hb a₁ d₁ a₂ d₂)
              (fun c l => ((contDiffOn_kerrSlotCoeffs b hb).1 a₁ d₁ a₂ d₂ c l).1)
              dirs2 dirs2_length_le).comp (projKillingMatCLM (r + 2) a₁ d₁) := by
    ext T a₂ d₂
    simp only [kerrKFullCLM, kerrF2Sym2CLM, _root_.add_apply, Pi.add_apply,
      mkSym2KillingCLM_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
      projKillingMatCLM_apply, ← Finset.sum_add_distrib]
  rw [hsum_eq]
  refine FactorsThroughSym2KillingIncl.of_slots fun a₂ d₂ =>
    FactorsThroughSphereIncl.finset_sum Finset.univ fun a₁ _ =>
      FactorsThroughSphereIncl.finset_sum Finset.univ fun d₁ _ => ?_
  rw [extendChartDiffOpCLM_add]
  have hz := extendChartDiffOpCLM_zero 2 6 r dirs2 dirs2_length_le
  have htop : ∀ (l : Fin 6), (l = 3 ∨ l = 4 ∨ l = 5) → ∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
      kerrKFullSlotCoeff b hb a₁ d₁ a₂ d₂ c l p +
        kerrF2Sym2SlotCoeff b hb a₁ d₁ a₂ d₂ c l p = 0 := by
    intro l hl c p hp
    obtain ⟨hs22, hs23, hs33⟩ := contDiff_slotPlanar c a₁ d₁
    obtain ⟨⟨eF0, eF1, eF2⟩, ⟨eK0, eK1, eK2⟩⟩ :=
      (kerrStage12_pointwise_top_eval b hb c hp l hl).2 hs22 hs23 hs33
    unfold kerrKFullSlotCoeff kerrF2Sym2SlotCoeff killingChartOfPlanar
    dsimp only at eF0 eF1 eF2 eK0 eK1 eK2 ⊢
    rw [eF0, eF1, eF2, eK0, eK1, eK2]; ring
  have hsub := factorsThroughSphereIncl_extendChartDiffOpCLM_dirs2_sub r
    (fun c l p => kerrKFullSlotCoeff b hb a₁ d₁ a₂ d₂ c l p +
      kerrF2Sym2SlotCoeff b hb a₁ d₁ a₂ d₂ c l p)
    (fun _ _ _ => 0)
    (fun c l => (((contDiffOn_kerrSlotCoeffs b hb).1 a₁ d₁ a₂ d₂ c l).2.1).add
      (((contDiffOn_kerrSlotCoeffs b hb).1 a₁ d₁ a₂ d₂ c l).1))
    (fun _ _ => contDiffOn_const)
    (htop 3 (Or.inl rfl)) (htop 4 (Or.inr (Or.inl rfl))) (htop 5 (Or.inr (Or.inr rfl)))
  rw [hz, sub_zero] at hsub
  exact hsub.comp_right _

end TruthMines.SubextremalKerrHorizonGluing
