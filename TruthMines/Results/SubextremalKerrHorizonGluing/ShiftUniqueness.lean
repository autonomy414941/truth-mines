module

public import TruthMines.Results.SubextremalKerrHorizonGluing.JetUniqueness

/-! The first transport stage is independent of the transverse curvature cut data. -/

@[expose] public section
noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing
open TruthMines.BlackHoleUniqueness

theorem unique_stage1_from_seed {v_lo v_hi v₀ : ℝ}
    {W : Set Vec4} (hW_open : IsOpen W) (hW_sub : W ⊆ cylH4 v_lo v_hi)
    (hW_proj : ∀ u ∈ W, projH4 u ∈ W)
    (hW_ray : ∀ z ∈ W, ∀ s ∈ Icc (0 : ℝ) 1, rayToZ4 v₀ s z ∈ W)
    {J₁ J₂ : DoubleNullJetData4}
    (hJ₁_3 : JetDataContDiffOn4 3 v_lo v_hi J₁)
    (hJ₂_3 : JetDataContDiffOn4 3 v_lo v_hi J₂)
    (hΩ₁_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₁.Ω₀ w)
    (hg22₁_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₁.g22 w)
    (hdet₁_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₁.g22 w * J₁.g33 w - (J₁.g23 w) ^ 2)
    (hΩ₂_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₂.Ω₀ w)
    (hg22₂_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₂.g22 w)
    (hdet₂_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₂.g22 w * J₂.g33 w - (J₂.g23 w) ^ 2)
    (hproj₁ : JetDataProjInvOn4 W J₁)
    (hproj₂ : JetDataProjInvOn4 W J₂)
    (hstage0 : ∀ w ∈ W,
      J₁.Ω₀ w = J₂.Ω₀ w ∧ J₁.g22 w = J₂.g22 w ∧ J₁.g23 w = J₂.g23 w ∧ J₁.g33 w = J₂.g33 w)
    (hinit : ∀ w ∈ W, w 0=0 → w 1=v₀ →
      J₁.b12 w=J₂.b12 w ∧ J₁.b13 w=J₂.b13 w)
    (hRic₁ : ∀ w ∈ W, w 0 = 0 → ∀ μ ν : Fin 4, ricci4 (jetDoubleNullMetric4 J₁) w μ ν = 0)
    (hRic₂ : ∀ w ∈ W, w 0 = 0 → ∀ μ ν : Fin 4, ricci4 (jetDoubleNullMetric4 J₂) w μ ν = 0)
    : ∀ z∈W,J₁.b12 z=J₂.b12 z ∧ J₁.b13 z=J₂.b13 z := by
  have hJ₁_2 : JetDataContDiffOn4 2 v_lo v_hi J₁ := hJ₁_3.of_le (by norm_num)
  have hJ₂_2 : JetDataContDiffOn4 2 v_lo v_hi J₂ := hJ₂_3.of_le (by norm_num)
  have hJ₁_1 : JetDataContDiffOn4 1 v_lo v_hi J₁ := hJ₁_3.of_le (by norm_num)
  have hJ₂_1 : JetDataContDiffOn4 1 v_lo v_hi J₂ := hJ₂_3.of_le (by norm_num)
  -- Helper: Stage-0 derivatives `pderiv4 1` of `(Ω₀, g22, g23, g33)` agree on `W`:
  have hp_s0 : ∀ w ∈ W,
      pderiv4 1 J₁.Ω₀ w = pderiv4 1 J₂.Ω₀ w ∧
      pderiv4 1 J₁.g22 w = pderiv4 1 J₂.g22 w ∧
      pderiv4 1 J₁.g23 w = pderiv4 1 J₂.g23 w ∧
      pderiv4 1 J₁.g33 w = pderiv4 1 J₂.g33 w := by
    intro w hw
    refine ⟨pderiv4_eq_of_eventuallyEq (by filter_upwards [hW_open.mem_nhds hw] with u hu using (hstage0 u hu).1) 1,
            pderiv4_eq_of_eventuallyEq (by filter_upwards [hW_open.mem_nhds hw] with u hu using (hstage0 u hu).2.1) 1,
            pderiv4_eq_of_eventuallyEq (by filter_upwards [hW_open.mem_nhds hw] with u hu using (hstage0 u hu).2.2.1) 1,
            pderiv4_eq_of_eventuallyEq (by filter_upwards [hW_open.mem_nhds hw] with u hu using (hstage0 u hu).2.2.2) 1⟩
  -- Stage 0 metrics agree on `W`:
  have hmet0 : ∀ u ∈ W,
      jetDoubleNullMetric4 J₁.toStage0 u = jetDoubleNullMetric4 J₂.toStage0 u :=
    jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 hW_proj fun w hw => by
      obtain ⟨h1, h2, h3, h4⟩ := hstage0 w hw
      exact ⟨h1, h2, h3, h4, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hR0_eq := (ricci4_and_pderiv4_eq_on_open hW_open hmet0).1
  -- Stage 1 (`b12, b13`) via `y(w) = (stage1P2 J w, stage1P3 J w)`:
  have hb1_eq : ∀ z ∈ W, J₁.b12 z = J₂.b12 z ∧ J₁.b13 z = J₂.b13 z := by
    let y₁ : Vec4 → (Fin 2 → ℝ) := fun w i => if i = 0 then stage1P2 J₁ w else stage1P3 J₁ w
    let y₂ : Vec4 → (Fin 2 → ℝ) := fun w i => if i = 0 then stage1P2 J₂ w else stage1P3 J₂ w
    have hy₁_cd : ContDiffOn ℝ 1 y₁ W :=
      (contDiffOn_pi.mpr fun i => by
        fin_cases i <;> simp only [y₁, stage1P2, stage1P3, Fin.zero_eta, Fin.mk_one, Fin.isValue,
          Fin.reduceEq, ↓reduceIte]
        · exact ((hJ₁_1.hg22.mul hJ₁_1.hb12).add (hJ₁_1.hg23.mul hJ₁_1.hb13)).neg
        · exact ((hJ₁_1.hg23.mul hJ₁_1.hb12).add (hJ₁_1.hg33.mul hJ₁_1.hb13)).neg).mono hW_sub
    have hy₂_cd : ContDiffOn ℝ 1 y₂ W :=
      (contDiffOn_pi.mpr fun i => by
        fin_cases i <;> simp only [y₂, stage1P2, stage1P3, Fin.zero_eta, Fin.mk_one, Fin.isValue,
          Fin.reduceEq, ↓reduceIte]
        · exact ((hJ₂_1.hg22.mul hJ₂_1.hb12).add (hJ₂_1.hg23.mul hJ₂_1.hb13)).neg
        · exact ((hJ₂_1.hg23.mul hJ₂_1.hb12).add (hJ₂_1.hg33.mul hJ₂_1.hb13)).neg).mono hW_sub
    have hA1_c : ContinuousOn (stage1ODE_A4 J₁.Ω₀ J₁.g22 J₁.g23 J₁.g33) W :=
      (contDiffOn_stage1ODE_A4 0 (hJ₁_2.hΩ₀.of_le (by norm_num)) (hJ₁_2.hg22.of_le (by norm_num))
        (hJ₁_2.hg23.of_le (by norm_num)) (hJ₁_2.hg33.of_le (by norm_num))
        hΩ₁_pos hdet₁_pos).continuousOn.mono hW_sub
    have hy_eq : ∀ z ∈ W, y₁ z = y₂ z := fun z hz =>
      unique_linear_v_ode_on_ray_open hW_open hA1_c (F := stage1ODE_F4 J₁.toStage0)
        hy₁_cd hy₂_cd
        (fun w hw => by
          obtain ⟨_, hg22, hg23, hg33, hb12, hb13, _⟩ := hproj₁ w hw
          ext i; fin_cases i <;> simp [y₁, stage1P2, stage1P3, hg22, hg23, hg33, hb12, hb13])
        (fun w hw => by
          obtain ⟨_, hg22, hg23, hg33, hb12, hb13, _⟩ := hproj₂ w hw
          ext i; fin_cases i <;> simp [y₂, stage1P2, stage1P3, hg22, hg23, hg33, hb12, hb13])
        (fun w hw hw0 hw1 => by
          obtain ⟨h1, h2, h3, h4⟩ := hstage0 w hw
          obtain ⟨hb12, hb13⟩ := hinit w hw hw0 hw1
          ext i; fin_cases i <;> simp [y₁, y₂, stage1P2, stage1P3, h2, h3, h4, hb12, hb13])
        (fun w hw hw0 i => by
          have hwc := hW_sub hw
          have hΩ_ne : J₁.Ω₀ w ≠ 0 := ne_of_gt (hΩ₁_pos w hwc)
          have h4Ω_ne : 4 * (J₁.Ω₀ w) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩ_ne)
          obtain ⟨_, hE12, hE13⟩ :=
            ricci4_jet_toStage1_sub_toStage0 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos hwc hw0
          have h12 : ricci4 (jetDoubleNullMetric4 J₁.toStage1) w 1 2 = 0 := by
            have h2 := ricci4_jet_toStage2_sub_toStage1 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos
              hwc hw0 (μ := 1) (ν := 2) (by decide) (by decide)
            have h3 := (ricci4_jet_toStage3_sub_toStage2 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos
              hwc hw0).1 (μ := 1) (ν := 2) (by decide) (by decide)
            have h4 := ricci4_jet_sub_toStage3 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos hwc hw0 1 2
            simp only [stage2RicOp, Fin.isValue, Fin.reduceEq, and_false, false_and, or_self,
              ↓reduceIte] at h2 h4
            linarith [h2, h3, h4, hRic₁ w hw hw0 1 2]
          have h13 : ricci4 (jetDoubleNullMetric4 J₁.toStage1) w 1 3 = 0 := by
            have h2 := ricci4_jet_toStage2_sub_toStage1 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos
              hwc hw0 (μ := 1) (ν := 3) (by decide) (by decide)
            have h3 := (ricci4_jet_toStage3_sub_toStage2 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos
              hwc hw0).1 (μ := 1) (ν := 3) (by decide) (by decide)
            have h4 := ricci4_jet_sub_toStage3 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos hwc hw0 1 3
            simp only [stage2RicOp, Fin.isValue, Fin.reduceEq, and_false, false_and, or_self,
              ↓reduceIte] at h2 h4
            linarith [h2, h3, h4, hRic₁ w hw hw0 1 3]
          rw [h12] at hE12; rw [h13] at hE13
          have hpz : projH4 w = w := projH4_eq_self hw0
          have hΩ0 : J₁.toStage0.Ω₀ = J₁.Ω₀ := rfl
          fin_cases i <;>
            simp only [y₁, stage1ODE_A4, matFinCLMField_apply, Fin.sum_univ_two, stage1Drift4,
              stage1ODE_F4, hΩ0, Fin.zero_eta, Fin.mk_one, Fin.isValue,
              Fin.reduceEq, ↓reduceIte, hpz, mul_zero, zero_mul, add_zero, zero_add]
          · change pderiv4 1 (stage1P2 J₁) w = _
            have hmul := congr_arg (fun x => (4 * (J₁.Ω₀ w) ^ 2) * x) hE12
            rw [← mul_assoc, mul_one_div_cancel h4Ω_ne, one_mul] at hmul
            linear_combination -hmul
          · change pderiv4 1 (stage1P3 J₁) w = _
            have hmul := congr_arg (fun x => (4 * (J₁.Ω₀ w) ^ 2) * x) hE13
            rw [← mul_assoc, mul_one_div_cancel h4Ω_ne, one_mul] at hmul
            linear_combination -hmul)
        (fun w hw hw0 i => by
          have hwc := hW_sub hw
          obtain ⟨hsΩ, hsg22, hsg23, hsg33⟩ := hstage0 w hw
          obtain ⟨hdΩ, hdg22, hdg23, hdg33⟩ := hp_s0 w hw
          have hΩ_ne : J₂.Ω₀ w ≠ 0 := ne_of_gt (hΩ₂_pos w hwc)
          have h4Ω_ne : 4 * (J₂.Ω₀ w) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩ_ne)
          obtain ⟨_, hE12, hE13⟩ :=
            ricci4_jet_toStage1_sub_toStage0 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos hwc hw0
          have h12 : ricci4 (jetDoubleNullMetric4 J₂.toStage1) w 1 2 = 0 := by
            have h2 := ricci4_jet_toStage2_sub_toStage1 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos
              hwc hw0 (μ := 1) (ν := 2) (by decide) (by decide)
            have h3 := (ricci4_jet_toStage3_sub_toStage2 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos
              hwc hw0).1 (μ := 1) (ν := 2) (by decide) (by decide)
            have h4 := ricci4_jet_sub_toStage3 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos hwc hw0 1 2
            simp only [stage2RicOp, Fin.isValue, Fin.reduceEq, and_false, false_and, or_self,
              ↓reduceIte] at h2 h4
            linarith [h2, h3, h4, hRic₂ w hw hw0 1 2]
          have h13 : ricci4 (jetDoubleNullMetric4 J₂.toStage1) w 1 3 = 0 := by
            have h2 := ricci4_jet_toStage2_sub_toStage1 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos
              hwc hw0 (μ := 1) (ν := 3) (by decide) (by decide)
            have h3 := (ricci4_jet_toStage3_sub_toStage2 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos
              hwc hw0).1 (μ := 1) (ν := 3) (by decide) (by decide)
            have h4 := ricci4_jet_sub_toStage3 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos hwc hw0 1 3
            simp only [stage2RicOp, Fin.isValue, Fin.reduceEq, and_false, false_and, or_self,
              ↓reduceIte] at h2 h4
            linarith [h2, h3, h4, hRic₂ w hw hw0 1 3]
          rw [h12, ← hR0_eq w hw 1 2] at hE12
          rw [h13, ← hR0_eq w hw 1 3] at hE13
          have hpz : projH4 w = w := projH4_eq_self hw0
          have hΩ0 : J₁.toStage0.Ω₀ = J₁.Ω₀ := rfl
          fin_cases i <;>
            simp only [y₂, stage1ODE_A4, matFinCLMField_apply, Fin.sum_univ_two, stage1Drift4,
              stage1ODE_F4, hΩ0, Fin.zero_eta, Fin.mk_one, Fin.isValue,
              Fin.reduceEq, ↓reduceIte, hpz, mul_zero, zero_mul, add_zero, zero_add,
              hsΩ, hsg22, hsg23, hsg33, hdΩ, hdg22, hdg23, hdg33]
          · change pderiv4 1 (stage1P2 J₂) w = _
            have hmul := congr_arg (fun x => (4 * (J₂.Ω₀ w) ^ 2) * x) hE12
            rw [← mul_assoc, mul_one_div_cancel h4Ω_ne, one_mul] at hmul
            linear_combination -hmul
          · change pderiv4 1 (stage1P3 J₂) w = _
            have hmul := congr_arg (fun x => (4 * (J₂.Ω₀ w) ^ 2) * x) hE13
            rw [← mul_assoc, mul_one_div_cancel h4Ω_ne, one_mul] at hmul
            linear_combination -hmul)
        hz (hW_ray z hz)
    intro z hz
    have h0 := congr_fun (hy_eq z hz) 0
    have h1 := congr_fun (hy_eq z hz) 1
    dsimp [y₁, y₂, stage1P2, stage1P3] at h0 h1
    obtain ⟨_, hg22, hg23, hg33⟩ := hstage0 z hz
    rw [hg22, hg23] at h0; rw [hg23, hg33] at h1
    have hdet_ne : J₂.g22 z * J₂.g33 z - (J₂.g23 z) ^ 2 ≠ 0 := ne_of_gt (hdet₂_pos z (hW_sub hz))
    have hb12_mul : (J₂.g22 z * J₂.g33 z - (J₂.g23 z) ^ 2) * (J₁.b12 z - J₂.b12 z) = 0 := by
      linear_combination -(J₂.g33 z) * h0 + (J₂.g23 z) * h1
    have hb13_mul : (J₂.g22 z * J₂.g33 z - (J₂.g23 z) ^ 2) * (J₁.b13 z - J₂.b13 z) = 0 := by
      linear_combination (J₂.g23 z) * h0 - (J₂.g22 z) * h1
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hb12_mul).resolve_left hdet_ne),
           sub_eq_zero.mp ((mul_eq_zero.mp hb13_mul).resolve_left hdet_ne)⟩
  exact hb1_eq

end TruthMines.SubextremalKerrHorizonGluing

