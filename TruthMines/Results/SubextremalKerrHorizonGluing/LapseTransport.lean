module

public import TruthMines.Results.SubextremalKerrHorizonGluing.JetTruncation

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-! #### Chain Step C1 (`J.toStage3` vs `J.toStage2`, solving Stage 3 `w1`) -/

private lemma christoffel4_toStage3_sub_toStage2_on_H {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 1 v_lo v_hi J)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2)
    {w : Vec4} (hw : w ∈ cylH4 v_lo v_hi) (hw0 : w 0 = 0) (σ a b : Fin 4) :
    christoffel4 (jetDoubleNullMetric4 J.toStage3) w σ a b -
      christoffel4 (jetDoubleNullMetric4 J.toStage2) w σ a b =
      if σ = 0 ∧ a = 0 ∧ b = 0 then 2 * J.w1 w else 0 := by
  let U := jetDoubleNullDomain4 v_lo v_hi J.toStage3 ∩ jetDoubleNullDomain4 v_lo v_hi J.toStage2
  have hU_open : IsOpen U :=
    (isOpen_jetDoubleNullDomain4 hJ.toStage3).inter (isOpen_jetDoubleNullDomain4 hJ.toStage2)
  have hw_U : w ∈ U :=
    ⟨mem_jetDoubleNullDomain4_of_zero hw hw0 (hg22_pos w hw) (hdet0_pos w hw),
     mem_jetDoubleNullDomain4_of_zero hw hw0 (hg22_pos w hw) (hdet0_pos w hw)⟩
  have hU_sub : U ⊆ cylH4 v_lo v_hi := fun _ hu => hu.1.1
  let h₁ := jetDoubleNullMetric4 J.toStage3
  let h₂ := jetDoubleNullMetric4 J.toStage2
  have hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 1 (fun u => h₁ u p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage3 p q).mono hU_sub
  have hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 1 (fun u => h₂ u p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage2 p q).mono hU_sub
  have h0_eq : ∀ u ∈ U, u 0 = 0 → h₁ u = h₂ u := by
    intro u _ hu0
    dsimp only [h₁, h₂]
    rw [jetDoubleNullMetric4_at_zero J.toStage3 hu0, jetDoubleNullMetric4_at_zero J.toStage2 hu0]
    rfl
  have hsub := christoffel4_sub_on_H_of_jet0_eq hU_open hc₁ hc₂ h0_eq hw_U hw0 σ a b
  dsimp only at hsub
  have hpw : projH4 w = w := projH4_eq_self hw0
  have hd0_01 : pderiv4 0 (fun u => h₁ u 0 1 - h₂ u 0 1) w = -4 * (J.Ω₀ w) ^ 2 * J.w1 w := by
    have hline : (fun t : ℝ => (fun u => h₁ u 0 1 - h₂ u 0 1) (w + t • basisVec4 0)) =
        fun t : ℝ => -2 * (J.Ω₀ w) ^ 2 * (Real.exp (2 * t * J.w1 w) - 1) := by
      have hsq_exp : ∀ A : ℝ, (Real.exp A) ^ 2 = Real.exp (2 * A) := fun A => by
        rw [sq, ← Real.exp_add]; ring_nf
      ext t
      simp [h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage3,
        DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0,
        doubleNullMetric4, jetOmega4, projH4_add_smul_basis0, hpw, basisVec4_apply, hw0,
        mul_pow, hsq_exp]
      ring_nf
    have hderiv : HasDerivAt
        (fun t : ℝ => (fun u => h₁ u 0 1 - h₂ u 0 1) (w + t • basisVec4 0))
        (-4 * (J.Ω₀ w) ^ 2 * J.w1 w) 0 := by
      rw [hline]
      have ha : HasDerivAt (fun t : ℝ => 2 * t * J.w1 w) (2 * J.w1 w) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).mul_const (J.w1 w)
      have he : HasDerivAt (fun t : ℝ => Real.exp (2 * t * J.w1 w) - 1) (2 * J.w1 w) 0 := by
        convert ha.exp.sub_const 1 using 1; simp
      convert he.const_mul (-2 * (J.Ω₀ w) ^ 2) using 1
      ring
    have hdiff : DifferentiableAt ℝ (fun u => h₁ u 0 1 - h₂ u 0 1) w :=
      (((hc₁ 0 1).contDiffAt (hU_open.mem_nhds hw_U)).differentiableAt one_ne_zero).sub
        (((hc₂ 0 1).contDiffAt (hU_open.mem_nhds hw_U)).differentiableAt one_ne_zero)
    exact pderiv4_eq_of_hasDerivAt hdiff hderiv
  have hd0_10 : pderiv4 0 (fun u => h₁ u 1 0 - h₂ u 1 0) w = -4 * (J.Ω₀ w) ^ 2 * J.w1 w := by
    have hfn : (fun u => h₁ u 1 0 - h₂ u 1 0) = fun u => h₁ u 0 1 - h₂ u 0 1 := by
      ext u; simp [h₁, h₂, jetDoubleNullMetric4, doubleNullMetric4]
    rw [hfn, hd0_01]
  have hd0_all : ∀ p q : Fin 4,
      pderiv4 0 (fun u => h₁ u p q - h₂ u p q) w =
        if (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) then -4 * (J.Ω₀ w) ^ 2 * J.w1 w else 0 := by
    intro p q
    by_cases hpq : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0)
    · rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [hd0_01]
      · simp [hd0_10]
    · simp only [hpq, ↓reduceIte]
      have hfn : (fun u => h₁ u p q - h₂ u p q) = fun _ => 0 := by
        ext u
        fin_cases p <;> fin_cases q <;>
          (try exact False.elim (hpq (by decide))) <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h₁, h₂, jetDoubleNullMetric4,
            doubleNullMetric4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
            Fin.isValue, jetBeta2, jetBeta3, jetGamma22, jetGamma23, jetGamma33,
            DoubleNullJetData4.toStage3, DoubleNullJetData4.toStage2,
            DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0, sub_self]
      rw [hfn, pderiv4_const]
  have hinv_w : (h₂ w)⁻¹ =
      doubleNullInvMat4 J.Ω₀ (fun _ => 0) (fun _ => 0) J.g22 J.g23 J.g33 w := by
    dsimp only [h₂]
    rw [jetDoubleNullMetric4_at_zero J.toStage2 hw0]
    dsimp only [DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0]
    exact inv_doubleNullMetric4 (ne_of_gt (hΩ₀_pos w hw)) (ne_of_gt (hdet0_pos w hw))
  have hΩ_ne : J.Ω₀ w ≠ 0 := ne_of_gt (hΩ₀_pos w hw)
  rw [hsub, hinv_w]
  simp only [hd0_all]
  by_cases h000 : σ = 0 ∧ a = 0 ∧ b = 0
  · rcases h000 with ⟨rfl, rfl, rfl⟩
    simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq,
      and_self, and_false, false_and, or_false, false_or, ↓reduceIte,
      doubleNullInvMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero]
    field_simp [hΩ_ne]; ring
  · simp only [h000, ↓reduceIte]
    fin_cases σ <;> fin_cases a <;> fin_cases b <;>
      (try exact False.elim (h000 ⟨rfl, rfl, rfl⟩)) <;>
      simp only [Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
        or_self, or_true, true_or, or_false, false_or, ↓reduceIte,
        doubleNullInvMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]

/-- **Chain Step C1 (`J.toStage3` vs `J.toStage2` along `{u = 0}`)**:
Introducing `w1` (`Ω ↦ Ω₀ exp(u w1)`) leaves `Ric_{μ ν}` unchanged (`0`) for all `μ ≠ 0, ν ≠ 0`,
and shifts `Ric_{0 1}` (and `Ric_{1 0}`) by `-2 * pderiv4 1 J.w1 z`. -/
theorem ricci4_jet_toStage3_sub_toStage2 {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 2 v_lo v_hi J)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2)
    {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) (hz0 : z 0 = 0) :
    (∀ {μ ν : Fin 4}, μ ≠ 0 → ν ≠ 0 →
      ricci4 (jetDoubleNullMetric4 J.toStage3) z μ ν -
        ricci4 (jetDoubleNullMetric4 J.toStage2) z μ ν = 0) ∧
    ricci4 (jetDoubleNullMetric4 J.toStage3) z 0 1 -
      ricci4 (jetDoubleNullMetric4 J.toStage2) z 0 1 = -2 * pderiv4 1 J.w1 z := by
  let U := jetDoubleNullDomain4 v_lo v_hi J.toStage3 ∩ jetDoubleNullDomain4 v_lo v_hi J.toStage2
  have hU_open : IsOpen U :=
    (isOpen_jetDoubleNullDomain4 hJ.toStage3).inter (isOpen_jetDoubleNullDomain4 hJ.toStage2)
  have hz_U : z ∈ U :=
    ⟨mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_pos z hz) (hdet0_pos z hz),
     mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_pos z hz) (hdet0_pos z hz)⟩
  have hU_sub : U ⊆ cylH4 v_lo v_hi := fun _ hw => hw.1.1
  let h₁ := jetDoubleNullMetric4 J.toStage3
  let h₂ := jetDoubleNullMetric4 J.toStage2
  have hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => h₁ w p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage3 p q).mono hU_sub
  have hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => h₂ w p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage2 p q).mono hU_sub
  have hdet₁ : ∀ w ∈ U, (h₁ w).det ≠ 0 :=
    fun w hw => det_jetDoubleNullMetric4_ne_zero (J := J.toStage3) hΩ₀_pos hw.1
  have hdet₂ : ∀ w ∈ U, (h₂ w).det ≠ 0 :=
    fun w hw => det_jetDoubleNullMetric4_ne_zero (J := J.toStage2) hΩ₀_pos hw.2
  let ΔΓ0 : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun w σ a b =>
    if σ = 0 ∧ a = 0 ∧ b = 0 then 2 * J.w1 w else 0
  have hΔΓ_on_H : ∀ w ∈ U, w 0 = 0 → ∀ σ a b : Fin 4,
      christoffel4 h₁ w σ a b - christoffel4 h₂ w σ a b = ΔΓ0 w σ a b :=
    fun w hw hw0 σ a b =>
      christoffel4_toStage3_sub_toStage2_on_H (hJ.of_le (by norm_num)) hΩ₀_pos hg22_pos hdet0_pos
        (hU_sub hw) hw0 σ a b
  have hopen_cyl := isOpen_cylH4 v_lo v_hi
  have hw1_diff_z : DifferentiableAt ℝ J.w1 z :=
    (hJ.hw1.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hΔΓ_diff : ∀ σ a b : Fin 4, DifferentiableAt ℝ (fun w => ΔΓ0 w σ a b) z := by
    intro σ a b
    dsimp only [ΔΓ0]
    by_cases h0 : σ = 0 ∧ a = 0 ∧ b = 0
    · simp only [h0, ↓reduceIte]; exact hw1_diff_z.const_mul 2
    · simp only [h0, ↓reduceIte]; exact differentiableAt_const 0
  -- Key row-0 inverse scaling identity on `U`: `(h₁ w)⁻¹ 0 ρ = exp(-2 u w1) * (h₂ w)⁻¹ 0 ρ`
  have hinv_row0 : ∀ w ∈ U, ∀ ρ : Fin 4,
      (h₁ w)⁻¹ 0 ρ = Real.exp (-2 * (w 0 : ℝ) * J.w1 (projH4 w)) * (h₂ w)⁻¹ 0 ρ := by
    intro w hw ρ
    have hp := projH4_mem_cylH4.mpr (hU_sub hw)
    have hΩ1 : jetOmega4 J.toStage3 w ≠ 0 :=
      ne_of_gt (mul_pos (hΩ₀_pos _ hp) (Real.exp_pos _))
    have hΩ2 : jetOmega4 J.toStage2 w ≠ 0 :=
      ne_of_gt (mul_pos (hΩ₀_pos _ hp) (Real.exp_pos _))
    have hsq_exp : ∀ A : ℝ, (Real.exp A) ^ 2 = Real.exp (2 * A) := fun A => by
      rw [sq, ← Real.exp_add]; ring_nf
    have hinv1 := inv_doubleNullMetric4 (Ω := jetOmega4 J.toStage3) (β2 := jetBeta2 J.toStage3)
      (β3 := jetBeta3 J.toStage3) (γ22 := jetGamma22 J.toStage3) (γ23 := jetGamma23 J.toStage3)
      (γ33 := jetGamma33 J.toStage3) (z := w) hΩ1 (ne_of_gt hw.1.2.2)
    have hinv2 := inv_doubleNullMetric4 (Ω := jetOmega4 J.toStage2) (β2 := jetBeta2 J.toStage2)
      (β3 := jetBeta3 J.toStage2) (γ22 := jetGamma22 J.toStage2) (γ23 := jetGamma23 J.toStage2)
      (γ33 := jetGamma33 J.toStage2) (z := w) hΩ2 (ne_of_gt hw.2.2.2)
    change (h₁ w)⁻¹ = _ at hinv1
    change (h₂ w)⁻¹ = _ at hinv2
    rw [hinv1, hinv2]
    have hΩ0_ne : (J.Ω₀ (projH4 w)) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (hΩ₀_pos _ hp))
    have hexp_ne : Real.exp (2 * (w 0 : ℝ) * J.w1 (projH4 w)) ≠ 0 := Real.exp_ne_zero _
    fin_cases ρ <;>
      simp only [doubleNullInvMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        jetOmega4, jetBeta2, jetBeta3, DoubleNullJetData4.toStage3, DoubleNullJetData4.toStage2,
        DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0,
        mul_pow, hsq_exp, Real.exp_zero, mul_one, mul_zero, zero_mul, add_zero]
    all_goals
      rw [show -2 * (w 0 : ℝ) * J.w1 (projH4 w) = -(2 * (w 0 : ℝ) * J.w1 (projH4 w)) by ring,
        Real.exp_neg]
      field_simp [hΩ0_ne, hexp_ne]
  have hpz : projH4 z = z := projH4_eq_self hz0
  refine ⟨?_, ?_⟩
  · intro μ ν hμ hν
    rw [ricci4_sub_of_deltaGamma_on_H hU_open hc₁ hc₂ hdet₁ hdet₂ hΔΓ_on_H hz_U hz0 hΔΓ_diff μ hν]
    -- Every entry `(a, b)` with `a ≠ 0 ∧ b ≠ 0` is identical in `h₁` and `h₂`:
    have hentry_eq : ∀ {a b : Fin 4}, a ≠ 0 → b ≠ 0 → (fun u => h₁ u a b) = fun u => h₂ u a b := by
      intro a b ha hb
      ext u
      fin_cases a <;> fin_cases b <;> (try contradiction) <;>
        simp [h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage3,
          DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0,
          doubleNullMetric4, jetBeta2, jetBeta3, jetGamma22, jetGamma23, jetGamma33]
    have hΓ0_ev : (fun w => christoffel4 h₁ w 0 ν μ - christoffel4 h₂ w 0 ν μ) =ᶠ[𝓝 z]
        fun w => (w 0 : ℝ) * (-2 * J.w1 (projH4 w) *
          (if w 0 = 0 then 1 else
            (Real.exp (-2 * (w 0 : ℝ) * J.w1 (projH4 w)) - 1) /
              (-2 * (w 0 : ℝ) * J.w1 (projH4 w)))) * 0 +
          (Real.exp (-2 * (w 0 : ℝ) * J.w1 (projH4 w)) - 1) * christoffel4 h₂ w 0 ν μ := by
      filter_upwards [hU_open.mem_nhds hz_U] with w hw
      simp only [mul_zero, zero_add]
      unfold christoffel4
      have h00 : (h₁ w)⁻¹ 0 0 = 0 ∧ (h₂ w)⁻¹ 0 0 = 0 := by
        have h := hinv_row0 w hw 0
        have hp := projH4_mem_cylH4.mpr (hU_sub hw)
        have hΩ2 : jetOmega4 J.toStage2 w ≠ 0 :=
          ne_of_gt (mul_pos (hΩ₀_pos _ hp) (Real.exp_pos _))
        have hinv2 := inv_doubleNullMetric4 (Ω := jetOmega4 J.toStage2) (β2 := jetBeta2 J.toStage2)
          (β3 := jetBeta3 J.toStage2) (γ22 := jetGamma22 J.toStage2) (γ23 := jetGamma23 J.toStage2)
          (γ33 := jetGamma33 J.toStage2) (z := w) hΩ2 (ne_of_gt hw.2.2.2)
        change (h₂ w)⁻¹ = _ at hinv2
        have h20 : (h₂ w)⁻¹ 0 0 = 0 := by rw [hinv2]; simp [doubleNullInvMat4]
        exact ⟨by rw [h, h20, mul_zero], h20⟩
      simp only [Fin.sum_univ_four, h00.1, h00.2, zero_mul, zero_add,
        hinv_row0 w hw 1, hinv_row0 w hw 2, hinv_row0 w hw 3,
        hentry_eq hμ (by decide : (1 : Fin 4) ≠ 0),
        hentry_eq hν (by decide : (1 : Fin 4) ≠ 0),
        hentry_eq hμ (by decide : (2 : Fin 4) ≠ 0),
        hentry_eq hν (by decide : (2 : Fin 4) ≠ 0),
        hentry_eq hμ (by decide : (3 : Fin 4) ≠ 0),
        hentry_eq hν (by decide : (3 : Fin 4) ≠ 0),
        hentry_eq hν hμ]
      ring
    have hexp_cd : ContDiffOn ℝ 1 (fun w : Vec4 => Real.exp (-2 * (w 0 : ℝ) * J.w1 (projH4 w)) - 1) U :=
      ((((contDiffOn_const.mul (contDiffOn_coord4 0 U)).mul
        ((contDiffOn_comp_projH4 hJ.hw1).of_le (by norm_num) |>.mono hU_sub)).exp).sub contDiffOn_const)
    have hexp_d : DifferentiableAt ℝ (fun w : Vec4 => Real.exp (-2 * (w 0 : ℝ) * J.w1 (projH4 w)) - 1) z :=
      (hexp_cd.contDiffAt (hU_open.mem_nhds hz_U)).differentiableAt one_ne_zero
    have hΓ2_d : DifferentiableAt ℝ (fun w => christoffel4 h₂ w 0 ν μ) z :=
      ((contDiffOn_christoffel4_nat 1 hU_open hc₂ hdet₂ 0 ν μ).contDiffAt
        (hU_open.mem_nhds hz_U)).differentiableAt one_ne_zero
    have hp_exp : pderiv4 0 (fun w : Vec4 => Real.exp (-2 * (w 0 : ℝ) * J.w1 (projH4 w)) - 1) z =
        -2 * J.w1 z := by
      refine pderiv4_eq_of_hasDerivAt hexp_d ?_
      have hline : (fun t : ℝ => Real.exp (-2 * ((z + t • basisVec4 0) 0 : ℝ) *
            J.w1 (projH4 (z + t • basisVec4 0))) - 1) =
          fun t : ℝ => Real.exp (-2 * t * J.w1 z) - 1 := by
        ext t; simp [projH4_add_smul_basis0, hpz, basisVec4_apply, hz0]
      rw [hline]
      have ha : HasDerivAt (fun t : ℝ => -2 * t * J.w1 z) (-2 * J.w1 z) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)).mul_const (J.w1 z)
      convert ha.exp.sub_const 1 using 1; simp
    have hp0_Γ : pderiv4 0 (fun w => christoffel4 h₁ w 0 ν μ - christoffel4 h₂ w 0 ν μ) z =
        -2 * J.w1 z * christoffel4 h₂ z 0 ν μ := by
      rw [pderiv4_eq_of_eventuallyEq hΓ0_ev 0]
      simp only [mul_zero, zero_add]
      rw [pderiv4_mul hexp_d hΓ2_d 0, hp_exp]
      simp [hz0]
    have hΔ_zero : ∀ c : Fin 4, c ≠ 0 → pderiv4 c (fun w => ΔΓ0 w c ν μ) z = 0 := by
      intro c hc
      have hfn : (fun w => ΔΓ0 w c ν μ) = fun _ => 0 := by ext w; simp [ΔΓ0, hc]
      rw [hfn, pderiv4_const]
    have hΔ_tr : ∀ σ : Fin 4, pderiv4 ν (fun w => ΔΓ0 w σ σ μ) z = 0 := by
      intro σ
      have hfn : (fun w => ΔΓ0 w σ σ μ) = fun _ => 0 := by ext w; simp [ΔΓ0, hμ]
      rw [hfn, pderiv4_const]
    rw [hp0_Γ, hΔ_zero 1 (by decide), hΔ_zero 2 (by decide), hΔ_zero 3 (by decide),
      Fin.sum_univ_four, hΔ_tr 0, hΔ_tr 1, hΔ_tr 2, hΔ_tr 3]
    simp only [Fin.sum_univ_four, ΔΓ0, Fin.isValue, Fin.reduceEq,
      hμ, hν, and_self, and_false, false_and, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero]
    ring
  · rw [ricci4_sub_of_deltaGamma_on_H hU_open hc₁ hc₂ hdet₁ hdet₂ hΔΓ_on_H hz_U hz0 hΔΓ_diff
      0 (by decide : (1 : Fin 4) ≠ 0)]
    -- Show `pderiv4 0 (christoffel4 h₁ · 0 1 0 - christoffel4 h₂ · 0 1 0) z = 0`
    let E1 : Vec4 → ℝ := fun w => Real.exp (-2 * (w 0 : ℝ) * J.w1 (projH4 w)) - 1
    let c0_2 : Vec4 → ℝ := fun w => -(1 / (2 * (J.Ω₀ (projH4 w)) ^ 2))
    let Φ : Vec4 → ℝ := fun w =>
      (1 / 2 : ℝ) * J.b12 (projH4 w) *
        ((h₁ w)⁻¹ 0 1 * (pderiv4 0 (fun u => h₂ u 1 2) w - pderiv4 2 (fun u => h₁ u 1 0) w) -
         (h₂ w)⁻¹ 0 1 * (pderiv4 0 (fun u => h₂ u 1 2) w - pderiv4 2 (fun u => h₂ u 1 0) w)) +
      (1 / 2 : ℝ) * J.b13 (projH4 w) *
        ((h₁ w)⁻¹ 0 1 * (pderiv4 0 (fun u => h₂ u 1 3) w - pderiv4 3 (fun u => h₁ u 1 0) w) -
         (h₂ w)⁻¹ 0 1 * (pderiv4 0 (fun u => h₂ u 1 3) w - pderiv4 3 (fun u => h₂ u 1 0) w))
    have hΓ010_ev : (fun w => christoffel4 h₁ w 0 1 0 - christoffel4 h₂ w 0 1 0) =ᶠ[𝓝 z]
        fun w => (1 / 2 : ℝ) * (E1 w * (h₂ w)⁻¹ 0 1) * pderiv4 0 (fun u => h₂ u 1 1) w +
          (w 0 : ℝ) * Φ w := by
      filter_upwards [hU_open.mem_nhds hz_U] with w hw
      have hp := projH4_mem_cylH4.mpr (hU_sub hw)
      have hΩ2 : jetOmega4 J.toStage2 w ≠ 0 :=
        ne_of_gt (mul_pos (hΩ₀_pos _ hp) (Real.exp_pos _))
      have hinv2 := inv_doubleNullMetric4 (Ω := jetOmega4 J.toStage2) (β2 := jetBeta2 J.toStage2)
        (β3 := jetBeta3 J.toStage2) (γ22 := jetGamma22 J.toStage2) (γ23 := jetGamma23 J.toStage2)
        (γ33 := jetGamma33 J.toStage2) (z := w) hΩ2 (ne_of_gt hw.2.2.2)
      change (h₂ w)⁻¹ = _ at hinv2
      have h20 : (h₂ w)⁻¹ 0 0 = 0 := by rw [hinv2]; simp [doubleNullInvMat4]
      have h10 : (h₁ w)⁻¹ 0 0 = 0 := by rw [hinv_row0 w hw 0, h20, mul_zero]
      have h2A : (h₂ w)⁻¹ 0 2 = (w 0 : ℝ) * J.b12 (projH4 w) * (h₂ w)⁻¹ 0 1 ∧
          (h₂ w)⁻¹ 0 3 = (w 0 : ℝ) * J.b13 (projH4 w) * (h₂ w)⁻¹ 0 1 := by
        rw [hinv2]
        simp [doubleNullInvMat4, jetBeta2, jetBeta3, DoubleNullJetData4.toStage2,
          DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0]
        constructor <;> ring
      have h1A : (h₁ w)⁻¹ 0 2 = (w 0 : ℝ) * J.b12 (projH4 w) * (h₁ w)⁻¹ 0 1 ∧
          (h₁ w)⁻¹ 0 3 = (w 0 : ℝ) * J.b13 (projH4 w) * (h₁ w)⁻¹ 0 1 := by
        rw [hinv_row0 w hw 2, hinv_row0 w hw 3, hinv_row0 w hw 1, h2A.1, h2A.2]
        constructor <;> ring
      have h11_eq : (fun u => h₁ u 1 1) = fun u => h₂ u 1 1 := by
        ext u; simp [h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage3,
          DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0,
          doubleNullMetric4, jetBeta2, jetBeta3, jetGamma22, jetGamma23, jetGamma33]
      have h12_eq : (fun u => h₁ u 1 2) = fun u => h₂ u 1 2 := by
        ext u; simp [h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage3,
          DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0,
          doubleNullMetric4, jetBeta2, jetBeta3, jetGamma22, jetGamma23, jetGamma33]
      have h13_eq : (fun u => h₁ u 1 3) = fun u => h₂ u 1 3 := by
        ext u; simp [h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage3,
          DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0,
          doubleNullMetric4, jetBeta2, jetBeta3, jetGamma22, jetGamma23, jetGamma33]
      have h0A_0 : ∀ (h : Sym2Field4), (∀ u, h u 0 2 = 0 ∧ h u 0 3 = 0 ∧ h u 0 1 = h u 1 0) →
          pderiv4 1 (fun u => h u 0 2) w = 0 ∧ pderiv4 1 (fun u => h u 0 3) w = 0 ∧
          pderiv4 1 (fun u => h u 0 1) w = pderiv4 1 (fun u => h u 1 0) w := by
        intro h hh
        have h2 : (fun u => h u 0 2) = fun _ => 0 := by ext u; exact (hh u).1
        have h3 : (fun u => h u 0 3) = fun _ => 0 := by ext u; exact (hh u).2.1
        have h01 : (fun u => h u 0 1) = fun u => h u 1 0 := by ext u; exact (hh u).2.2
        rw [h2, h3, h01]
        exact ⟨pderiv4_const 1 0 w, pderiv4_const 1 0 w, rfl⟩
      obtain ⟨h1_02, h1_03, h1_01⟩ := h0A_0 h₁ (fun u => by
        simp [h₁, jetDoubleNullMetric4, doubleNullMetric4])
      obtain ⟨h2_02, h2_03, h2_01⟩ := h0A_0 h₂ (fun u => by
        simp [h₂, jetDoubleNullMetric4, doubleNullMetric4])
      unfold christoffel4
      simp only [Fin.sum_univ_four, h10, h20, zero_mul, zero_add,
        h1_01, h2_01, h1_02, h2_02, h1_03, h2_03,
        h11_eq, h12_eq, h13_eq, h1A.1, h1A.2, h2A.1, h2A.2]
      dsimp only [Φ, E1]
      rw [hinv_row0 w hw 1]
      ring
    -- Evaluate `pderiv4 0` of both pieces at `z`:
    have hE1_cd : ContDiffOn ℝ 1 E1 U :=
      ((((contDiffOn_const.mul (contDiffOn_coord4 0 U)).mul
        ((contDiffOn_comp_projH4 hJ.hw1).of_le (by norm_num) |>.mono hU_sub)).exp).sub contDiffOn_const)
    have hinv1_cd : ContDiffOn ℝ 1 (fun w => (h₁ w)⁻¹ 0 1) U :=
      contDiffOn_matrix_inv_entry4_nat 1 hU_open
        (fun a b => (hc₁ a b).of_le (by norm_num)) hdet₁ 0 1
    have hinv2_cd : ContDiffOn ℝ 1 (fun w => (h₂ w)⁻¹ 0 1) U :=
      contDiffOn_matrix_inv_entry4_nat 1 hU_open
        (fun a b => (hc₂ a b).of_le (by norm_num)) hdet₂ 0 1
    have hp11_cd : ContDiffOn ℝ 1 (pderiv4 0 (fun u => h₂ u 1 1)) U :=
      contDiffOn_pderiv4_of_open 1 0 hU_open (hc₂ 1 1)
    have hp11_z : pderiv4 0 (fun u => h₂ u 1 1) z = 0 := by
      let g11_f : Vec4 → ℝ := fun u =>
        jetGamma22 J.toStage2 u * (J.b12 (projH4 u)) ^ 2 +
          2 * jetGamma23 J.toStage2 u * J.b12 (projH4 u) * J.b13 (projH4 u) +
          jetGamma33 J.toStage2 u * (J.b13 (projH4 u)) ^ 2
      have hg11_cd : ContDiffOn ℝ 2 g11_f (cylH4 v_lo v_hi) :=
        (((contDiffOn_jetDoubleNullMetric4 hJ.toStage2 2 2).mul ((contDiffOn_comp_projH4 hJ.hb12).pow 2)).add
          (((contDiffOn_const.mul (contDiffOn_jetDoubleNullMetric4 hJ.toStage2 2 3)).mul
            (contDiffOn_comp_projH4 hJ.hb12)).mul (contDiffOn_comp_projH4 hJ.hb13))).add
          ((contDiffOn_jetDoubleNullMetric4 hJ.toStage2 3 3).mul ((contDiffOn_comp_projH4 hJ.hb13).pow 2))
      have heq : (fun u => h₂ u 1 1) = fun u => (u 0) ^ 2 * g11_f u := by
        ext u; simp [h₂, g11_f, jetDoubleNullMetric4, DoubleNullJetData4.toStage2,
          DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0, doubleNullMetric4,
          jetBeta2, jetBeta3, jetGamma22, jetGamma23, jetGamma33]; ring
      rw [heq]
      exact ((jet_of_u_sq_mul hopen_cyl hg11_cd).1 z hz hz0).2 0
    have hΦ_cd : ContDiffOn ℝ 1 Φ U := by
      have hb12_u : ContDiffOn ℝ 1 (fun w => J.b12 (projH4 w)) U :=
        ((contDiffOn_comp_projH4 hJ.hb12).of_le (by norm_num)).mono hU_sub
      have hb13_u : ContDiffOn ℝ 1 (fun w => J.b13 (projH4 w)) U :=
        ((contDiffOn_comp_projH4 hJ.hb13).of_le (by norm_num)).mono hU_sub
      have hp12 := contDiffOn_pderiv4_of_open 1 0 hU_open (hc₂ 1 2)
      have hp13 := contDiffOn_pderiv4_of_open 1 0 hU_open (hc₂ 1 3)
      have hp2_1 := contDiffOn_pderiv4_of_open 1 2 hU_open (hc₁ 1 0)
      have hp2_2 := contDiffOn_pderiv4_of_open 1 2 hU_open (hc₂ 1 0)
      have hp3_1 := contDiffOn_pderiv4_of_open 1 3 hU_open (hc₁ 1 0)
      have hp3_2 := contDiffOn_pderiv4_of_open 1 3 hU_open (hc₂ 1 0)
      exact ((contDiffOn_const.mul hb12_u).mul
          ((hinv1_cd.mul (hp12.sub hp2_1)).sub (hinv2_cd.mul (hp12.sub hp2_2)))).add
        ((contDiffOn_const.mul hb13_u).mul
          ((hinv1_cd.mul (hp13.sub hp3_1)).sub (hinv2_cd.mul (hp13.sub hp3_2))))
    have hΦ_z : Φ z = 0 := by
      have h0_eq : ∀ u ∈ U, u 0 = 0 → h₁ u 1 0 = h₂ u 1 0 := fun u _ hu0 => by
        dsimp only [h₁, h₂]
        rw [jetDoubleNullMetric4_at_zero J.toStage3 hu0, jetDoubleNullMetric4_at_zero J.toStage2 hu0]
        rfl
      have hp2_eq : pderiv4 2 (fun u => h₁ u 1 0) z = pderiv4 2 (fun u => h₂ u 1 0) z :=
        pderiv4_eq_on_H_of_eq_on_H hU_open h0_eq hz_U hz0
          (((hc₁ 1 0).contDiffAt (hU_open.mem_nhds hz_U)).differentiableAt (by norm_num))
          (((hc₂ 1 0).contDiffAt (hU_open.mem_nhds hz_U)).differentiableAt (by norm_num))
          (by decide)
      have hp3_eq : pderiv4 3 (fun u => h₁ u 1 0) z = pderiv4 3 (fun u => h₂ u 1 0) z :=
        pderiv4_eq_on_H_of_eq_on_H hU_open h0_eq hz_U hz0
          (((hc₁ 1 0).contDiffAt (hU_open.mem_nhds hz_U)).differentiableAt (by norm_num))
          (((hc₂ 1 0).contDiffAt (hU_open.mem_nhds hz_U)).differentiableAt (by norm_num))
          (by decide)
      have hinv_z_eq : (h₁ z)⁻¹ 0 1 = (h₂ z)⁻¹ 0 1 := by
        rw [hinv_row0 z hz_U 1]; simp [hz0]
      dsimp only [Φ]
      rw [hinv_z_eq, hp2_eq, hp3_eq]
      ring
    have hp_term1 : pderiv4 0 (fun w => (1 / 2 : ℝ) * (E1 w * (h₂ w)⁻¹ 0 1) *
        pderiv4 0 (fun u => h₂ u 1 1) w) z = 0 := by
      have hd_left : DifferentiableAt ℝ (fun w => (1 / 2 : ℝ) * (E1 w * (h₂ w)⁻¹ 0 1)) z :=
        (((hE1_cd.contDiffAt (hU_open.mem_nhds hz_U)).differentiableAt one_ne_zero).fun_mul
          ((hinv2_cd.contDiffAt (hU_open.mem_nhds hz_U)).differentiableAt one_ne_zero)).const_mul _
      have hd_right : DifferentiableAt ℝ (pderiv4 0 (fun u => h₂ u 1 1)) z :=
        (hp11_cd.contDiffAt (hU_open.mem_nhds hz_U)).differentiableAt one_ne_zero
      rw [pderiv4_mul hd_left hd_right 0, hp11_z]
      have hE1_z : E1 z = 0 := by simp [E1, hz0]
      simp [hE1_z]
    have hp_term2 : pderiv4 0 (fun w => (w 0 : ℝ) * Φ w) z = 0 := by
      rw [(pderiv4_of_u_mul hU_open hΦ_cd z hz_U hz0).2 0]
      simp [hΦ_z]
    have hp010 : pderiv4 0 (fun w => christoffel4 h₁ w 0 1 0 - christoffel4 h₂ w 0 1 0) z = 0 := by
      rw [pderiv4_eq_of_eventuallyEq hΓ010_ev 0]
      have hd1 : DifferentiableAt ℝ (fun w => (1 / 2 : ℝ) * (E1 w * (h₂ w)⁻¹ 0 1) *
          pderiv4 0 (fun u => h₂ u 1 1) w) z :=
        ((((hE1_cd.contDiffAt (hU_open.mem_nhds hz_U)).differentiableAt one_ne_zero).fun_mul
          ((hinv2_cd.contDiffAt (hU_open.mem_nhds hz_U)).differentiableAt one_ne_zero)).const_mul _).fun_mul
          ((hp11_cd.contDiffAt (hU_open.mem_nhds hz_U)).differentiableAt one_ne_zero)
      have hd2 : DifferentiableAt ℝ (fun w => (w 0 : ℝ) * Φ w) z :=
        (coordCLM4 0).differentiableAt.fun_mul
          ((hΦ_cd.contDiffAt (hU_open.mem_nhds hz_U)).differentiableAt one_ne_zero)
      rw [pderiv4_add hd1 hd2 0, hp_term1, hp_term2, add_zero]
    have hΔ_c : ∀ c : Fin 4, c ≠ 0 → pderiv4 c (fun w => ΔΓ0 w c 1 0) z = 0 := by
      intro c hc
      have hfn : (fun w => ΔΓ0 w c 1 0) = fun _ => 0 := by ext w; simp [ΔΓ0, hc]
      rw [hfn, pderiv4_const]
    have hΔ_tr0 : pderiv4 1 (fun w => ΔΓ0 w 0 0 0) z = 2 * pderiv4 1 J.w1 z := by
      have hfn : (fun w => ΔΓ0 w 0 0 0) = fun w => 2 * J.w1 w := by ext w; simp [ΔΓ0]
      rw [hfn, pderiv4_const_mul hw1_diff_z 2 1]
    have hΔ_tr_ne : ∀ σ : Fin 4, σ ≠ 0 → pderiv4 1 (fun w => ΔΓ0 w σ σ 0) z = 0 := by
      intro σ hσ
      have hfn : (fun w => ΔΓ0 w σ σ 0) = fun _ => 0 := by ext w; simp [ΔΓ0, hσ]
      rw [hfn, pderiv4_const]
    have hsym_Γ2 : christoffel4 h₂ z 0 1 0 = christoffel4 h₂ z 0 0 1 := by
      have h10_01 : (fun u => h₂ u 1 0) = fun u => h₂ u 0 1 := by
        ext u; simp [h₂, jetDoubleNullMetric4, doubleNullMetric4]
      unfold christoffel4
      congr 1
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [h10_01]; ring
    rw [hp010, hΔ_c 1 (by decide), hΔ_c 2 (by decide), hΔ_c 3 (by decide),
      Fin.sum_univ_four, hΔ_tr0,
      hΔ_tr_ne 1 (by decide), hΔ_tr_ne 2 (by decide), hΔ_tr_ne 3 (by decide)]
    simp only [Fin.sum_univ_four, ΔΓ0, Fin.isValue, Fin.reduceEq,
      and_self, and_false, false_and, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, hsym_Γ2]
    ring

/-! #### Chain Step C2 (`J.toStage6` vs `J.toStage5` for `∂_u ricci4`, solving Stage 6 `w2`) -/

lemma pderiv4_zero_jet_one_one {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 1 v_lo v_hi J)
    {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) (hz0 : z 0 = 0) :
    pderiv4 0 (fun u => jetDoubleNullMetric4 J u 1 1) z = 0 := by
  have hpz : projH4 z = z := projH4_eq_self hz0
  have hd : DifferentiableAt ℝ (fun u => jetDoubleNullMetric4 J u 1 1) z :=
    ((contDiffOn_jetDoubleNullMetric4 hJ 1 1).contDiffAt
      ((isOpen_cylH4 v_lo v_hi).mem_nhds hz)).differentiableAt one_ne_zero
  let q : ℝ → ℝ := fun t =>
    let γ22 := J.g22 z + t * J.k22 z + (1 / 2 : ℝ) * t ^ 2 * J.h22 z +
      (1 / 12 : ℝ) * t ^ 3 * J.tau3 z * J.g22 z
    let γ23 := J.g23 z + t * J.k23 z + (1 / 2 : ℝ) * t ^ 2 * J.h23 z +
      (1 / 12 : ℝ) * t ^ 3 * J.tau3 z * J.g23 z
    let γ33 := J.g33 z + t * J.k33 z + (1 / 2 : ℝ) * t ^ 2 * J.h33 z +
      (1 / 12 : ℝ) * t ^ 3 * J.tau3 z * J.g33 z
    let b2 := J.b12 z + (1 / 2 : ℝ) * t * J.b22 z + (1 / 6 : ℝ) * t ^ 2 * J.b32 z
    let b3 := J.b13 z + (1 / 2 : ℝ) * t * J.b23 z + (1 / 6 : ℝ) * t ^ 2 * J.b33 z
    γ22 * b2 ^ 2 + 2 * γ23 * b2 * b3 + γ33 * b3 ^ 2
  have hline : (fun t : ℝ => jetDoubleNullMetric4 J (z + t • basisVec4 0) 1 1) =
      fun t : ℝ => t ^ 2 * q t := by
    ext t
    simp [q, jetDoubleNullMetric4, doubleNullMetric4, jetBeta2, jetBeta3,
      jetGamma22, jetGamma23, jetGamma33, projH4_add_smul_basis0, hpz, basisVec4_apply, hz0]
    ring
  have hq_diff : DifferentiableAt ℝ q 0 := by
    dsimp only [q]; fun_prop
  have ht2 : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
    simpa using hasDerivAt_pow 2 (0 : ℝ)
  have hderiv : HasDerivAt (fun t : ℝ => jetDoubleNullMetric4 J (z + t • basisVec4 0) 1 1) 0 0 := by
    rw [hline]
    convert ht2.mul hq_diff.hasDerivAt using 1; simp
  exact pderiv4_eq_of_hasDerivAt hd hderiv
private lemma stage6_exp_aux {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 3 v_lo v_hi J) (c : ℝ) :
    let Ec : Vec4 → ℝ := fun w => Real.exp (c * (w 0 : ℝ) ^ 2 * J.w2 (projH4 w)) - 1
    ContDiffOn ℝ 3 Ec (cylH4 v_lo v_hi) ∧
    (∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 →
      Ec w = 0 ∧ (∀ a : Fin 4, pderiv4 a Ec w = 0) ∧
      pderiv4 0 (pderiv4 0 Ec) w = 2 * c * J.w2 w) := by
  have hopen_cyl := isOpen_cylH4 v_lo v_hi
  intro Ec
  have hu := contDiffOn_coord4 (n := (3 : WithTop ℕ∞)) 0 (cylH4 v_lo v_hi)
  have hEc_cd : ContDiffOn ℝ 3 Ec (cylH4 v_lo v_hi) :=
    ((((contDiffOn_const.mul (hu.pow 2)).mul (contDiffOn_comp_projH4 hJ.hw2)).exp).sub
      contDiffOn_const)
  refine ⟨hEc_cd, ?_⟩
  intro w hw hw0
  have hEc0 : ∀ u ∈ cylH4 v_lo v_hi, u 0 = 0 → Ec u = 0 := fun u _ hu0 => by simp [Ec, hu0]
  have hp0_all : ∀ u ∈ cylH4 v_lo v_hi,
      pderiv4 0 Ec u = (u 0 : ℝ) * (2 * c * J.w2 (projH4 u) *
        Real.exp (c * (u 0 : ℝ) ^ 2 * J.w2 (projH4 u))) := by
    intro u hu_c
    refine pderiv4_eq_of_hasDerivAt
      ((hEc_cd.contDiffAt (hopen_cyl.mem_nhds hu_c)).differentiableAt (by norm_num)) ?_
    have hline : (fun t : ℝ => Ec (u + t • basisVec4 0)) =
        fun t : ℝ => Real.exp (c * (u 0 + t) ^ 2 * J.w2 (projH4 u)) - 1 := by
      ext t; simp [Ec, projH4_add_smul_basis0, basisVec4_apply]
    rw [hline]
    have h1 : HasDerivAt (fun t : ℝ => u 0 + t) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add (u 0)
    have h2 : HasDerivAt (fun t : ℝ => c * (u 0 + t) ^ 2 * J.w2 (projH4 u))
        (c * (2 * (u 0 + 0) ^ (2 - 1) * 1) * J.w2 (projH4 u)) 0 :=
      ((h1.pow 2).const_mul c).mul_const (J.w2 (projH4 u))
    convert h2.exp.sub_const 1 using 1
    simp; ring
  have hg_cd : ContDiffOn ℝ 2 (fun u => 2 * c * J.w2 (projH4 u) *
      Real.exp (c * (u 0 : ℝ) ^ 2 * J.w2 (projH4 u))) (cylH4 v_lo v_hi) := by
    have hu2 := contDiffOn_coord4 (n := (2 : WithTop ℕ∞)) 0 (cylH4 v_lo v_hi)
    have hw2_2 : ContDiffOn ℝ 2 (fun u => J.w2 (projH4 u)) (cylH4 v_lo v_hi) :=
      (contDiffOn_comp_projH4 hJ.hw2).of_le (by norm_num)
    exact (contDiffOn_const.mul hw2_2).mul
      (((contDiffOn_const.mul (hu2.pow 2)).mul hw2_2).exp)
  have hp1 : ∀ a : Fin 4, pderiv4 a Ec w = 0 := by
    intro a
    by_cases ha : a = 0
    · subst ha; rw [hp0_all w hw, hw0]; ring
    · have heq := pderiv4_eq_on_H_of_eq_on_H hopen_cyl hEc0 hw hw0
        ((hEc_cd.contDiffAt (hopen_cyl.mem_nhds hw)).differentiableAt (by norm_num))
        (differentiableAt_const 0) ha
      rwa [pderiv4_const] at heq
  have hp2 : pderiv4 0 (pderiv4 0 Ec) w = 2 * c * J.w2 w := by
    have hev : pderiv4 0 Ec =ᶠ[𝓝 w] fun u => (u 0 : ℝ) * (2 * c * J.w2 (projH4 u) *
        Real.exp (c * (u 0 : ℝ) ^ 2 * J.w2 (projH4 u))) := by
      filter_upwards [hopen_cyl.mem_nhds hw] with u hu_c using hp0_all u hu_c
    rw [pderiv4_eq_of_eventuallyEq hev 0,
      (pderiv4_of_u_mul hopen_cyl (hg_cd.of_le (by norm_num)) w hw hw0).2 0]
    simp [hw0, projH4_eq_self hw0]
  exact ⟨hEc0 w hw hw0, hp1, hp2⟩

private lemma dGamma_jet_toStage6_sub_toStage5 {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 3 v_lo v_hi J)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2) :
    let U := jetDoubleNullDomain4 v_lo v_hi J.toStage6 ∩ jetDoubleNullDomain4 v_lo v_hi J.toStage5
    let h₁ := jetDoubleNullMetric4 J.toStage6
    let h₂ := jetDoubleNullMetric4 J.toStage5
    let Em : Vec4 → ℝ := fun u => Real.exp ((-1 : ℝ) * (u 0 : ℝ) ^ 2 * J.w2 (projH4 u)) - 1
    (∀ {p q : Fin 4}, ¬((p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0)) →
      (fun u => h₁ u p q) = fun u => h₂ u p q) ∧
    (∀ w ∈ U, w 0 = 0 → ∀ σ a b : Fin 4,
      christoffel4 h₁ w σ a b = christoffel4 h₂ w σ a b ∧
      pderiv4 0 (fun u => christoffel4 h₁ u σ a b - christoffel4 h₂ u σ a b) w =
        if σ = 0 ∧ a = 0 ∧ b = 0 then 2 * J.w2 w else 0) ∧
    (∀ w ∈ U, ∀ ρ : Fin 4, (h₁ w)⁻¹ 0 ρ = (Em w + 1) * (h₂ w)⁻¹ 0 ρ) := by
  intro U h₁ h₂ Em
  have hU_open : IsOpen U :=
    (isOpen_jetDoubleNullDomain4 hJ.toStage6).inter (isOpen_jetDoubleNullDomain4 hJ.toStage5)
  have hU_sub : U ⊆ cylH4 v_lo v_hi := fun _ hw => hw.1.1
  have hc₁_2 : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => h₁ w p q) U :=
    fun p q => ((contDiffOn_jetDoubleNullMetric4 hJ.toStage6 p q).mono hU_sub).of_le (by norm_num)
  have hc₂_2 : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => h₂ w p q) U :=
    fun p q => ((contDiffOn_jetDoubleNullMetric4 hJ.toStage5 p q).mono hU_sub).of_le (by norm_num)
  have hdet₁ : ∀ w ∈ U, (h₁ w).det ≠ 0 :=
    fun w hw => det_jetDoubleNullMetric4_ne_zero (J := J.toStage6) hΩ₀_pos hw.1
  have hdet₂ : ∀ w ∈ U, (h₂ w).det ≠ 0 :=
    fun w hw => det_jetDoubleNullMetric4_ne_zero (J := J.toStage5) hΩ₀_pos hw.2
  have hopen_cyl := isOpen_cylH4 v_lo v_hi
  have hentry_other : ∀ {p q : Fin 4}, ¬((p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0)) →
      (fun u => h₁ u p q) = fun u => h₂ u p q := by
    intro p q hpq
    ext u
    fin_cases p <;> fin_cases q <;>
      (try exact False.elim (hpq (by decide))) <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h₁, h₂, jetDoubleNullMetric4,
        doubleNullMetric4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Fin.isValue, jetBeta2, jetBeta3, jetGamma22, jetGamma23, jetGamma33,
        DoubleNullJetData4.toStage6, DoubleNullJetData4.toStage5, DoubleNullJetData4.toStage4,
        DoubleNullJetData4.toStage3, DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1,
        DoubleNullJetData4.toStage0]
  let Ep : Vec4 → ℝ := fun u => Real.exp (1 * (u 0 : ℝ) ^ 2 * J.w2 (projH4 u)) - 1
  obtain ⟨hEp_cd, hEp_H⟩ := stage6_exp_aux hJ 1
  change ContDiffOn ℝ 3 Ep (cylH4 v_lo v_hi) at hEp_cd
  change ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 →
    Ep w = 0 ∧ (∀ a : Fin 4, pderiv4 a Ep w = 0) ∧
    pderiv4 0 (pderiv4 0 Ep) w = 2 * (1 : ℝ) * J.w2 w at hEp_H
  have h01_scale : ∀ u : Vec4, h₁ u 0 1 = (Ep u + 1) * h₂ u 0 1 ∧
      h₁ u 1 0 = (Ep u + 1) * h₂ u 1 0 := by
    intro u
    have hsq_exp : ∀ A : ℝ, (Real.exp A) ^ 2 = Real.exp (2 * A) := fun A => by
      rw [sq, ← Real.exp_add]; ring_nf
    have hexp_split : Real.exp (2 * ((u 0 : ℝ) * J.w1 (projH4 u) +
          1 / 2 * (u 0 : ℝ) ^ 2 * J.w2 (projH4 u))) =
        Real.exp (1 * (u 0 : ℝ) ^ 2 * J.w2 (projH4 u)) *
          Real.exp (2 * ((u 0 : ℝ) * J.w1 (projH4 u))) := by
      rw [← Real.exp_add]; congr 1; ring
    constructor <;>
    · simp only [h₁, h₂, Ep, jetDoubleNullMetric4, DoubleNullJetData4.toStage6,
        DoubleNullJetData4.toStage5, DoubleNullJetData4.toStage4, DoubleNullJetData4.toStage3,
        DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0,
        doubleNullMetric4, jetOmega4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue, mul_pow, hsq_exp, mul_zero, add_zero]
      rw [hexp_split]; ring
  have h0_eq : ∀ w ∈ U, w 0 = 0 → h₁ w = h₂ w := by
    intro w _ hw0
    dsimp only [h₁, h₂]
    rw [jetDoubleNullMetric4_at_zero J.toStage6 hw0, jetDoubleNullMetric4_at_zero J.toStage5 hw0]
    rfl
  have h1_eq : ∀ w ∈ U, w 0 = 0 → ∀ a p q : Fin 4,
      pderiv4 a (fun u => h₁ u p q) w = pderiv4 a (fun u => h₂ u p q) w := by
    intro w hw hw0 a p q
    by_cases hpq : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0)
    · have hw_c := hU_sub hw
      have hd1 : DifferentiableAt ℝ (fun u => h₁ u p q) w :=
        ((hc₁_2 p q).contDiffAt (hU_open.mem_nhds hw)).differentiableAt (by norm_num)
      have hd2 : DifferentiableAt ℝ (fun u => h₂ u p q) w :=
        ((hc₂_2 p q).contDiffAt (hU_open.mem_nhds hw)).differentiableAt (by norm_num)
      suffices hsub : pderiv4 a (fun u => h₁ u p q - h₂ u p q) w = 0 by
        rw [pderiv4_sub hd1 hd2 a] at hsub; linarith
      have hfn : (fun u => h₁ u p q - h₂ u p q) = fun u => Ep u * h₂ u p q := by
        ext u
        rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [(h01_scale u).1]; ring
        · rw [(h01_scale u).2]; ring
      rw [hfn, pderiv4_mul
        ((hEp_cd.contDiffAt (hopen_cyl.mem_nhds hw_c)).differentiableAt (by norm_num)) hd2 a,
        (hEp_H w hw_c hw0).1, (hEp_H w hw_c hw0).2.1 a]
      ring
    · rw [hentry_other hpq]
  have hΓ_DΓ : ∀ w ∈ U, w 0 = 0 → ∀ σ a b : Fin 4,
      christoffel4 h₁ w σ a b = christoffel4 h₂ w σ a b ∧
      pderiv4 0 (fun u => christoffel4 h₁ u σ a b - christoffel4 h₂ u σ a b) w =
        if σ = 0 ∧ a = 0 ∧ b = 0 then 2 * J.w2 w else 0 := by
    intro w hw hw0 σ a b
    have hw_c := hU_sub hw
    obtain ⟨hΓe, hdΓe⟩ := pderiv4_zero_christoffel4_sub_on_H_of_jet1_eq hU_open hc₁_2 hc₂_2
      hdet₁ hdet₂ h0_eq h1_eq hw hw0 σ a b
    refine ⟨hΓe, ?_⟩
    dsimp only at hdΓe
    have hd2_01 : pderiv4 0 (pderiv4 0 (fun u => h₁ u 0 1 - h₂ u 0 1)) w =
        -4 * (J.Ω₀ w) ^ 2 * J.w2 w := by
      have hfn : (fun u => h₁ u 0 1 - h₂ u 0 1) = fun u => Ep u * h₂ u 0 1 := by
        ext u; rw [(h01_scale u).1]; ring
      have hev : pderiv4 0 (fun u => Ep u * h₂ u 0 1) =ᶠ[𝓝 w]
          fun u => pderiv4 0 Ep u * h₂ u 0 1 + Ep u * pderiv4 0 (fun y => h₂ y 0 1) u := by
        filter_upwards [hU_open.mem_nhds hw] with u hu
        exact pderiv4_mul
          ((hEp_cd.contDiffAt (hopen_cyl.mem_nhds (hU_sub hu))).differentiableAt (by norm_num))
          (((hc₂_2 0 1).contDiffAt (hU_open.mem_nhds hu)).differentiableAt (by norm_num)) 0
      have hEp_at := hEp_cd.contDiffAt (hopen_cyl.mem_nhds hw_c)
      have hh2_at := (hc₂_2 0 1).contDiffAt (hU_open.mem_nhds hw)
      have hdEp : DifferentiableAt ℝ Ep w := hEp_at.differentiableAt (by norm_num)
      have hdh2 : DifferentiableAt ℝ (fun u => h₂ u 0 1) w := hh2_at.differentiableAt (by norm_num)
      have hdpEp : DifferentiableAt ℝ (pderiv4 0 Ep) w :=
        (contDiffAt_pderiv4 (n := 1) 0 hEp_at (by norm_num)).differentiableAt one_ne_zero
      have hdph2 : DifferentiableAt ℝ (pderiv4 0 (fun u => h₂ u 0 1)) w :=
        (contDiffAt_pderiv4 (n := 1) 0 hh2_at (by norm_num)).differentiableAt one_ne_zero
      rw [hfn, pderiv4_eq_of_eventuallyEq hev 0,
        pderiv4_add (hdpEp.fun_mul hdh2) (hdEp.fun_mul hdph2) 0,
        pderiv4_mul hdpEp hdh2 0, pderiv4_mul hdEp hdph2 0,
        (hEp_H w hw_c hw0).1, (hEp_H w hw_c hw0).2.1 0, (hEp_H w hw_c hw0).2.2]
      have hh2_w : h₂ w 0 1 = -2 * (J.Ω₀ w) ^ 2 := by
        dsimp only [h₂]
        rw [jetDoubleNullMetric4_at_zero J.toStage5 hw0]
        simp [doubleNullMetric4, DoubleNullJetData4.toStage5, DoubleNullJetData4.toStage4,
          DoubleNullJetData4.toStage3, DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1,
          DoubleNullJetData4.toStage0]
      rw [hh2_w]; ring
    have hd2_10 : pderiv4 0 (pderiv4 0 (fun u => h₁ u 1 0 - h₂ u 1 0)) w =
        -4 * (J.Ω₀ w) ^ 2 * J.w2 w := by
      have hfn : (fun u => h₁ u 1 0 - h₂ u 1 0) = fun u => h₁ u 0 1 - h₂ u 0 1 := by
        ext u; simp [h₁, h₂, jetDoubleNullMetric4, doubleNullMetric4]
      rw [hfn, hd2_01]
    have hd2_all : ∀ p q : Fin 4,
        pderiv4 0 (pderiv4 0 (fun u => h₁ u p q - h₂ u p q)) w =
          if (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) then -4 * (J.Ω₀ w) ^ 2 * J.w2 w else 0 := by
      intro p q
      by_cases hpq : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0)
      · rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [hd2_01]
        · simp [hd2_10]
      · simp only [hpq, ↓reduceIte]
        have hfn : (fun u => h₁ u p q - h₂ u p q) = fun _ => 0 := by
          ext u; simp [congr_fun (hentry_other hpq) u]
        rw [hfn, show pderiv4 0 (fun _ : Vec4 => (0 : ℝ)) = fun _ => 0 from by
          ext u; exact pderiv4_const 0 0 u, pderiv4_const]
    have hinv_w : (h₂ w)⁻¹ =
        doubleNullInvMat4 J.Ω₀ (fun _ => 0) (fun _ => 0) J.g22 J.g23 J.g33 w := by
      dsimp only [h₂]
      rw [jetDoubleNullMetric4_at_zero J.toStage5 hw0]
      dsimp only [DoubleNullJetData4.toStage5, DoubleNullJetData4.toStage4,
        DoubleNullJetData4.toStage3, DoubleNullJetData4.toStage2,
        DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0]
      exact inv_doubleNullMetric4 (ne_of_gt (hΩ₀_pos w hw_c)) (ne_of_gt (hdet0_pos w hw_c))
    have hΩ_ne : J.Ω₀ w ≠ 0 := ne_of_gt (hΩ₀_pos w hw_c)
    rw [hdΓe, hinv_w]
    simp only [hd2_all]
    by_cases h000 : σ = 0 ∧ a = 0 ∧ b = 0
    · rcases h000 with ⟨rfl, rfl, rfl⟩
      simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq,
        and_self, and_false, false_and, or_false, false_or, ↓reduceIte,
        doubleNullInvMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      field_simp [hΩ_ne]; ring
    · simp only [h000, ↓reduceIte]
      fin_cases σ <;> fin_cases a <;> fin_cases b <;>
        (try exact False.elim (h000 ⟨rfl, rfl, rfl⟩)) <;>
        simp only [Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
          or_self, or_true, true_or, or_false, false_or, ↓reduceIte,
          doubleNullInvMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]
  have hinv_row0 : ∀ w ∈ U, ∀ ρ : Fin 4, (h₁ w)⁻¹ 0 ρ = (Em w + 1) * (h₂ w)⁻¹ 0 ρ := by
    intro w hw ρ
    have hp := projH4_mem_cylH4.mpr (hU_sub hw)
    have hΩ1 : jetOmega4 J.toStage6 w ≠ 0 := ne_of_gt (mul_pos (hΩ₀_pos _ hp) (Real.exp_pos _))
    have hΩ2 : jetOmega4 J.toStage5 w ≠ 0 := ne_of_gt (mul_pos (hΩ₀_pos _ hp) (Real.exp_pos _))
    have hsq_exp : ∀ A : ℝ, (Real.exp A) ^ 2 = Real.exp (2 * A) := fun A => by
      rw [sq, ← Real.exp_add]; ring_nf
    have hinv1 := inv_doubleNullMetric4 (Ω := jetOmega4 J.toStage6) (β2 := jetBeta2 J.toStage6)
      (β3 := jetBeta3 J.toStage6) (γ22 := jetGamma22 J.toStage6) (γ23 := jetGamma23 J.toStage6)
      (γ33 := jetGamma33 J.toStage6) (z := w) hΩ1 (ne_of_gt hw.1.2.2)
    have hinv2 := inv_doubleNullMetric4 (Ω := jetOmega4 J.toStage5) (β2 := jetBeta2 J.toStage5)
      (β3 := jetBeta3 J.toStage5) (γ22 := jetGamma22 J.toStage5) (γ23 := jetGamma23 J.toStage5)
      (γ33 := jetGamma33 J.toStage5) (z := w) hΩ2 (ne_of_gt hw.2.2.2)
    change (h₁ w)⁻¹ = _ at hinv1
    change (h₂ w)⁻¹ = _ at hinv2
    rw [hinv1, hinv2]
    have hΩ0_ne : (J.Ω₀ (projH4 w)) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (hΩ₀_pos _ hp))
    have hexp1_ne : Real.exp (2 * ((w 0 : ℝ) * J.w1 (projH4 w))) ≠ 0 := Real.exp_ne_zero _
    have hexp2_ne : Real.exp ((w 0 : ℝ) ^ 2 * J.w2 (projH4 w)) ≠ 0 := Real.exp_ne_zero _
    have hexp_split : Real.exp (2 * ((w 0 : ℝ) * J.w1 (projH4 w) +
          1 / 2 * (w 0 : ℝ) ^ 2 * J.w2 (projH4 w))) =
        Real.exp ((w 0 : ℝ) ^ 2 * J.w2 (projH4 w)) *
          Real.exp (2 * ((w 0 : ℝ) * J.w1 (projH4 w))) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_neg : Real.exp ((-1 : ℝ) * (w 0 : ℝ) ^ 2 * J.w2 (projH4 w)) =
        (Real.exp ((w 0 : ℝ) ^ 2 * J.w2 (projH4 w)))⁻¹ := by
      rw [show (-1 : ℝ) * (w 0 : ℝ) ^ 2 * J.w2 (projH4 w) =
        -((w 0 : ℝ) ^ 2 * J.w2 (projH4 w)) by ring, Real.exp_neg]
    fin_cases ρ <;>
      simp only [Em, doubleNullInvMat4, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, jetOmega4, jetBeta2, jetBeta3,
        DoubleNullJetData4.toStage6, DoubleNullJetData4.toStage5, DoubleNullJetData4.toStage4,
        DoubleNullJetData4.toStage3, DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1,
        DoubleNullJetData4.toStage0, mul_pow, hsq_exp, mul_zero, zero_mul, add_zero]
    all_goals
      rw [hexp_split, hexp_neg]
      field_simp [hΩ0_ne, hexp1_ne, hexp2_ne]
      ring
  exact ⟨hentry_other, hΓ_DΓ, hinv_row0⟩

/-- **Chain Step C2 (`J.toStage6` vs `J.toStage5` for `∂_u ricci4` along `{u = 0}`)**:
Introducing `w2` (`Ω ↦ Ω exp((1/2) u² w2)`) leaves `∂_u Ric_{μ ν}` unchanged (`0`) for all
`μ ≠ 0, ν ≠ 0`, and shifts `∂_u Ric_{0 1}` by `-2 * pderiv4 1 J.w2 z`. -/
theorem pderiv4_zero_ricci4_jet_toStage6_sub_toStage5 {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 3 v_lo v_hi J)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2)
    {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) (hz0 : z 0 = 0) :
    (∀ {μ ν : Fin 4}, μ ≠ 0 → ν ≠ 0 →
      pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J.toStage6) w μ ν) z -
        pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J.toStage5) w μ ν) z = 0) ∧
    pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J.toStage6) w 0 1) z -
      pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J.toStage5) w 0 1) z =
      -2 * pderiv4 1 J.w2 z := by
  let U := jetDoubleNullDomain4 v_lo v_hi J.toStage6 ∩ jetDoubleNullDomain4 v_lo v_hi J.toStage5
  have hU_open : IsOpen U :=
    (isOpen_jetDoubleNullDomain4 hJ.toStage6).inter (isOpen_jetDoubleNullDomain4 hJ.toStage5)
  have hz_U : z ∈ U :=
    ⟨mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_pos z hz) (hdet0_pos z hz),
     mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_pos z hz) (hdet0_pos z hz)⟩
  have hU_sub : U ⊆ cylH4 v_lo v_hi := fun _ hw => hw.1.1
  let h₁ := jetDoubleNullMetric4 J.toStage6
  let h₂ := jetDoubleNullMetric4 J.toStage5
  have hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun w => h₁ w p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage6 p q).mono hU_sub
  have hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun w => h₂ w p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage5 p q).mono hU_sub
  have hc₂_2 : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => h₂ w p q) U :=
    fun p q => (hc₂ p q).of_le (by norm_num)
  have hdet₁ : ∀ w ∈ U, (h₁ w).det ≠ 0 :=
    fun w hw => det_jetDoubleNullMetric4_ne_zero (J := J.toStage6) hΩ₀_pos hw.1
  have hdet₂ : ∀ w ∈ U, (h₂ w).det ≠ 0 :=
    fun w hw => det_jetDoubleNullMetric4_ne_zero (J := J.toStage5) hΩ₀_pos hw.2
  have hopen_cyl := isOpen_cylH4 v_lo v_hi
  let Ep : Vec4 → ℝ := fun u => Real.exp (1 * (u 0 : ℝ) ^ 2 * J.w2 (projH4 u)) - 1
  let Em : Vec4 → ℝ := fun u => Real.exp ((-1 : ℝ) * (u 0 : ℝ) ^ 2 * J.w2 (projH4 u)) - 1
  obtain ⟨hEp_cd, _⟩ := stage6_exp_aux hJ 1
  change ContDiffOn ℝ 3 Ep (cylH4 v_lo v_hi) at hEp_cd
  obtain ⟨hEm_cd, hEm_H⟩ := stage6_exp_aux hJ (-1)
  change ContDiffOn ℝ 3 Em (cylH4 v_lo v_hi) at hEm_cd
  change ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 →
    Em w = 0 ∧ (∀ a : Fin 4, pderiv4 a Em w = 0) ∧
    pderiv4 0 (pderiv4 0 Em) w = 2 * (-1 : ℝ) * J.w2 w at hEm_H
  have h01_scale : ∀ u : Vec4, h₁ u 0 1 = (Ep u + 1) * h₂ u 0 1 ∧
      h₁ u 1 0 = (Ep u + 1) * h₂ u 1 0 := by
    intro u
    have hsq_exp : ∀ A : ℝ, (Real.exp A) ^ 2 = Real.exp (2 * A) := fun A => by
      rw [sq, ← Real.exp_add]; ring_nf
    have hexp_split : Real.exp (2 * ((u 0 : ℝ) * J.w1 (projH4 u) +
          1 / 2 * (u 0 : ℝ) ^ 2 * J.w2 (projH4 u))) =
        Real.exp (1 * (u 0 : ℝ) ^ 2 * J.w2 (projH4 u)) *
          Real.exp (2 * ((u 0 : ℝ) * J.w1 (projH4 u))) := by
      rw [← Real.exp_add]; congr 1; ring
    constructor <;>
    · simp only [h₁, h₂, Ep, jetDoubleNullMetric4, DoubleNullJetData4.toStage6,
        DoubleNullJetData4.toStage5, DoubleNullJetData4.toStage4, DoubleNullJetData4.toStage3,
        DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0,
        doubleNullMetric4, jetOmega4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue, mul_pow, hsq_exp, mul_zero, add_zero]
      rw [hexp_split]; ring
  let DΓ0 : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun w σ a b =>
    if σ = 0 ∧ a = 0 ∧ b = 0 then 2 * J.w2 w else 0
  obtain ⟨hentry_other, hΓ_DΓ, hinv_row0⟩ := dGamma_jet_toStage6_sub_toStage5 hJ hΩ₀_pos hdet0_pos
  change ∀ {p q : Fin 4}, ¬((p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0)) →
    (fun u => h₁ u p q) = fun u => h₂ u p q at hentry_other
  change ∀ w ∈ U, ∀ ρ : Fin 4, (h₁ w)⁻¹ 0 ρ = (Em w + 1) * (h₂ w)⁻¹ 0 ρ at hinv_row0
  have hw2_diff_z : DifferentiableAt ℝ J.w2 z :=
    (hJ.hw2.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hDΓ_diff : ∀ σ a b : Fin 4, DifferentiableAt ℝ (fun w => DΓ0 w σ a b) z := by
    intro σ a b
    dsimp only [DΓ0]
    by_cases h0 : σ = 0 ∧ a = 0 ∧ b = 0
    · simp only [h0, ↓reduceIte]; exact hw2_diff_z.const_mul 2
    · simp only [h0, ↓reduceIte]; exact differentiableAt_const 0
  refine ⟨?_, ?_⟩
  · intro μ ν hμ hν
    rw [pderiv4_zero_ricci4_sub_of_dGamma_on_H hU_open hc₁ hc₂ hdet₁ hdet₂
      (fun w hw hw0 σ a b => (hΓ_DΓ w hw hw0 σ a b).1)
      (fun w hw hw0 σ a b => (hΓ_DΓ w hw hw0 σ a b).2) hz_U hz0 hDΓ_diff μ hν]
    have hentry_eq : ∀ {a b : Fin 4}, a ≠ 0 → b ≠ 0 → (fun u => h₁ u a b) = fun u => h₂ u a b := by
      intro a b ha hb
      apply hentry_other
      rintro (⟨rfl, _⟩ | ⟨_, rfl⟩) <;> contradiction
    have hΓ0_ev : (fun w => christoffel4 h₁ w 0 ν μ - christoffel4 h₂ w 0 ν μ) =ᶠ[𝓝 z]
        fun w => Em w * christoffel4 h₂ w 0 ν μ := by
      filter_upwards [hU_open.mem_nhds hz_U] with w hw
      have hp := projH4_mem_cylH4.mpr (hU_sub hw)
      have hΩ2 : jetOmega4 J.toStage5 w ≠ 0 := ne_of_gt (mul_pos (hΩ₀_pos _ hp) (Real.exp_pos _))
      have hinv2 := inv_doubleNullMetric4 (Ω := jetOmega4 J.toStage5) (β2 := jetBeta2 J.toStage5)
        (β3 := jetBeta3 J.toStage5) (γ22 := jetGamma22 J.toStage5) (γ23 := jetGamma23 J.toStage5)
        (γ33 := jetGamma33 J.toStage5) (z := w) hΩ2 (ne_of_gt hw.2.2.2)
      change (h₂ w)⁻¹ = _ at hinv2
      have h20 : (h₂ w)⁻¹ 0 0 = 0 := by rw [hinv2]; simp [doubleNullInvMat4]
      have h10 : (h₁ w)⁻¹ 0 0 = 0 := by rw [hinv_row0 w hw 0, h20, mul_zero]
      unfold christoffel4
      simp only [Fin.sum_univ_four, h10, h20, zero_mul, zero_add,
        hinv_row0 w hw 1, hinv_row0 w hw 2, hinv_row0 w hw 3,
        hentry_eq hμ (by decide : (1 : Fin 4) ≠ 0),
        hentry_eq hν (by decide : (1 : Fin 4) ≠ 0),
        hentry_eq hμ (by decide : (2 : Fin 4) ≠ 0),
        hentry_eq hν (by decide : (2 : Fin 4) ≠ 0),
        hentry_eq hμ (by decide : (3 : Fin 4) ≠ 0),
        hentry_eq hν (by decide : (3 : Fin 4) ≠ 0),
        hentry_eq hν hμ]
      ring
    have hΓ2_cd : ContDiffOn ℝ 2 (fun w => christoffel4 h₂ w 0 ν μ) U :=
      contDiffOn_christoffel4_nat 2 hU_open hc₂ hdet₂ 0 ν μ
    have hp2_Γ : pderiv4 0 (pderiv4 0 (fun w => christoffel4 h₁ w 0 ν μ - christoffel4 h₂ w 0 ν μ)) z =
        -2 * J.w2 z * christoffel4 h₂ z 0 ν μ := by
      obtain ⟨V, hVeq, hVo, hzV⟩ := eventually_nhds_iff.mp hΓ0_ev
      have hev1 : pderiv4 0 (fun w => christoffel4 h₁ w 0 ν μ - christoffel4 h₂ w 0 ν μ) =ᶠ[𝓝 z]
          fun w => pderiv4 0 Em w * christoffel4 h₂ w 0 ν μ +
            Em w * pderiv4 0 (fun u => christoffel4 h₂ u 0 ν μ) w := by
        filter_upwards [(hVo.inter hU_open).mem_nhds ⟨hzV, hz_U⟩] with w hw
        rw [pderiv4_eq_of_eventuallyEq (Filter.eventually_of_mem (hVo.mem_nhds hw.1) hVeq) 0]
        exact pderiv4_mul
          ((hEm_cd.contDiffAt (hopen_cyl.mem_nhds (hU_sub hw.2))).differentiableAt (by norm_num))
          ((hΓ2_cd.contDiffAt (hU_open.mem_nhds hw.2)).differentiableAt (by norm_num)) 0
      have hEm_at := hEm_cd.contDiffAt (hopen_cyl.mem_nhds hz)
      have hΓ2_at := hΓ2_cd.contDiffAt (hU_open.mem_nhds hz_U)
      have hdEm : DifferentiableAt ℝ Em z := hEm_at.differentiableAt (by norm_num)
      have hdΓ2 : DifferentiableAt ℝ (fun w => christoffel4 h₂ w 0 ν μ) z :=
        hΓ2_at.differentiableAt (by norm_num)
      have hdpEm : DifferentiableAt ℝ (pderiv4 0 Em) z :=
        (contDiffAt_pderiv4 (n := 1) 0 hEm_at (by norm_num)).differentiableAt one_ne_zero
      have hdpΓ2 : DifferentiableAt ℝ (pderiv4 0 (fun w => christoffel4 h₂ w 0 ν μ)) z :=
        (contDiffAt_pderiv4 (n := 1) 0 hΓ2_at (by norm_num)).differentiableAt one_ne_zero
      rw [pderiv4_eq_of_eventuallyEq hev1 0,
        pderiv4_add (hdpEm.fun_mul hdΓ2) (hdEm.fun_mul hdpΓ2) 0,
        pderiv4_mul hdpEm hdΓ2 0, pderiv4_mul hdEm hdpΓ2 0,
        (hEm_H z hz hz0).1, (hEm_H z hz hz0).2.1 0, (hEm_H z hz hz0).2.2]
      ring
    have hD_zero : ∀ c : Fin 4, c ≠ 0 → pderiv4 c (fun w => DΓ0 w c ν μ) z = 0 := by
      intro c hc
      have hfn : (fun w => DΓ0 w c ν μ) = fun _ => 0 := by ext w; simp [DΓ0, hc]
      rw [hfn, pderiv4_const]
    have hD_tr : ∀ σ : Fin 4, pderiv4 ν (fun w => DΓ0 w σ σ μ) z = 0 := by
      intro σ
      have hfn : (fun w => DΓ0 w σ σ μ) = fun _ => 0 := by ext w; simp [DΓ0, hμ]
      rw [hfn, pderiv4_const]
    rw [hp2_Γ, hD_zero 1 (by decide), hD_zero 2 (by decide), hD_zero 3 (by decide),
      Fin.sum_univ_four, hD_tr 0, hD_tr 1, hD_tr 2, hD_tr 3]
    simp only [Fin.sum_univ_four, DΓ0, Fin.isValue, Fin.reduceEq,
      hμ, hν, and_self, and_false, false_and, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero]
    ring
  · rw [pderiv4_zero_ricci4_sub_of_dGamma_on_H hU_open hc₁ hc₂ hdet₁ hdet₂
      (fun w hw hw0 σ a b => (hΓ_DΓ w hw hw0 σ a b).1)
      (fun w hw hw0 σ a b => (hΓ_DΓ w hw hw0 σ a b).2) hz_U hz0 hDΓ_diff
      0 (by decide : (1 : Fin 4) ≠ 0)]
    -- Decompose `christoffel4 h₁ w 0 1 0 - christoffel4 h₂ w 0 1 0` on `U` into two `O(u²) * O(u)` terms!
    let A_em : Vec4 → ℝ := Em
    let B_em : Vec4 → ℝ := fun w =>
      (1 / 2 : ℝ) * (h₂ w)⁻¹ 0 1 * pderiv4 0 (fun u => h₂ u 1 1) w +
      (1 / 2 : ℝ) * jetBeta2 J.toStage5 w * (h₂ w)⁻¹ 0 1 * pderiv4 0 (fun u => h₂ u 1 2) w +
      (1 / 2 : ℝ) * jetBeta3 J.toStage5 w * (h₂ w)⁻¹ 0 1 * pderiv4 0 (fun u => h₂ u 1 3) w
    let A_u2 : Vec4 → ℝ := fun w => (w 0 : ℝ) ^ 2
    let B_u1 : Vec4 → ℝ := fun w =>
      -(1 / 2 : ℝ) * (jetBeta2 J.toStage5 w * pderiv4 2 J.w2 (projH4 w) +
        jetBeta3 J.toStage5 w * pderiv4 3 J.w2 (projH4 w))
    have hΓ010_ev : (fun w => christoffel4 h₁ w 0 1 0 - christoffel4 h₂ w 0 1 0) =ᶠ[𝓝 z]
        fun w => A_em w * B_em w + A_u2 w * B_u1 w := by
      filter_upwards [hU_open.mem_nhds hz_U] with w hw
      have hp := projH4_mem_cylH4.mpr (hU_sub hw)
      have hΩ2 : jetOmega4 J.toStage5 w ≠ 0 := ne_of_gt (mul_pos (hΩ₀_pos _ hp) (Real.exp_pos _))
      have hinv2 := inv_doubleNullMetric4 (Ω := jetOmega4 J.toStage5) (β2 := jetBeta2 J.toStage5)
        (β3 := jetBeta3 J.toStage5) (γ22 := jetGamma22 J.toStage5) (γ23 := jetGamma23 J.toStage5)
        (γ33 := jetGamma33 J.toStage5) (z := w) hΩ2 (ne_of_gt hw.2.2.2)
      change (h₂ w)⁻¹ = _ at hinv2
      have h20 : (h₂ w)⁻¹ 0 0 = 0 := by rw [hinv2]; simp [doubleNullInvMat4]
      have h10 : (h₁ w)⁻¹ 0 0 = 0 := by rw [hinv_row0 w hw 0, h20, mul_zero]
      have h2A : (h₂ w)⁻¹ 0 2 = jetBeta2 J.toStage5 w * (h₂ w)⁻¹ 0 1 ∧
          (h₂ w)⁻¹ 0 3 = jetBeta3 J.toStage5 w * (h₂ w)⁻¹ 0 1 := by
        rw [hinv2]; simp [doubleNullInvMat4]; constructor <;> ring
      have h1A : (h₁ w)⁻¹ 0 2 = jetBeta2 J.toStage5 w * (h₁ w)⁻¹ 0 1 ∧
          (h₁ w)⁻¹ 0 3 = jetBeta3 J.toStage5 w * (h₁ w)⁻¹ 0 1 := by
        rw [hinv_row0 w hw 2, hinv_row0 w hw 3, hinv_row0 w hw 1, h2A.1, h2A.2]
        constructor <;> ring
      have h01_cancel : (h₂ w)⁻¹ 0 1 * h₂ w 1 0 = 1 := by
        rw [hinv2]
        have hΩ2_sq : (jetOmega4 J.toStage5 w) ^ 2 ≠ 0 := pow_ne_zero 2 hΩ2
        simp only [h₂, jetDoubleNullMetric4, doubleNullMetric4, doubleNullInvMat4,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
        field_simp [hΩ2_sq]
      have hexp_cancel : (Em w + 1) * (Ep w + 1) = 1 := by
        have hmul : Real.exp ((-1 : ℝ) * (w 0 : ℝ) ^ 2 * J.w2 (projH4 w)) *
            Real.exp (1 * (w 0 : ℝ) ^ 2 * J.w2 (projH4 w)) = 1 := by
          rw [← Real.exp_add]
          convert Real.exp_zero using 2
          ring
        dsimp only [Em, Ep]
        linear_combination hmul
      -- Compute `pderiv4 A (h₁ · 1 0) w` for `A ∈ {2, 3}`:
      have hpA_10 : ∀ {A : Fin 4}, A ≠ 0 →
          (h₁ w)⁻¹ 0 1 * pderiv4 A (fun u => h₁ u 1 0) w -
            (h₂ w)⁻¹ 0 1 * pderiv4 A (fun u => h₂ u 1 0) w =
          (w 0 : ℝ) ^ 2 * pderiv4 A J.w2 (projH4 w) := by
        intro A hA
        have hfn10 : (fun u => h₁ u 1 0) = fun u => (Ep u + 1) * h₂ u 1 0 := by
          ext u; exact (h01_scale u).2
        have hd_Ep1 : DifferentiableAt ℝ (fun u => Ep u + 1) w :=
          ((hEp_cd.contDiffAt (hopen_cyl.mem_nhds (hU_sub hw))).differentiableAt
            (by norm_num)).add_const 1
        have hd_h2 : DifferentiableAt ℝ (fun u => h₂ u 1 0) w :=
          ((hc₂ 1 0).contDiffAt (hU_open.mem_nhds hw)).differentiableAt (by norm_num)
        have hpA_Ep : pderiv4 A (fun u => Ep u + 1) w =
            (Ep w + 1) * ((w 0 : ℝ) ^ 2 * pderiv4 A J.w2 (projH4 w)) := by
          have hw2_d : DifferentiableAt ℝ J.w2 (projH4 w) :=
            (hJ.hw2.contDiffAt (hopen_cyl.mem_nhds hp)).differentiableAt (by norm_num)
          have hline : (fun t : ℝ => Ep (w + t • basisVec4 A) + 1) =
              fun t : ℝ => Real.exp ((w 0 : ℝ) ^ 2 * J.w2 (projH4 w + t • basisVec4 A)) := by
            ext t
            have hb0 : basisVec4 A 0 = 0 := by fin_cases A <;> (try contradiction) <;> simp [basisVec4_apply]
            have hpr : projH4 (w + t • basisVec4 A) = projH4 w + t • basisVec4 A := by
              change projH4CLM (w + t • basisVec4 A) = _
              rw [map_add, map_smul, projH4CLM_basisVec4_ne_zero hA]
              rfl
            simp [Ep, hb0, hpr]
          have hd_t : HasDerivAt (fun t : ℝ => J.w2 (projH4 w + t • basisVec4 A))
              (pderiv4 A J.w2 (projH4 w)) 0 := by
            have hsh := hasDerivAt_shift_basisVec4 (projH4 w) A 0
            have h0s : projH4 w + (0 : ℝ) • basisVec4 A = projH4 w := by simp
            have hf' : HasFDerivAt J.w2 (fderiv ℝ J.w2 (projH4 w))
                (projH4 w + (0 : ℝ) • basisVec4 A) := by
              rw [h0s]; exact hw2_d.hasFDerivAt
            exact hf'.comp_hasDerivAt 0 hsh
          have hd_exp : HasDerivAt (fun t : ℝ => Ep (w + t • basisVec4 A) + 1)
              ((Ep w + 1) * ((w 0 : ℝ) ^ 2 * pderiv4 A J.w2 (projH4 w))) 0 := by
            rw [hline]
            convert (hd_t.const_mul ((w 0 : ℝ) ^ 2)).exp using 1
            simp [Ep]
          exact pderiv4_eq_of_hasDerivAt hd_Ep1 hd_exp
        rw [hfn10, pderiv4_mul hd_Ep1 hd_h2 A, hpA_Ep, hinv_row0 w hw 1]
        calc
          (Em w + 1) * (h₂ w)⁻¹ 0 1 *
              ((Ep w + 1) * ((w 0 : ℝ) ^ 2 * pderiv4 A J.w2 (projH4 w)) * h₂ w 1 0 +
                (Ep w + 1) * pderiv4 A (fun u => h₂ u 1 0) w) -
              (h₂ w)⁻¹ 0 1 * pderiv4 A (fun u => h₂ u 1 0) w
            = ((Em w + 1) * (Ep w + 1)) * ((h₂ w)⁻¹ 0 1 * h₂ w 1 0) *
                ((w 0 : ℝ) ^ 2 * pderiv4 A J.w2 (projH4 w)) +
              (((Em w + 1) * (Ep w + 1)) - 1) * ((h₂ w)⁻¹ 0 1 * pderiv4 A (fun u => h₂ u 1 0) w) := by
              ring
          _ = (w 0 : ℝ) ^ 2 * pderiv4 A J.w2 (projH4 w) := by
              rw [hexp_cancel, h01_cancel]; ring
      have h0A_0 : ∀ (h : Sym2Field4), (∀ u, h u 0 2 = 0 ∧ h u 0 3 = 0 ∧ h u 0 1 = h u 1 0) →
          pderiv4 1 (fun u => h u 0 2) w = 0 ∧ pderiv4 1 (fun u => h u 0 3) w = 0 ∧
          pderiv4 1 (fun u => h u 0 1) w = pderiv4 1 (fun u => h u 1 0) w := by
        intro h hh
        have h2 : (fun u => h u 0 2) = fun _ => 0 := by ext u; exact (hh u).1
        have h3 : (fun u => h u 0 3) = fun _ => 0 := by ext u; exact (hh u).2.1
        have h01 : (fun u => h u 0 1) = fun u => h u 1 0 := by ext u; exact (hh u).2.2
        rw [h2, h3, h01]
        exact ⟨pderiv4_const 1 0 w, pderiv4_const 1 0 w, rfl⟩
      obtain ⟨h1_02, h1_03, h1_01⟩ := h0A_0 h₁ (fun u => by
        simp [h₁, jetDoubleNullMetric4, doubleNullMetric4])
      obtain ⟨h2_02, h2_03, h2_01⟩ := h0A_0 h₂ (fun u => by
        simp [h₂, jetDoubleNullMetric4, doubleNullMetric4])
      unfold christoffel4
      simp only [Fin.sum_univ_four, h10, h20, zero_mul, zero_add,
        h1_01, h2_01, h1_02, h2_02, h1_03, h2_03,
        @hentry_other 1 1 (by decide),
        @hentry_other 1 2 (by decide),
        @hentry_other 1 3 (by decide),
        h1A.1, h1A.2, h2A.1, h2A.2]
      have hp2 := hpA_10 (by decide : (2 : Fin 4) ≠ 0)
      have hp3 := hpA_10 (by decide : (3 : Fin 4) ≠ 0)
      dsimp only [A_em, B_em, A_u2, B_u1]
      have hrw1 : (h₁ w)⁻¹ 0 1 = (Em w + 1) * (h₂ w)⁻¹ 0 1 := hinv_row0 w hw 1
      linarith [congr_arg (fun t => -(1 / 2 : ℝ) * jetBeta2 J.toStage5 w * t) hp2,
        congr_arg (fun t => -(1 / 2 : ℝ) * jetBeta3 J.toStage5 w * t) hp3,
        show (1 / 2 : ℝ) * ((h₁ w)⁻¹ 0 1 * pderiv4 0 (fun u => h₂ u 1 1) w -
              (h₂ w)⁻¹ 0 1 * pderiv4 0 (fun u => h₂ u 1 1) w) +
            (1 / 2 : ℝ) * jetBeta2 J.toStage5 w *
              ((h₁ w)⁻¹ 0 1 * pderiv4 0 (fun u => h₂ u 1 2) w -
                (h₂ w)⁻¹ 0 1 * pderiv4 0 (fun u => h₂ u 1 2) w) +
            (1 / 2 : ℝ) * jetBeta3 J.toStage5 w *
              ((h₁ w)⁻¹ 0 1 * pderiv4 0 (fun u => h₂ u 1 3) w -
                (h₂ w)⁻¹ 0 1 * pderiv4 0 (fun u => h₂ u 1 3) w) =
            Em w * ((1 / 2 : ℝ) * (h₂ w)⁻¹ 0 1 * pderiv4 0 (fun u => h₂ u 1 1) w +
              (1 / 2 : ℝ) * jetBeta2 J.toStage5 w * (h₂ w)⁻¹ 0 1 * pderiv4 0 (fun u => h₂ u 1 2) w +
              (1 / 2 : ℝ) * jetBeta3 J.toStage5 w * (h₂ w)⁻¹ 0 1 * pderiv4 0 (fun u => h₂ u 1 3) w) by
          rw [hrw1]; ring]
    -- Both `A_em * B_em` and `A_u2 * B_u1` have vanishing second `u`-derivative at `z`!
    have hAem_cd : ContDiffOn ℝ 2 A_em U := (hEm_cd.of_le (by norm_num)).mono hU_sub
    have hJ5_2 : JetDataContDiffOn4 2 v_lo v_hi J.toStage5 := (hJ.of_le (by norm_num)).toStage5
    have hu2_U := contDiffOn_coord4 (n := (2 : WithTop ℕ∞)) 0 U
    have hβ2_cd : ContDiffOn ℝ 2 (jetBeta2 J.toStage5) U := by
      unfold jetBeta2
      exact (((hu2_U.mul ((contDiffOn_comp_projH4 hJ5_2.hb12).mono hU_sub)).add
        ((contDiffOn_const.mul (hu2_U.pow 2)).mul
          ((contDiffOn_comp_projH4 hJ5_2.hb22).mono hU_sub))).add
        ((contDiffOn_const.mul (hu2_U.pow 3)).mul
          ((contDiffOn_comp_projH4 hJ5_2.hb32).mono hU_sub)))
    have hβ3_cd : ContDiffOn ℝ 2 (jetBeta3 J.toStage5) U := by
      unfold jetBeta3
      exact (((hu2_U.mul ((contDiffOn_comp_projH4 hJ5_2.hb13).mono hU_sub)).add
        ((contDiffOn_const.mul (hu2_U.pow 2)).mul
          ((contDiffOn_comp_projH4 hJ5_2.hb23).mono hU_sub))).add
        ((contDiffOn_const.mul (hu2_U.pow 3)).mul
          ((contDiffOn_comp_projH4 hJ5_2.hb33).mono hU_sub)))
    have hBem_cd : ContDiffOn ℝ 2 B_em U := by
      have hinv2_cd := contDiffOn_matrix_inv_entry4_nat 2 hU_open hc₂_2 hdet₂ 0 1
      have hp11 := contDiffOn_pderiv4_of_open 2 0 hU_open (hc₂ 1 1)
      have hp12 := contDiffOn_pderiv4_of_open 2 0 hU_open (hc₂ 1 2)
      have hp13 := contDiffOn_pderiv4_of_open 2 0 hU_open (hc₂ 1 3)
      exact (((contDiffOn_const.mul hinv2_cd).mul hp11).add
        (((contDiffOn_const.mul hβ2_cd).mul hinv2_cd).mul hp12)).add
        (((contDiffOn_const.mul hβ3_cd).mul hinv2_cd).mul hp13)
    have hAu2_cd : ContDiffOn ℝ 2 A_u2 U := hu2_U.pow 2
    have hBu1_cd : ContDiffOn ℝ 2 B_u1 U := by
      have hpw2_2 := (contDiffOn_comp_projH4 (contDiffOn_pderiv4_of_open 2 2 hopen_cyl hJ.hw2)).mono hU_sub
      have hpw2_3 := (contDiffOn_comp_projH4 (contDiffOn_pderiv4_of_open 2 3 hopen_cyl hJ.hw2)).mono hU_sub
      exact contDiffOn_const.mul ((hβ2_cd.mul hpw2_2).add (hβ3_cd.mul hpw2_3))
    have hp11_z : pderiv4 0 (fun u => h₂ u 1 1) z = 0 :=
      pderiv4_zero_jet_one_one (hJ.of_le (by norm_num)).toStage5 hz hz0
    have hBem_z : B_em z = 0 := by
      simp [B_em, hp11_z, jetBeta2, jetBeta3, hz0]
    have hBu1_z : B_u1 z = 0 := by
      simp [B_u1, jetBeta2, jetBeta3, hz0]
    have hAu2_1 : pderiv4 0 A_u2 z = 0 := by
      have heq : A_u2 = fun w => (w 0) ^ 2 * (1 : ℝ) := by ext w; simp [A_u2]
      rw [heq]
      exact ((jet_of_u_sq_mul hU_open contDiffOn_const).1 z hz_U hz0).2 0
    have hp2_010 : pderiv4 0 (pderiv4 0 (fun w => christoffel4 h₁ w 0 1 0 - christoffel4 h₂ w 0 1 0)) z = 0 := by
      obtain ⟨V, hVeq, hVo, hzV⟩ := eventually_nhds_iff.mp hΓ010_ev
      have hev1 : pderiv4 0 (fun w => christoffel4 h₁ w 0 1 0 - christoffel4 h₂ w 0 1 0) =ᶠ[𝓝 z]
          fun w => pderiv4 0 (fun u => A_em u * B_em u) w +
            pderiv4 0 (fun u => A_u2 u * B_u1 u) w := by
        filter_upwards [(hVo.inter hU_open).mem_nhds ⟨hzV, hz_U⟩] with w hw
        rw [pderiv4_eq_of_eventuallyEq (Filter.eventually_of_mem (hVo.mem_nhds hw.1) hVeq) 0]
        exact pderiv4_add
          (((hAem_cd.mul hBem_cd).contDiffAt (hU_open.mem_nhds hw.2)).differentiableAt (by norm_num))
          (((hAu2_cd.mul hBu1_cd).contDiffAt (hU_open.mem_nhds hw.2)).differentiableAt (by norm_num)) 0
      rw [pderiv4_eq_of_eventuallyEq hev1 0,
        pderiv4_add
          ((contDiffAt_pderiv4 (n := 1) 0 ((hAem_cd.mul hBem_cd).contDiffAt (hU_open.mem_nhds hz_U))
            (by norm_num)).differentiableAt one_ne_zero)
          ((contDiffAt_pderiv4 (n := 1) 0 ((hAu2_cd.mul hBu1_cd).contDiffAt (hU_open.mem_nhds hz_U))
            (by norm_num)).differentiableAt one_ne_zero) 0,
        pderiv4_zero_two_mul_vanish hU_open hAem_cd hBem_cd hz_U
          (hEm_H z hz hz0).1 ((hEm_H z hz hz0).2.1 0) hBem_z,
        pderiv4_zero_two_mul_vanish hU_open hAu2_cd hBu1_cd hz_U
          (by simp [A_u2, hz0]) hAu2_1 hBu1_z,
        add_zero]
    have hD_c : ∀ c : Fin 4, c ≠ 0 → pderiv4 c (fun w => DΓ0 w c 1 0) z = 0 := by
      intro c hc
      have hfn : (fun w => DΓ0 w c 1 0) = fun _ => 0 := by ext w; simp [DΓ0, hc]
      rw [hfn, pderiv4_const]
    have hD_tr0 : pderiv4 1 (fun w => DΓ0 w 0 0 0) z = 2 * pderiv4 1 J.w2 z := by
      have hfn : (fun w => DΓ0 w 0 0 0) = fun w => 2 * J.w2 w := by ext w; simp [DΓ0]
      rw [hfn, pderiv4_const_mul hw2_diff_z 2 1]
    have hD_tr_ne : ∀ σ : Fin 4, σ ≠ 0 → pderiv4 1 (fun w => DΓ0 w σ σ 0) z = 0 := by
      intro σ hσ
      have hfn : (fun w => DΓ0 w σ σ 0) = fun _ => 0 := by ext w; simp [DΓ0, hσ]
      rw [hfn, pderiv4_const]
    have hsym_Γ2 : christoffel4 h₂ z 0 1 0 = christoffel4 h₂ z 0 0 1 := by
      have h10_01 : (fun u => h₂ u 1 0) = fun u => h₂ u 0 1 := by
        ext u; simp [h₂, jetDoubleNullMetric4, doubleNullMetric4]
      unfold christoffel4
      congr 1
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [h10_01]; ring
    rw [hp2_010, hD_c 1 (by decide), hD_c 2 (by decide), hD_c 3 (by decide),
      Fin.sum_univ_four, hD_tr0,
      hD_tr_ne 1 (by decide), hD_tr_ne 2 (by decide), hD_tr_ne 3 (by decide)]
    simp only [Fin.sum_univ_four, DΓ0, Fin.isValue, Fin.reduceEq,
      and_self, and_false, false_and, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, hsym_Γ2]
    ring

end TruthMines.SubextremalKerrHorizonGluing
