/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.MirabolicTiling

/-! # Poincaré–mirabolic unfolding of the global Rankin–Selberg pairing -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped InnerProductSpace ComplexConjugate
open Filter Topology MeasureTheory MeasureTheory.Measure Set Matrix NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical BigOperators NNReal ENNReal Pointwise RestrictedProduct

open TruthMines.Core.MeasureTheory.DiscreteQuotient TruthMines.Core.MeasureTheory.InverseCoset

namespace TruthMines.Core.NumberTheory.Automorphic.Global


private theorem measurable_theta_normOne_prod {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K) :
    Measurable (fun p : normOneGL n K × Idele K => mirabolicTheta Φ p.1.val p.2) := by
  let ι : normOneGL n K × Idele K → AdelicGL n K × Idele K := fun p => (p.1.val,p.2)
  have hι : Continuous ι := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hιm : Measurable ι := hι.measurable
  let θ : AdelicGL n K × Idele K → ℂ := fun p => mirabolicTheta Φ p.1 p.2
  have hθ : Measurable θ := measurable_mirabolicTheta_adelicGL_prod (n := n) (K := K) hΦ
  change Measurable (θ ∘ ι)
  exact hθ.comp hιm

/-- Absolute Fubini and the integral on the actual adelic rational mirabolic quotient, for every finite-order Hecke twist. -/
theorem globalRankinSelberg_unfold_of_one_lt_re
    {m : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin (m + 1) → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin (m + 1)) K)
    {μ : Measure (normOneGL (m+1) K)} [μ.IsHaarMeasure] (ω : CFT.Hecke K)
    (φ₁ φ₂ : GlobalRapidInput μ)
    {s : ℂ} (hs : 1 < s.re) :
    globalRankinSelberg Φ ω φ₁ φ₂ s =
      ∫ t, mirabolicUnfoldedInner Φ φ₁ φ₂ t *
          ω.zetaTwist (((m + 1 : ℕ) : ℂ) * s) t
        ∂Idele.classSlice K := by
  have hn : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
  have hs0 : s ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hs; linarith
  have hs1 : s ≠ 1 := by
    intro h1; rw [h1, Complex.one_re] at hs; linarith
  rw [globalRankinSelberg_eq_integral_mirabolicEisenstein hn hΦ ω φ₁ φ₂ (fun _ => ⟨hs0,hs1⟩)]
  let D_G := exactDomain (rationalNormOneGL (m+1) K).range
  let μ_D := (μ).restrict D_G
  let ν := Idele.classSlice K
  let J : normOneGL (m + 1) K → Idele K → ℂ := fun g t =>
    (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
      (mirabolicTheta Φ g.val t *
        ω.zetaTwist (((m + 1 : ℕ) : ℂ) * s) t)
  have heis_pt : ∀ g : normOneGL (m + 1) K,
      (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
          mirabolicEisenstein Φ ω g.val s =
        ∫ t, J g t ∂ν := by
    intro g
    rw [mirabolicEisenstein_eq_on_re_gt_one hn hΦ ω g.val hs, (show determinantModulus (m+1) K g.val = 1 from g.property),
      Complex.ofReal_one, Complex.one_cpow, one_mul]
    unfold mirabolicZeta Thesis.Tate.zeta
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t => ?_)
    dsimp only [J]
    rfl
  have hJ_meas : Measurable (Function.uncurry J) := by
    have hpair : Measurable (fun p : normOneGL (m + 1) K × Idele K =>
        φ₁.toFun p.1.val * starRingEnd ℂ (φ₂.toFun p.1.val)) :=
      (φ₁.continuous_on_norm_one.mul
        (Complex.continuous_conj.comp φ₂.continuous_on_norm_one)).measurable.comp measurable_fst
    have htheta := measurable_theta_normOne_prod hΦ
    have hcpow_cont := ω.continuous_zetaTwist (((m+1 : ℕ) : ℂ)*s)
    exact hpair.mul (htheta.mul (hcpow_cont.measurable.comp measurable_snd))
  have hJ_prod_int : Integrable (Function.uncurry J) (μ_D.prod ν) := by
    rw [integrable_prod_iff hJ_meas.aestronglyMeasurable]
    refine ⟨.of_forall fun g => ?_, ?_⟩
    · have htw := integrable_mirabolicTheta_twist hn hΦ ω g.val hs
      have hcongr : (fun y : Idele K => Function.uncurry J (g, y)) =
          fun t => (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
            Thesis.Tate.twist (mirabolicTheta Φ g.val) ω
              (((m + 1 : ℕ) : ℂ) * s) t := by
        funext t
        dsimp only [Function.uncurry, J]
        rfl
      rw [hcongr]
      exact htw.const_mul _
    · let M_deg : ℕ := Nat.ceil (((m + 1 : ℕ) : ℝ) * s.re) + 2
      obtain ⟨C₁, hC₁_nn, hbd₁⟩ :=
        mirabolicTheta_uniform_rapid_decay_ge_one (n := m + 1) (K := K) hΦ M_deg
      obtain ⟨C₂, hC₂_nn, hbd₂⟩ :=
        mirabolicTheta_uniform_bound_le_one (n := m + 1) (K := K) hΦ
      let N₁ : ℕ := (m + 1) * (M_deg + 3)
      let N₂ : ℕ := 3 * (m + 1)
      let N : ℕ := max N₁ N₂
      let S_ge : Set (Idele K) := {t : Idele K | 1 ≤ Idele.moduleCharacter t}
      let S_le : Set (Idele K) := {t : Idele K | Idele.moduleCharacter t ≤ 1}
      have hε_pos : 0 < ((m + 1 : ℕ) : ℝ) * (s.re - 1) :=
        mul_pos (by exact_mod_cast Nat.succ_pos m) (sub_pos.mpr hs)
      let dom_t : Idele K → ℝ := fun t =>
        C₁ * S_ge.indicator (fun u => (Idele.moduleCharacter u) ^ (-(1 : ℝ))) t +
          C₂ * S_le.indicator
            (fun u => (Idele.moduleCharacter u) ^ (((m + 1 : ℕ) : ℝ) * (s.re - 1))) t
      have hdom_t_int : Integrable dom_t ν :=
        ((integrableOn_idele_ge_neg_rpow (K := K) zero_lt_one zero_lt_one).const_mul C₁).add
          ((integrableOn_idele_le_rpow (K := K) zero_lt_one hε_pos).const_mul C₂)
      let I_dom : ℝ := ∫ t, dom_t t ∂ν
      have houter_dom : Integrable
          (fun g : normOneGL (m + 1) K =>
            I_dom * (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (quotientGLHeight g.val) ^ N)) μ_D :=
        (φ₁.integrableOn_pair_norm_height_pow φ₂ N).const_mul I_dom
      have hinner_meas : StronglyMeasurable
          (fun g : normOneGL (m + 1) K => ∫ t, ‖Function.uncurry J (g, t)‖ ∂ν) :=
        (hJ_meas.norm.stronglyMeasurable).integral_prod_right
      refine houter_dom.mono' hinner_meas.aestronglyMeasurable (.of_forall fun g => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hJ_int_g : Integrable (fun t : Idele K => ‖Function.uncurry J (g, t)‖) ν := by
        have htw := integrable_mirabolicTheta_twist hn hΦ ω g.val hs
        have hcongr : (fun t : Idele K => ‖Function.uncurry J (g, t)‖) =
            fun t => ‖(φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
              Thesis.Tate.twist (mirabolicTheta Φ g.val) ω
                (((m + 1 : ℕ) : ℂ) * s) t‖ := by
          funext t
          dsimp only [Function.uncurry, J]
          rfl
        rw [hcongr]
        exact (htw.const_mul _).norm
      have hpt_le : ∀ t : Idele K,
          ‖Function.uncurry J (g, t)‖ ≤
            (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (quotientGLHeight g.val) ^ N) * dom_t t := by
        intro t
        have ht_pos : 0 < Idele.moduleCharacter t := Idele.moduleCharacter_pos t
        have hH1 : 1 ≤ quotientGLHeight g.val := one_le_quotientGLHeight g.val
        have hcpow_norm :
            ‖ω.zetaTwist (((m + 1 : ℕ) : ℂ) * s) t‖ =
              (Idele.moduleCharacter t) ^ (((m + 1 : ℕ) : ℝ) * s.re) := by
          rw [CFT.Hecke.norm_zetaTwist]
          simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
        dsimp only [Function.uncurry, J]
        rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, hcpow_norm]
        by_cases ht_ge : 1 ≤ Idele.moduleCharacter t
        · have hth : ‖mirabolicTheta Φ g.val t‖ ≤
              C₁ * (quotientGLHeight g.val) ^ N₁ * ((Idele.moduleCharacter t) ^ M_deg)⁻¹ := by
            have hpow_pos : 0 < (Idele.moduleCharacter t) ^ M_deg := pow_pos ht_pos M_deg
            have hinv_le : ‖mirabolicTheta Φ g.val t‖ *
                (Idele.moduleCharacter t) ^ M_deg ≤ C₁ * (quotientGLHeight g.val) ^ N₁ :=
              le_const_mul_quotientGLHeight_pow_of_rationalGL_le hC₁_nn g.val fun γ => by
                rw [← mirabolicTheta_rationalGL_left Φ γ g.val t]
                exact (le_mul_inv_iff₀ hpow_pos).mp
                  (hbd₁ (rationalGL (m + 1) K γ * g.val) t ht_ge)
            exact (le_mul_inv_iff₀ hpow_pos).mpr hinv_le
          have hpow1 : (quotientGLHeight g.val) ^ N₁ ≤ (quotientGLHeight g.val) ^ N :=
            pow_le_pow_right₀ hH1 (le_max_left N₁ N₂)
          have hM_le : -(M_deg : ℝ) + ((m + 1 : ℕ) : ℝ) * s.re ≤ -(1 : ℝ) := by
            have hceil : ((m + 1 : ℕ) : ℝ) * s.re ≤ (Nat.ceil (((m + 1 : ℕ) : ℝ) * s.re) : ℝ) :=
              Nat.le_ceil _
            have hM_cast : (M_deg : ℝ) = (Nat.ceil (((m + 1 : ℕ) : ℝ) * s.re) : ℝ) + 2 := by
              dsimp [M_deg]; push_cast; ring
            linarith
          have hrpow_le :
              ((Idele.moduleCharacter t) ^ M_deg)⁻¹ *
                (Idele.moduleCharacter t) ^ (((m + 1 : ℕ) : ℝ) * s.re) ≤
              (Idele.moduleCharacter t) ^ (-(1 : ℝ)) := by
            rw [← Real.rpow_natCast (Idele.moduleCharacter t) M_deg,
              ← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos]
            exact Real.rpow_le_rpow_of_exponent_le ht_ge hM_le
          have h2_nn : 0 ≤ C₂ * S_le.indicator
              (fun u => (Idele.moduleCharacter u) ^ (((m + 1 : ℕ) : ℝ) * (s.re - 1))) t := by
            refine mul_nonneg hC₂_nn ?_
            by_cases hle : t ∈ S_le
            · rw [Set.indicator_of_mem hle]; exact Real.rpow_nonneg ht_pos.le _
            · rw [Set.indicator_of_notMem hle]
          have hdom_ge : C₁ * (Idele.moduleCharacter t) ^ (-(1 : ℝ)) ≤ dom_t t := by
            have ht_mem : t ∈ S_ge := ht_ge
            dsimp only [dom_t]
            rw [Set.indicator_of_mem ht_mem]
            linarith
          calc (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖) *
                  (‖mirabolicTheta Φ g.val t‖ *
                    (Idele.moduleCharacter t) ^ (((m + 1 : ℕ) : ℝ) * s.re))
              ≤ (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖) *
                  ((C₁ * (quotientGLHeight g.val) ^ N *
                    ((Idele.moduleCharacter t) ^ M_deg)⁻¹) *
                    (Idele.moduleCharacter t) ^ (((m + 1 : ℕ) : ℝ) * s.re)) := by
                refine mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht_pos.le _))
                  (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                exact hth.trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hpow1 hC₁_nn)
                  (inv_nonneg.mpr (pow_nonneg ht_pos.le _)))
            _ = (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (quotientGLHeight g.val) ^ N) *
                  (C₁ * (((Idele.moduleCharacter t) ^ M_deg)⁻¹ *
                    (Idele.moduleCharacter t) ^ (((m + 1 : ℕ) : ℝ) * s.re))) := by ring
            _ ≤ (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (quotientGLHeight g.val) ^ N) *
                  dom_t t := by
                refine mul_le_mul_of_nonneg_left
                  ((mul_le_mul_of_nonneg_left hrpow_le hC₁_nn).trans hdom_ge)
                  (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                    (pow_nonneg (quotientGLHeight_pos g.val).le N))
        · have ht_le : Idele.moduleCharacter t ≤ 1 := (not_le.mp ht_ge).le
          have hth : ‖mirabolicTheta Φ g.val t‖ ≤
              C₂ * (quotientGLHeight g.val) ^ N₂ * ((Idele.moduleCharacter t) ^ (m + 1))⁻¹ := by
            have hpow_pos : 0 < (Idele.moduleCharacter t) ^ (m + 1) := pow_pos ht_pos (m + 1)
            have hinv_le : ‖mirabolicTheta Φ g.val t‖ *
                (Idele.moduleCharacter t) ^ (m + 1) ≤ C₂ * (quotientGLHeight g.val) ^ N₂ :=
              le_const_mul_quotientGLHeight_pow_of_rationalGL_le hC₂_nn g.val fun γ => by
                rw [← mirabolicTheta_rationalGL_left Φ γ g.val t]
                exact (le_mul_inv_iff₀ hpow_pos).mp
                  (hbd₂ (rationalGL (m + 1) K γ * g.val) t ht_le)
            exact (le_mul_inv_iff₀ hpow_pos).mpr hinv_le
          have hpow2 : (quotientGLHeight g.val) ^ N₂ ≤ (quotientGLHeight g.val) ^ N :=
            pow_le_pow_right₀ hH1 (le_max_right N₁ N₂)
          have hrpow_eq :
              ((Idele.moduleCharacter t) ^ (m + 1))⁻¹ *
                (Idele.moduleCharacter t) ^ (((m + 1 : ℕ) : ℝ) * s.re) =
              (Idele.moduleCharacter t) ^ (((m + 1 : ℕ) : ℝ) * (s.re - 1)) := by
            rw [← Real.rpow_natCast (Idele.moduleCharacter t) (m + 1),
              ← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos]
            congr 1
            ring
          have h1_nn : 0 ≤ C₁ * S_ge.indicator
              (fun u => (Idele.moduleCharacter u) ^ (-(1 : ℝ))) t := by
            refine mul_nonneg hC₁_nn ?_
            by_cases hge : t ∈ S_ge
            · rw [Set.indicator_of_mem hge]; exact Real.rpow_nonneg ht_pos.le _
            · rw [Set.indicator_of_notMem hge]
          have hdom_le :
              C₂ * (Idele.moduleCharacter t) ^ (((m + 1 : ℕ) : ℝ) * (s.re - 1)) ≤ dom_t t := by
            have ht_mem : t ∈ S_le := ht_le
            dsimp only [dom_t]
            rw [Set.indicator_of_mem ht_mem]
            linarith
          calc (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖) *
                  (‖mirabolicTheta Φ g.val t‖ *
                    (Idele.moduleCharacter t) ^ (((m + 1 : ℕ) : ℝ) * s.re))
              ≤ (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖) *
                  ((C₂ * (quotientGLHeight g.val) ^ N *
                    ((Idele.moduleCharacter t) ^ (m + 1))⁻¹) *
                    (Idele.moduleCharacter t) ^ (((m + 1 : ℕ) : ℝ) * s.re)) := by
                refine mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht_pos.le _))
                  (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                exact hth.trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hpow2 hC₂_nn)
                  (inv_nonneg.mpr (pow_nonneg ht_pos.le _)))
            _ = (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (quotientGLHeight g.val) ^ N) *
                  (C₂ * (((Idele.moduleCharacter t) ^ (m + 1))⁻¹ *
                    (Idele.moduleCharacter t) ^ (((m + 1 : ℕ) : ℝ) * s.re))) := by ring
            _ ≤ (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (quotientGLHeight g.val) ^ N) *
                  dom_t t := by
                rw [hrpow_eq]
                exact mul_le_mul_of_nonneg_left hdom_le
                  (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                    (pow_nonneg (quotientGLHeight_pos g.val).le N))
      calc (∫ t, ‖Function.uncurry J (g, t)‖ ∂ν)
          ≤ ∫ t, (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (quotientGLHeight g.val) ^ N) *
              dom_t t ∂ν :=
            integral_mono hJ_int_g (hdom_t_int.const_mul _) hpt_le
        _ = I_dom * (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (quotientGLHeight g.val) ^ N) := by
            rw [integral_const_mul, mul_comm]
  simp_rw [heis_pt]
  change (∫ g, (∫ t, J g t ∂ν) ∂μ_D) = _
  rw [MeasureTheory.integral_integral_swap hJ_prod_int]
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only [J]
  have hpull : (∫ g, (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
      (mirabolicTheta Φ g.val t *
        ω.zetaTwist (((m + 1 : ℕ) : ℂ) * s) t) ∂μ_D) =
      (∫ g, (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
        mirabolicTheta Φ g.val t ∂μ_D) *
        ω.zetaTwist (((m + 1 : ℕ) : ℂ) * s) t := by
    simp_rw [← mul_assoc]
    exact integral_mul_const _ _
  rw [hpull, ← mirabolicUnfoldedInner_eq_integral_mirabolicTheta hΦ φ₁ φ₂ t]



end TruthMines.Core.NumberTheory.Automorphic.Global
