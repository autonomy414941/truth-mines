/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.MirabolicEisenstein.FunctionalEquation

/-! # The constant residue of the global mirabolic Eisenstein series -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Topology MeasureTheory MeasureTheory.Measure Set Matrix NumberField
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical BigOperators NNReal ENNReal Pointwise RestrictedProduct SchwartzMap

namespace TruthMines.Core.NumberTheory.Automorphic.Global
/-- Telescoping idelic-shell evaluation of `mirabolicCompletedNum Φ 1 g a₀` at `s = 1`:
`mirabolicCompletedNum Φ 1 g a₀ 1 = (1 - e^{-n}) · μ(ideleShell a₀) · Φ̂(0)`
(independent of `g ∈ GL_n(𝔸_K)`). -/
theorem mirabolicCompletedNum_one_at_one {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (g : AdelicGL n K) :
    mirabolicCompletedNum Φ 1 g (mirabolicBaseIdele K) 1 =
      (1 - ((Real.exp 1 ^ n : ℝ) : ℂ)⁻¹) *
        ((Idele.classSlice K).real (ideleShell (mirabolicBaseIdele K)) : ℂ) *
        vecFourier (Fin n) K Φ 0 := by
  let a₀ := mirabolicBaseIdele K
  have ha₀_mod : Idele.moduleCharacter a₀ = Real.exp 1 := mirabolicBaseIdele_moduleCharacter K
  have ha₀_gt1 : 1 < Idele.moduleCharacter a₀ := one_lt_mirabolicBaseIdele_moduleCharacter K
  have ha₀_pos : 0 < Idele.moduleCharacter a₀ := lt_trans zero_lt_one ha₀_gt1
  let F := mirabolicTheta Φ g
  let G := mirabolicTheta (vecFourier (Fin n) K Φ) (Gn.tinv g)
  let D : ℂ := (((Global.determinantModulus _ _) g : ℝ) : ℂ)⁻¹
  let A : ℂ := (((Idele.moduleCharacter a₀) ^ n : ℝ) : ℂ)
  let H (t : Idele K) : ℂ :=
    (F t - F (a₀ * t)) * (((Idele.moduleCharacter t) ^ n : ℝ) : ℂ)
  let H_tilde (t : Idele K) : ℂ :=
    G t⁻¹ - A⁻¹ * G (a₀⁻¹ * t⁻¹)
  have hpoiss_diff : ∀ t : Idele K,
      H t - D * H_tilde t = D * (1 - A⁻¹) * vecFourier (Fin n) K Φ 0 := by
    intro t
    have ht_pos : 0 < Idele.moduleCharacter t := Idele.moduleCharacter_pos t
    have hT_ne : (((Idele.moduleCharacter t) ^ n : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_pos ht_pos n).ne'
    have hA_ne : A ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos ha₀_pos n).ne'
    have hp1 := eq_sub_of_add_eq (mirabolicTheta_poisson hΦ g t)
    have hp2 := eq_sub_of_add_eq (mirabolicTheta_poisson hΦ g (a₀ * t))
    have hinv_at : (a₀ * t)⁻¹ = a₀⁻¹ * t⁻¹ := by rw [_root_.mul_inv_rev, mul_comm]
    have hmod_t : (((Idele.moduleCharacter t) ^ n * (Global.determinantModulus _ _) g : ℝ) : ℂ)⁻¹ =
        (((Idele.moduleCharacter t) ^ n : ℝ) : ℂ)⁻¹ * D := by
      rw [Complex.ofReal_mul, mul_inv]
    have hmod_at : (((Idele.moduleCharacter (a₀ * t)) ^ n * (Global.determinantModulus _ _) g : ℝ) : ℂ)⁻¹ =
        A⁻¹ * (((Idele.moduleCharacter t) ^ n : ℝ) : ℂ)⁻¹ * D := by
      rw [map_mul, mul_pow, Complex.ofReal_mul, Complex.ofReal_mul, mul_inv, mul_inv, mul_assoc]
    dsimp only [H, H_tilde, F, G]
    rw [hp1, hp2, hinv_at, hmod_t, hmod_at]
    field_simp [hT_ne, hA_ne]
    ring
  have hH_sub_eq : ∀ t : Idele K,
      H t - H (a₀ * t) = D * (H_tilde t - H_tilde (a₀ * t)) := by
    intro t
    have h1 := hpoiss_diff t
    have h2 := hpoiss_diff (a₀ * t)
    linear_combination h1 - h2
  have htw_eq : Thesis.Tate.twist (mirabolicCentered n F a₀) (1 : CFT.Hecke K) ((n : ℂ) * 1) =
      fun t => H t - H (a₀ * t) := by
    funext t
    unfold Thesis.Tate.twist mirabolicCentered Thesis.Tate.centeredWeight Thesis.Tate.diff
    rw [CFT.Hecke.zetaTwist_apply, CFT.Hecke.one_apply, OneMemClass.coe_one,
      one_mul, mul_one]
    have ht_pos : 0 < Idele.moduleCharacter t := Idele.moduleCharacter_pos t
    have hpow : ((Idele.moduleCharacter t : ℝ) : ℂ) ^ (n : ℂ) =
        (((Idele.moduleCharacter t) ^ n : ℝ) : ℂ) := by
      rw [mirabolicReal_cpow_eq_exp ht_pos]
      have h1 : (Real.log (Idele.moduleCharacter t) : ℂ) * (n : ℂ) =
          ((n * Real.log (Idele.moduleCharacter t) : ℝ) : ℂ) := by push_cast; ring
      rw [h1, ← Complex.ofReal_exp, ← Real.log_pow, Real.exp_log (pow_pos ht_pos n)]
    have hat_pow : (((Idele.moduleCharacter (a₀ * t)) ^ n : ℝ) : ℂ) =
        A * (((Idele.moduleCharacter t) ^ n : ℝ) : ℂ) := by
      rw [map_mul, mul_pow, Complex.ofReal_mul]
    rw [hpow]
    dsimp only [H]
    rw [hat_pow]
    ring
  let I_ge : Set (Idele K) := {t : Idele K | 1 ≤ Idele.moduleCharacter t}
  let I_ge_a : Set (Idele K) :=
    {t : Idele K | Idele.moduleCharacter a₀ ≤ Idele.moduleCharacter t}
  let I_lt : Set (Idele K) := {t : Idele K | Idele.moduleCharacter t < 1}
  let I_lt_a : Set (Idele K) :=
    {t : Idele K | Idele.moduleCharacter t < Idele.moduleCharacter a₀}
  have hmeas_ge : MeasurableSet I_ge :=
    measurableSet_Ici.preimage Idele.continuous_moduleCharacter.measurable
  have hmeas_ge_a : MeasurableSet I_ge_a :=
    measurableSet_Ici.preimage Idele.continuous_moduleCharacter.measurable
  have hmeas_lt : MeasurableSet I_lt :=
    measurableSet_Iio.preimage Idele.continuous_moduleCharacter.measurable
  have hmeas_lt_a : MeasurableSet I_lt_a :=
    measurableSet_Iio.preimage Idele.continuous_moduleCharacter.measurable
  have hH_meas : Measurable H := by
    have hmF := measurable_mirabolicTheta hΦ g
    have hma : Measurable (fun t : Idele K => a₀ * t) :=
      (Homeomorph.mulLeft a₀).continuous.measurable
    exact (hmF.sub (hmF.comp hma)).mul
      (Complex.continuous_ofReal.measurable.comp
        (Idele.continuous_moduleCharacter.pow n).measurable)
  have hHt_meas : Measurable H_tilde := by
    have hmG := measurable_mirabolicTheta (vecFourier_mem hΦ) (Gn.tinv g)
    have hminv : Measurable (fun t : Idele K => t⁻¹) := continuous_inv.measurable
    have hma : Measurable (fun t : Idele K => a₀⁻¹ * t⁻¹) :=
      ((Homeomorph.mulLeft a₀⁻¹).continuous.comp continuous_inv).measurable
    exact (hmG.comp hminv).sub (measurable_const.mul (hmG.comp hma))
  have hH_ge_int : Integrable (I_ge.indicator H) (Idele.classSlice K) := by
    obtain ⟨C₁, hC₁_nn, hbd⟩ := mirabolicTheta_rapid_decay_ge_one hΦ g (n + 1)
    have hdom := (integrableOn_idele_ge_neg_rpow (K := K) zero_lt_one zero_lt_one).const_mul
      (2 * C₁)
    refine hdom.mono' (hH_meas.aestronglyMeasurable.indicator hmeas_ge) (.of_forall fun t => ?_)
    by_cases ht : t ∈ I_ge
    · have ht_pos : 0 < Idele.moduleCharacter t := Idele.moduleCharacter_pos t
      have hat : 1 ≤ Idele.moduleCharacter (a₀ * t) := by
        have ht1 : 1 ≤ Idele.moduleCharacter t := ht
        rw [map_mul]
        nlinarith [ht1, ha₀_gt1]
      have hb1 := hbd t ht
      have hb2 : ‖F (a₀ * t)‖ ≤ C₁ * ((Idele.moduleCharacter t) ^ (n + 1))⁻¹ := by
        refine le_trans (hbd (a₀ * t) hat) (mul_le_mul_of_nonneg_left ?_ hC₁_nn)
        rw [map_mul]
        exact inv_anti₀ (pow_pos ht_pos (n + 1))
          (pow_le_pow_left₀ ht_pos.le (le_mul_of_one_le_left ht_pos.le ha₀_gt1.le) (n + 1))
      rw [Set.indicator_of_mem ht]
      change ‖H t‖ ≤ 2 * C₁ * I_ge.indicator (fun u => (Idele.moduleCharacter u) ^ (-1 : ℝ)) t
      rw [Set.indicator_of_mem ht]
      dsimp only [H]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_pos ht_pos n).le]
      calc ‖F t - F (a₀ * t)‖ * (Idele.moduleCharacter t) ^ n
          ≤ (‖F t‖ + ‖F (a₀ * t)‖) * (Idele.moduleCharacter t) ^ n :=
            mul_le_mul_of_nonneg_right (norm_sub_le _ _) (pow_pos ht_pos n).le
        _ ≤ (2 * C₁ * ((Idele.moduleCharacter t) ^ (n + 1))⁻¹) *
              (Idele.moduleCharacter t) ^ n := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_pos ht_pos n).le
            linarith [hb1, hb2]
        _ = 2 * C₁ * (Idele.moduleCharacter t) ^ (-1 : ℝ) := by
            rw [pow_succ, mul_inv, Real.rpow_neg_one]
            have hxn : (Idele.moduleCharacter t) ^ n ≠ 0 := (pow_pos ht_pos n).ne'
            field_simp [hxn]
    · rw [Set.indicator_of_notMem ht, norm_zero]
      change (0 : ℝ) ≤ 2 * C₁ * I_ge.indicator (fun u => (Idele.moduleCharacter u) ^ (-1 : ℝ)) t
      rw [Set.indicator_of_notMem ht, mul_zero]
  have hH_gea_int : Integrable (I_ge_a.indicator H) (Idele.classSlice K) := by
    refine hH_ge_int.mono (hH_meas.aestronglyMeasurable.indicator hmeas_ge_a)
      (.of_forall fun t => ?_)
    by_cases ht : t ∈ I_ge_a
    · have ht_ge : t ∈ I_ge := le_trans ha₀_gt1.le ht
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht_ge]
    · rw [Set.indicator_of_notMem ht, norm_zero]
      exact norm_nonneg _
  have hH_gea_per : Idele.Periodic (I_ge_a.indicator H) := by
    intro t x
    have hp := mirabolicTheta_periodic Φ g
    have hmc : Idele.moduleCharacter (t * Idele.diag x) = Idele.moduleCharacter t := by
      rw [map_mul, Idele.moduleCharacter_diag, mul_one]
    have hH_per : H (t * Idele.diag x) = H t := by
      dsimp only [H, F]
      rw [← mul_assoc, hp, hp, hmc]
    by_cases ht : t ∈ I_ge_a
    · have htx : t * Idele.diag x ∈ I_ge_a := by simpa [I_ge_a, hmc] using ht
      rw [Set.indicator_of_mem htx, Set.indicator_of_mem ht, hH_per]
    · have htx : t * Idele.diag x ∉ I_ge_a := by simpa [I_ge_a, hmc] using ht
      rw [Set.indicator_of_notMem htx, Set.indicator_of_notMem ht]
  have hH_shift_eq : (fun t => I_ge_a.indicator H (a₀ * t)) =
      I_ge.indicator (fun t => H (a₀ * t)) := by
    funext t
    have hiff : a₀ * t ∈ I_ge_a ↔ t ∈ I_ge := by
      change Idele.moduleCharacter a₀ ≤ Idele.moduleCharacter (a₀ * t) ↔
        1 ≤ Idele.moduleCharacter t
      rw [map_mul]
      exact ⟨fun h => (le_mul_iff_one_le_right ha₀_pos).mp h,
        fun h => le_mul_of_one_le_right ha₀_pos.le h⟩
    by_cases ht : t ∈ I_ge
    · rw [Set.indicator_of_mem (hiff.mpr ht), Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem (mt hiff.mp ht), Set.indicator_of_notMem ht]
  obtain ⟨hH_sh_int0, hH_sh_val0⟩ := Idele.Periodic.shift hH_gea_per a₀
  have hH_sh_int : Integrable (I_ge.indicator (fun t => H (a₀ * t))) (Idele.classSlice K) := by
    rw [← hH_shift_eq]
    exact hH_sh_int0.mpr hH_gea_int
  have hH_ge_diff : Integrable (I_ge.indicator (fun t => H t - H (a₀ * t)))
      (Idele.classSlice K) ∧
      (∫ t, I_ge.indicator (fun u => H u - H (a₀ * u)) t ∂Idele.classSlice K) =
        ∫ t, (ideleShell a₀).indicator H t ∂Idele.classSlice K := by
    have hpt1 : I_ge.indicator (fun u => H u - H (a₀ * u)) =
        fun t => I_ge.indicator H t - I_ge.indicator (fun u => H (a₀ * u)) t := by
      funext t
      by_cases ht : t ∈ I_ge <;> simp [ht]
    have hpt2 : (fun t => I_ge.indicator H t - I_ge_a.indicator H t) =
        (ideleShell a₀).indicator H := by
      funext t
      by_cases h1 : 1 ≤ Idele.moduleCharacter t
      · by_cases h2 : Idele.moduleCharacter t < Idele.moduleCharacter a₀
        · have hm_ge : t ∈ I_ge := h1
          have hm_nga : t ∉ I_ge_a := not_le.mpr h2
          have hm_sh : t ∈ ideleShell a₀ := ⟨h1, h2⟩
          rw [Set.indicator_of_mem hm_ge, Set.indicator_of_notMem hm_nga,
            Set.indicator_of_mem hm_sh, sub_zero]
        · have hm_ge : t ∈ I_ge := h1
          have hm_ga : t ∈ I_ge_a := not_lt.mp h2
          have hm_nsh : t ∉ ideleShell a₀ := fun h => h2 h.2
          rw [Set.indicator_of_mem hm_ge, Set.indicator_of_mem hm_ga,
            Set.indicator_of_notMem hm_nsh, sub_self]
      · have hm_nge : t ∉ I_ge := h1
        have hm_nga : t ∉ I_ge_a := fun h => h1 (le_trans ha₀_gt1.le h)
        have hm_nsh : t ∉ ideleShell a₀ := fun h => h1 h.1
        rw [Set.indicator_of_notMem hm_nge, Set.indicator_of_notMem hm_nga,
          Set.indicator_of_notMem hm_nsh, sub_zero]
    refine ⟨by rw [hpt1]; exact hH_ge_int.sub hH_sh_int, ?_⟩
    rw [hpt1, integral_sub hH_ge_int hH_sh_int, ← hH_shift_eq, hH_sh_val0,
      ← integral_sub hH_ge_int hH_gea_int, hpt2]
  have hHt_lta_int : Integrable (I_lt_a.indicator H_tilde) (Idele.classSlice K) := by
    obtain ⟨C₁, hC₁_nn, hbd_ge⟩ :=
      mirabolicTheta_rapid_decay_ge_one (vecFourier_mem hΦ) (Gn.tinv g) 1
    obtain ⟨C₂, hC₂_nn, hbd_le⟩ :=
      mirabolicTheta_bound_le_one (vecFourier_mem hΦ) (Gn.tinv g)
    let e_val : ℝ := Idele.moduleCharacter a₀
    let K_G : ℝ := max C₁ (C₂ * (e_val ^ 2) ^ n)
    have hK_G_nn : 0 ≤ K_G := le_trans hC₁_nn (le_max_left _ _)
    let K_tot : ℝ := K_G + ((e_val ^ n)⁻¹ * e_val) * K_G
    let S_le_e : Set (Idele K) := {t : Idele K | Idele.moduleCharacter t ≤ e_val ^ 2}
    have he2_pos : 0 < e_val ^ 2 := pow_pos ha₀_pos 2
    have hdom := (integrableOn_idele_le_rpow (K := K) he2_pos zero_lt_one).const_mul K_tot
    have hG_small_bd : ∀ w : Idele K, Idele.moduleCharacter w ≤ e_val ^ 2 →
        ‖G w⁻¹‖ ≤ K_G * Idele.moduleCharacter w := by
      intro w hw
      have hw_pos : 0 < Idele.moduleCharacter w := Idele.moduleCharacter_pos w
      rcases le_or_gt (Idele.moduleCharacter w) 1 with hw1 | hw1
      · have hinv : 1 ≤ Idele.moduleCharacter w⁻¹ := by
          rw [map_inv]; exact (one_le_inv₀ hw_pos).mpr hw1
        have hb := hbd_ge w⁻¹ hinv
        rw [pow_one, map_inv, inv_inv] at hb
        exact le_trans hb (mul_le_mul_of_nonneg_right (le_max_left _ _) hw_pos.le)
      · have hinv : Idele.moduleCharacter w⁻¹ ≤ 1 := by
          rw [map_inv]; exact inv_le_one_of_one_le₀ hw1.le
        have hb := hbd_le w⁻¹ hinv
        rw [map_inv, inv_pow, inv_inv] at hb
        have hwn : (Idele.moduleCharacter w) ^ n ≤
            (e_val ^ 2) ^ n * Idele.moduleCharacter w := by
          calc (Idele.moduleCharacter w) ^ n ≤ (e_val ^ 2) ^ n :=
                pow_le_pow_left₀ hw_pos.le hw n
            _ ≤ (e_val ^ 2) ^ n * Idele.moduleCharacter w :=
                le_mul_of_one_le_right (pow_pos he2_pos n).le hw1.le
        calc ‖G w⁻¹‖ ≤ C₂ * ((e_val ^ 2) ^ n * Idele.moduleCharacter w) :=
              le_trans hb (mul_le_mul_of_nonneg_left hwn hC₂_nn)
          _ = (C₂ * (e_val ^ 2) ^ n) * Idele.moduleCharacter w := by ring
          _ ≤ K_G * Idele.moduleCharacter w :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) hw_pos.le
    refine hdom.mono' (hHt_meas.aestronglyMeasurable.indicator hmeas_lt_a) (.of_forall fun t => ?_)
    by_cases ht : t ∈ I_lt_a
    · have ht_pos : 0 < Idele.moduleCharacter t := Idele.moduleCharacter_pos t
      have he_le_e2 : e_val ≤ e_val ^ 2 := by
        rw [sq]; exact le_mul_of_one_le_right ha₀_pos.le ha₀_gt1.le
      have ht_le_e2 : Idele.moduleCharacter t ≤ e_val ^ 2 := le_trans ht.le he_le_e2
      have hat_le_e2 : Idele.moduleCharacter (a₀ * t) ≤ e_val ^ 2 := by
        rw [map_mul, sq]
        exact mul_le_mul_of_nonneg_left ht.le ha₀_pos.le
      have hb1 : ‖G t⁻¹‖ ≤ K_G * Idele.moduleCharacter t := hG_small_bd t ht_le_e2
      have hb2 : ‖G (a₀⁻¹ * t⁻¹)‖ ≤ K_G * (e_val * Idele.moduleCharacter t) := by
        have hinv_eq : a₀⁻¹ * t⁻¹ = (a₀ * t)⁻¹ := by rw [_root_.mul_inv_rev, mul_comm]
        rw [hinv_eq]
        simpa [map_mul, e_val] using hG_small_bd (a₀ * t) hat_le_e2
      have ht_S : t ∈ S_le_e := ht_le_e2
      rw [Set.indicator_of_mem ht]
      change ‖H_tilde t‖ ≤ K_tot * S_le_e.indicator (fun u => (Idele.moduleCharacter u) ^ (1 : ℝ)) t
      rw [Set.indicator_of_mem ht_S, Real.rpow_one]
      dsimp only [H_tilde]
      have hnorm_Ainv : ‖A⁻¹‖ = (e_val ^ n)⁻¹ := by
        dsimp only [A, e_val]
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (pow_pos ha₀_pos n).le]
      calc ‖G t⁻¹ - A⁻¹ * G (a₀⁻¹ * t⁻¹)‖
          ≤ ‖G t⁻¹‖ + ‖A⁻¹‖ * ‖G (a₀⁻¹ * t⁻¹)‖ := by
            rw [← norm_mul]
            exact norm_sub_le _ _
        _ ≤ K_G * Idele.moduleCharacter t +
              (e_val ^ n)⁻¹ * (K_G * (e_val * Idele.moduleCharacter t)) := by
            rw [hnorm_Ainv]
            exact add_le_add hb1 (mul_le_mul_of_nonneg_left hb2
              (inv_nonneg.mpr (pow_pos ha₀_pos n).le))
        _ = K_tot * Idele.moduleCharacter t := by dsimp only [K_tot]; ring
    · rw [Set.indicator_of_notMem ht, norm_zero]
      change (0 : ℝ) ≤ K_tot * S_le_e.indicator (fun u => (Idele.moduleCharacter u) ^ (1 : ℝ)) t
      have hK_tot_nn : 0 ≤ K_tot := by
        dsimp only [K_tot]; positivity
      refine mul_nonneg hK_tot_nn ?_
      by_cases h2 : t ∈ S_le_e
      · rw [Set.indicator_of_mem h2]; exact Real.rpow_nonneg (Idele.moduleCharacter_pos t).le 1
      · rw [Set.indicator_of_notMem h2]
  have hHt_lt_int : Integrable (I_lt.indicator H_tilde) (Idele.classSlice K) := by
    refine hHt_lta_int.mono (hHt_meas.aestronglyMeasurable.indicator hmeas_lt)
      (.of_forall fun t => ?_)
    by_cases ht : t ∈ I_lt
    · have ht_lta : t ∈ I_lt_a := lt_trans ht ha₀_gt1
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht_lta]
    · rw [Set.indicator_of_notMem ht, norm_zero]
      exact norm_nonneg _
  have hHt_lta_per : Idele.Periodic (I_lt_a.indicator H_tilde) := by
    intro t x
    have hp := mirabolicTheta_periodic (vecFourier (Fin n) K Φ) (Gn.tinv g)
    have hmc : Idele.moduleCharacter (t * Idele.diag x) = Idele.moduleCharacter t := by
      rw [map_mul, Idele.moduleCharacter_diag, mul_one]
    have hHt_per : H_tilde (t * Idele.diag x) = H_tilde t := by
      dsimp only [H_tilde, G]
      have hinv1 : (t * Idele.diag x)⁻¹ = t⁻¹ * Idele.diag x⁻¹ := by
        rw [_root_.mul_inv_rev, mul_comm, map_inv]
      rw [hinv1, ← mul_assoc, hp, hp]
    by_cases ht : t ∈ I_lt_a
    · have htx : t * Idele.diag x ∈ I_lt_a := by simpa [I_lt_a, hmc] using ht
      rw [Set.indicator_of_mem htx, Set.indicator_of_mem ht, hHt_per]
    · have htx : t * Idele.diag x ∉ I_lt_a := by simpa [I_lt_a, hmc] using ht
      rw [Set.indicator_of_notMem htx, Set.indicator_of_notMem ht]
  have hHt_shift_eq : (fun t => I_lt_a.indicator H_tilde (a₀ * t)) =
      I_lt.indicator (fun t => H_tilde (a₀ * t)) := by
    funext t
    have hiff : a₀ * t ∈ I_lt_a ↔ t ∈ I_lt := by
      change Idele.moduleCharacter (a₀ * t) < Idele.moduleCharacter a₀ ↔
        Idele.moduleCharacter t < 1
      rw [map_mul]
      exact ⟨fun h => (mul_lt_iff_lt_one_right ha₀_pos).mp h,
        fun h => (mul_lt_iff_lt_one_right ha₀_pos).mpr h⟩
    by_cases ht : t ∈ I_lt
    · rw [Set.indicator_of_mem (hiff.mpr ht), Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem (mt hiff.mp ht), Set.indicator_of_notMem ht]
  obtain ⟨hHt_sh_int0, hHt_sh_val0⟩ := Idele.Periodic.shift hHt_lta_per a₀
  have hHt_sh_int : Integrable (I_lt.indicator (fun t => H_tilde (a₀ * t)))
      (Idele.classSlice K) := by
    rw [← hHt_shift_eq]
    exact hHt_sh_int0.mpr hHt_lta_int
  have hHt_lt_diff : Integrable (I_lt.indicator (fun t => H_tilde t - H_tilde (a₀ * t)))
      (Idele.classSlice K) ∧
      (∫ t, I_lt.indicator (fun u => H_tilde u - H_tilde (a₀ * u)) t ∂Idele.classSlice K) =
        -(∫ t, (ideleShell a₀).indicator H_tilde t ∂Idele.classSlice K) := by
    have hpt1 : I_lt.indicator (fun u => H_tilde u - H_tilde (a₀ * u)) =
        fun t => I_lt.indicator H_tilde t - I_lt.indicator (fun u => H_tilde (a₀ * u)) t := by
      funext t
      by_cases ht : t ∈ I_lt <;> simp [ht]
    have hpt2 : (fun t => I_lt.indicator H_tilde t - I_lt_a.indicator H_tilde t) =
        fun t => -((ideleShell a₀).indicator H_tilde t) := by
      funext t
      by_cases h1 : Idele.moduleCharacter t < 1
      · have hm_lt : t ∈ I_lt := h1
        have hm_lta : t ∈ I_lt_a := lt_trans h1 ha₀_gt1
        have hm_nsh : t ∉ ideleShell a₀ := fun h => (not_le.mpr h1) h.1
        rw [Set.indicator_of_mem hm_lt, Set.indicator_of_mem hm_lta,
          Set.indicator_of_notMem hm_nsh, sub_self, neg_zero]
      · have h1' : 1 ≤ Idele.moduleCharacter t := not_lt.mp h1
        have hm_nlt : t ∉ I_lt := h1
        by_cases h2 : Idele.moduleCharacter t < Idele.moduleCharacter a₀
        · have hm_lta : t ∈ I_lt_a := h2
          have hm_sh : t ∈ ideleShell a₀ := ⟨h1', h2⟩
          rw [Set.indicator_of_notMem hm_nlt, Set.indicator_of_mem hm_lta,
            Set.indicator_of_mem hm_sh, zero_sub]
        · have hm_nlta : t ∉ I_lt_a := h2
          have hm_nsh : t ∉ ideleShell a₀ := fun h => h2 h.2
          rw [Set.indicator_of_notMem hm_nlt, Set.indicator_of_notMem hm_nlta,
            Set.indicator_of_notMem hm_nsh, sub_zero, neg_zero]
    refine ⟨by rw [hpt1]; exact hHt_lt_int.sub hHt_sh_int, ?_⟩
    rw [hpt1, integral_sub hHt_lt_int hHt_sh_int, ← hHt_shift_eq, hHt_sh_val0,
      ← integral_sub hHt_lt_int hHt_lta_int, hpt2, integral_neg]
  have hshell_H_int : Integrable ((ideleShell a₀).indicator H) (Idele.classSlice K) := by
    refine hH_ge_int.mono (hH_meas.aestronglyMeasurable.indicator (measurableSet_ideleShell a₀))
      (.of_forall fun t => ?_)
    by_cases ht : t ∈ ideleShell a₀
    · have ht_ge : t ∈ I_ge := ht.1
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht_ge]
    · rw [Set.indicator_of_notMem ht, norm_zero]; exact norm_nonneg _
  have hshell_Ht_int : Integrable ((ideleShell a₀).indicator H_tilde) (Idele.classSlice K) := by
    refine hHt_lta_int.mono (hHt_meas.aestronglyMeasurable.indicator (measurableSet_ideleShell a₀))
      (.of_forall fun t => ?_)
    by_cases ht : t ∈ ideleShell a₀
    · have ht_lta : t ∈ I_lt_a := ht.2
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht_lta]
    · rw [Set.indicator_of_notMem ht, norm_zero]; exact norm_nonneg _
  have hdecomp : (fun t => H t - H (a₀ * t)) =
      fun t => I_ge.indicator (fun u => H u - H (a₀ * u)) t +
        D * I_lt.indicator (fun u => H_tilde u - H_tilde (a₀ * u)) t := by
    funext t
    by_cases h1 : 1 ≤ Idele.moduleCharacter t
    · have hm_ge : t ∈ I_ge := h1
      have hm_nlt : t ∉ I_lt := not_lt.mpr h1
      rw [Set.indicator_of_mem hm_ge, Set.indicator_of_notMem hm_nlt, mul_zero, add_zero]
    · have hm_nge : t ∉ I_ge := h1
      have hm_lt : t ∈ I_lt := not_le.mp h1
      rw [Set.indicator_of_notMem hm_nge, Set.indicator_of_mem hm_lt, zero_add, hH_sub_eq t]
  have hzeta_val : mirabolicZeta n (mirabolicCentered n F a₀) 1 1 =
      D * (1 - A⁻¹) * ((Idele.classSlice K).real (ideleShell a₀) : ℂ) *
        vecFourier (Fin n) K Φ 0 := by
    unfold mirabolicZeta Thesis.Tate.zeta
    rw [htw_eq, hdecomp,
      integral_add hH_ge_diff.1 (hHt_lt_diff.1.const_mul D),
      integral_const_mul, hH_ge_diff.2, hHt_lt_diff.2, mul_neg, ← sub_eq_add_neg,
      ← integral_const_mul, ← integral_sub hshell_H_int (hshell_Ht_int.const_mul D)]
    have hshell_pt : (fun t => (ideleShell a₀).indicator H t -
        D * (ideleShell a₀).indicator H_tilde t) =
        (ideleShell a₀).indicator (fun _ => D * (1 - A⁻¹) * vecFourier (Fin n) K Φ 0) := by
      funext t
      by_cases ht : t ∈ ideleShell a₀
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, Set.indicator_of_mem ht,
          hpoiss_diff t]
      · simp [ht]
    rw [hshell_pt, integral_indicator (measurableSet_ideleShell a₀),
      setIntegral_const, Complex.real_smul]
    ring
  unfold mirabolicCompletedNum
  rw [hzeta_val, Complex.cpow_one]
  have hD_cancel : (((Global.determinantModulus _ _) g : ℝ) : ℂ) * D = 1 :=
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr
      (determinantModulus_pos g).ne')
  have hA_eq : A = ((Real.exp 1 ^ n : ℝ) : ℂ) := by
    dsimp only [A]
    rw [ha₀_mod]
  rw [hA_eq]
  calc (((Global.determinantModulus _ _) g : ℝ) : ℂ) *
          (D * (1 - ((Real.exp 1 ^ n : ℝ) : ℂ)⁻¹) *
            ((Idele.classSlice K).real (ideleShell a₀) : ℂ) * vecFourier (Fin n) K Φ 0)
      = ((((Global.determinantModulus _ _) g : ℝ) : ℂ) * D) *
          ((1 - ((Real.exp 1 ^ n : ℝ) : ℂ)⁻¹) *
            ((Idele.classSlice K).real (ideleShell a₀) : ℂ) * vecFourier (Fin n) K Φ 0) := by
        ring
    _ = (1 - ((Real.exp 1 ^ n : ℝ) : ℂ)⁻¹) *
          ((Idele.classSlice K).real (ideleShell a₀) : ℂ) * vecFourier (Fin n) K Φ 0 := by
        rw [hD_cancel, one_mul]

/-- Exact value and derivative of `mirabolicDenom n 1 (mirabolicBaseIdele K)` at `s = 1`. -/
theorem hasDerivAt_mirabolicDenom_one_at_one {K : Type*} [Field K] [NumberField K] (n : ℕ) :
    mirabolicDenom n (1 : CFT.Hecke K) (mirabolicBaseIdele K) 1 = 0 ∧
      HasDerivAt (mirabolicDenom n (1 : CFT.Hecke K) (mirabolicBaseIdele K))
        ((1 - ((Real.exp 1 ^ n : ℝ) : ℂ)⁻¹) * (n : ℂ)) 1 := by
  let a₀ := mirabolicBaseIdele K
  have ha₀_mod : Idele.moduleCharacter a₀ = Real.exp 1 := mirabolicBaseIdele_moduleCharacter K
  have hdelta_exp : ∀ w : ℂ,
      Thesis.Tate.delta (1 : CFT.Hecke K) a₀ w = 1 - Complex.exp (-w) := by
    intro w
    unfold Thesis.Tate.delta
    rw [CFT.Hecke.zetaTwist_apply, CFT.Hecke.one_apply, OneMemClass.coe_one,
      one_mul, map_inv, ha₀_mod,
      mirabolicReal_cpow_eq_exp (inv_pos.mpr (Real.exp_pos 1)),
      Real.log_inv, Real.log_exp, Complex.ofReal_neg, Complex.ofReal_one]
    congr 2
    ring
  have hden_eq : mirabolicDenom n (1 : CFT.Hecke K) a₀ =
      fun s : ℂ => (1 - Complex.exp (-((n : ℂ) * s))) *
        (1 - Complex.exp (-((n : ℂ) * (s - 1)))) := by
    funext s
    unfold mirabolicDenom Thesis.Tate.denomWeight
    rw [hdelta_exp, hdelta_exp]
  have hexp_neg_n : Complex.exp (-((n : ℂ) * 1)) = ((Real.exp 1 ^ n : ℝ) : ℂ)⁻¹ := by
    rw [mul_one]
    have h1 : (-(n : ℂ)) = ((-(n : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [h1, ← Complex.ofReal_exp, Real.exp_neg, ← Complex.ofReal_inv]
    congr 2
    rw [← Real.exp_nat_mul, mul_one]
  refine ⟨?_, ?_⟩
  · rw [hden_eq]
    simp
  · rw [hden_eq]
    have hd1 : HasDerivAt (fun s : ℂ => 1 - Complex.exp (-((n : ℂ) * s)))
        (0 - Complex.exp (-((n : ℂ) * 1)) * (-((n : ℂ) * 1))) 1 := by
      have hlin : HasDerivAt (fun s : ℂ => -((n : ℂ) * s)) (-((n : ℂ) * 1)) 1 :=
        ((hasDerivAt_id (1 : ℂ)).const_mul (n : ℂ)).neg
      exact (hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub (hlin.cexp)
    have hd2 : HasDerivAt (fun s : ℂ => 1 - Complex.exp (-((n : ℂ) * (s - 1))))
        (n : ℂ) 1 := by
      have hlin : HasDerivAt (fun s : ℂ => -((n : ℂ) * (s - 1))) (-((n : ℂ) * 1)) 1 :=
        (((hasDerivAt_id (1 : ℂ)).sub_const (1 : ℂ)).const_mul (n : ℂ)).neg
      have hraw := (hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub (hlin.cexp)
      convert hraw using 1
      simp
    have hmul := hd1.mul hd2
    convert hmul using 1
    rw [hexp_neg_n]
    simp

/-- Constant residue formula for the global rank-`n` Mirabolic Eisenstein series at `s = 1`:
`lim_{s → 1, s ≠ 1} (s - 1) E(g; Φ, 1, s) = (μ(ideleShell a₀) / n) · Φ̂(0)`. -/
theorem mirabolicEisenstein_residue_tendsto_at_one {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 1 ≤ n) {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (g : AdelicGL n K) :
    Tendsto (fun s : ℂ => (s - 1) * mirabolicEisenstein Φ 1 g s) (𝓝[≠] (1 : ℂ))
      (𝓝 ((((Idele.classSlice K).real (ideleShell (mirabolicBaseIdele K)) / (n : ℝ) : ℝ) : ℂ) *
        vecFourier (Fin n) K Φ 0)) := by
  let a₀ := mirabolicBaseIdele K
  have ha₀_ne : Idele.moduleCharacter a₀ ≠ 1 :=
    (one_lt_mirabolicBaseIdele_moduleCharacter K).ne'
  obtain ⟨hden1, hden_deriv⟩ := hasDerivAt_mirabolicDenom_one_at_one (K := K) n
  have h1_sub_ne : (1 - ((Real.exp 1 ^ n : ℝ) : ℂ)⁻¹) ≠ 0 := by
    have hlt : (Real.exp 1 ^ n)⁻¹ < (1 : ℝ) := by
      refine inv_lt_one_of_one_lt₀ ?_
      exact one_lt_pow₀ (Real.one_lt_exp_iff.mpr zero_lt_one) (by omega)
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.one_re, ← Complex.ofReal_inv, Complex.ofReal_re,
      Complex.zero_re] at hre
    linarith
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hderiv_ne : (1 - ((Real.exp 1 ^ n : ℝ) : ℂ)⁻¹) * (n : ℂ) ≠ 0 :=
    mul_ne_zero h1_sub_ne hn_ne
  have hslope : Tendsto (fun s : ℂ => mirabolicDenom n 1 a₀ s / (s - 1)) (𝓝[≠] (1 : ℂ))
      (𝓝 ((1 - ((Real.exp 1 ^ n : ℝ) : ℂ)⁻¹) * (n : ℂ))) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp hden_deriv
    refine hs.congr' (eventually_nhdsWithin_iff.mpr (.of_forall fun s _ => ?_))
    dsimp only [a₀]
    simp [slope_def_field, hden1]
  have hnum_tend : Tendsto (mirabolicCompletedNum Φ 1 g a₀) (𝓝[≠] (1 : ℂ))
      (𝓝 ((1 - ((Real.exp 1 ^ n : ℝ) : ℂ)⁻¹) *
        ((Idele.classSlice K).real (ideleShell a₀) : ℂ) * vecFourier (Fin n) K Φ 0)) := by
    rw [← mirabolicCompletedNum_one_at_one hΦ g]
    exact (analyticAt_mirabolicCompletedNum hΦ 1 g a₀ 1).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hquot_tend := hnum_tend.div hslope hderiv_ne
  have hval_eq :
      ((1 - ((Real.exp 1 ^ n : ℝ) : ℂ)⁻¹) *
          ((Idele.classSlice K).real (ideleShell a₀) : ℂ) * vecFourier (Fin n) K Φ 0) /
        ((1 - ((Real.exp 1 ^ n : ℝ) : ℂ)⁻¹) * (n : ℂ)) =
      (((Idele.classSlice K).real (ideleShell a₀) / (n : ℝ) : ℝ) : ℂ) *
        vecFourier (Fin n) K Φ 0 := by
    rw [Complex.ofReal_div, Complex.ofReal_natCast, mul_assoc (1 - ((Real.exp 1 ^ n : ℝ) : ℂ)⁻¹),
      mul_div_mul_left _ _ h1_sub_ne, div_mul_eq_mul_div]
  rw [hval_eq] at hquot_tend
  have hev_eis := mirabolicEisenstein_eventuallyEq_raw hn hΦ 1 g ha₀_ne 1
  have hev_fn : (fun s : ℂ =>
      mirabolicCompletedNum Φ 1 g a₀ s / (mirabolicDenom n 1 a₀ s / (s - 1))) =ᶠ[𝓝[≠] (1 : ℂ)]
      fun s : ℂ => (s - 1) * mirabolicEisenstein Φ 1 g s := by
    refine hev_eis.mono fun s hs => ?_
    dsimp only
    by_cases hsub : s - 1 = 0
    · rw [hsub, zero_mul, div_zero, div_zero]
    · rw [hs]
      unfold mirabolicRaw
      rw [div_div_eq_mul_div, mul_comm _ (s - 1), mul_div_assoc]
  exact hquot_tend.congr' hev_fn

/-- Exact simple pole (`meromorphicOrderAt = -1`) of `mirabolicEisenstein Φ 1 g` at `s = 1`
with strictly nonvanishing residue whenever `Φ̂(0) ≠ 0`. -/
theorem mirabolicEisenstein_meromorphicOrderAt_one {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 1 ≤ n) {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (hΦ_hat0 : vecFourier (Fin n) K Φ 0 ≠ 0) (g : AdelicGL n K) :
    ((((Idele.classSlice K).real (ideleShell (mirabolicBaseIdele K)) / (n : ℝ) : ℝ) : ℂ) *
        vecFourier (Fin n) K Φ 0) ≠ 0 ∧
      meromorphicOrderAt (mirabolicEisenstein Φ 1 g) 1 = (-1 : ℤ) := by
  let R : ℂ :=
    (((Idele.classSlice K).real (ideleShell (mirabolicBaseIdele K)) / (n : ℝ) : ℝ) : ℂ) *
      vecFourier (Fin n) K Φ 0
  have hvol_pos : 0 < (Idele.classSlice K).real (ideleShell (mirabolicBaseIdele K)) :=
    (ideleShell_measure_pos_and_lt_top (one_lt_mirabolicBaseIdele_moduleCharacter K)).2.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
  have hR_ne : R ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hvol_pos hn_pos).ne') hΦ_hat0
  refine ⟨hR_ne, ?_⟩
  have htend := mirabolicEisenstein_residue_tendsto_at_one hn hΦ g
  have hnf := mirabolicEisenstein_meromorphicNFOn Φ 1 g (Set.mem_univ (1 : ℂ))
  have hnhds : Filter.NeBot (𝓝[≠] (1 : ℂ)) := inferInstance
  rcases hnf with hzero | ⟨m, g_reg, hg_an, hg_ne, hgev⟩
  · exfalso
    have h0_tend : Tendsto (fun s : ℂ => (s - 1) * mirabolicEisenstein Φ 1 g s)
        (𝓝[≠] (1 : ℂ)) (𝓝 (0 : ℂ)) := by
      refine tendsto_const_nhds.congr' ?_
      refine (Filter.Eventually.filter_mono nhdsWithin_le_nhds hzero).mono fun s hs => ?_
      change (0 : ℂ) = (s - 1) * mirabolicEisenstein Φ 1 g s
      rw [show mirabolicEisenstein Φ 1 g s = 0 from hs, mul_zero]
    exact hR_ne (tendsto_nhds_unique htend h0_tend)
  · have hm_eq : m = -1 := by
      by_cases hm_nonneg : 0 ≤ m
      · exfalso
        lift m to ℕ using hm_nonneg
        have hsub_tend : Tendsto (fun s : ℂ => (s - 1) ^ (m + 1) * g_reg s)
            (𝓝[≠] (1 : ℂ)) (𝓝 (0 : ℂ)) := by
          have hc : ContinuousAt (fun s : ℂ => (s - 1) ^ (m + 1) * g_reg s) 1 :=
            ((continuousAt_id.sub continuousAt_const).pow (m + 1)).mul hg_an.continuousAt
          have hval : ((1 : ℂ) - 1) ^ (m + 1) * g_reg 1 = 0 := by simp
          simpa [hval] using hc.tendsto.mono_left nhdsWithin_le_nhds
        have hev_m : (fun s : ℂ => (s - 1) ^ (m + 1) * g_reg s) =ᶠ[𝓝[≠] (1 : ℂ)]
            fun s : ℂ => (s - 1) * mirabolicEisenstein Φ 1 g s := by
          refine (Filter.Eventually.filter_mono nhdsWithin_le_nhds hgev).mono fun s hs => ?_
          dsimp only
          have hs' : mirabolicEisenstein Φ 1 g s = (s - 1) ^ (m : ℤ) * g_reg s := hs
          rw [hs', zpow_natCast, pow_succ', mul_assoc]
        exact hR_ne (tendsto_nhds_unique htend (hsub_tend.congr' hev_m))
      · by_cases hm_neg1 : m = -1
        · exact hm_neg1
        · exfalso
          have hm_le_neg2 : m ≤ -2 := by omega
          let k : ℕ := (-m - 1).toNat
          have hk_cast : (k : ℤ) = -m - 1 := Int.toNat_of_nonneg (by omega)
          have hk_ne0 : k ≠ 0 := by
            intro hk0
            rw [hk0] at hk_cast
            omega
          have hpow_zero : Tendsto (fun s : ℂ => (s - 1) ^ k) (𝓝[≠] (1 : ℂ)) (𝓝 (0 : ℂ)) := by
            have hc : ContinuousAt (fun s : ℂ => (s - 1) ^ k) 1 :=
              (continuousAt_id.sub continuousAt_const).pow k
            have hval : ((1 : ℂ) - 1) ^ k = 0 := by
              rw [sub_self]
              exact zero_pow hk_ne0
            have ht : Tendsto (fun s : ℂ => (s - 1) ^ k) (𝓝[≠] (1 : ℂ)) (𝓝 (((1 : ℂ) - 1) ^ k)) :=
              hc.tendsto.mono_left nhdsWithin_le_nhds
            rwa [hval] at ht
          have hprod_zero : Tendsto
              (fun s : ℂ => (s - 1) ^ k * ((s - 1) * mirabolicEisenstein Φ 1 g s))
              (𝓝[≠] (1 : ℂ)) (𝓝 (0 : ℂ)) := by
            simpa using hpow_zero.mul htend
          have hev_g : (fun s : ℂ => (s - 1) ^ k * ((s - 1) * mirabolicEisenstein Φ 1 g s)) =ᶠ[𝓝[≠] (1 : ℂ)]
              g_reg := by
            refine (eventually_mem_nhdsWithin.and
              (Filter.Eventually.filter_mono nhdsWithin_le_nhds hgev)).mono fun s ⟨hs_ne, hs_ev⟩ => ?_
            dsimp only
            have hsub_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne
            have hs' : mirabolicEisenstein Φ 1 g s = (s - 1) ^ m * g_reg s := hs_ev
            rw [hs', ← mul_assoc, ← mul_assoc, ← zpow_natCast (s - 1) k, hk_cast]
            have hz : (s - 1) ^ (-m - 1) * (s - 1) * (s - 1) ^ m = 1 := by
              rw [← zpow_add_one₀ hsub_ne, sub_add_cancel, ← zpow_add₀ hsub_ne,
                neg_add_cancel, zpow_zero]
            rw [hz, one_mul]
          have hg_tend : Tendsto g_reg (𝓝[≠] (1 : ℂ)) (𝓝 (g_reg 1)) :=
            hg_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          exact hg_ne (tendsto_nhds_unique (hg_tend.congr' hev_g.symm) hprod_zero)
    subst hm_eq
    have hmero : MeromorphicAt (mirabolicEisenstein Φ 1 g) 1 :=
      (mirabolicEisenstein_meromorphicNFOn Φ 1 g (Set.mem_univ (1 : ℂ))).meromorphicAt
    rw [meromorphicOrderAt_eq_int_iff hmero]
    exact ⟨g_reg, hg_an, hg_ne, Filter.Eventually.filter_mono nhdsWithin_le_nhds hgev⟩


/-- At zero the functional equation gives the opposite scalar residue times the value
of the original test at the origin, with precisely the same idèlic measure. -/
theorem mirabolicEisenstein_residue_tendsto_at_zero {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 1 ≤ n) {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (g : AdelicGL n K) :
    Tendsto (fun s : ℂ => s * mirabolicEisenstein Φ 1 g s) (𝓝[≠] (0 : ℂ))
      (𝓝 (-((((Idele.classSlice K).real (ideleShell (mirabolicBaseIdele K)) / (n : ℝ) : ℝ) : ℂ) *
        Φ 0))) := by
  have hsub : Tendsto (fun s : ℂ => 1 - s) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun z : ℂ => 1-z) := continuous_const.sub continuous_id
      simpa only [sub_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_iff.mpr (.of_forall fun z hz => by simpa using hz)
  have h := ((mirabolicEisenstein_residue_tendsto_at_one hn (vecFourier_mem hΦ) (Gn.tinv g)).comp hsub).neg
  rw [vecFourier_inversion hΦ] at h
  simp only [neg_zero] at h
  refine h.congr' (.of_forall fun s => ?_)
  simp only [Function.comp_apply]
  rw [mirabolicEisenstein_functional_equation hn hΦ 1 g s, inv_one]
  ring

end TruthMines.Core.NumberTheory.Automorphic.Global
