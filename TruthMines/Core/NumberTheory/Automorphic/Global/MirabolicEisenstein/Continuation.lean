/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.MirabolicEisenstein.Mellin
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson.Translated
public import TruthMines.Core.NumberTheory.Automorphic.Global.ConstantTerm
public import TruthMines.Core.NumberTheory.Arith.Thesis.Zeta
public import TruthMines.Core.NumberTheory.Arith.Thesis.Standard
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Group.LIntegral

/-! # Analytic continuation and the entire centered numerator

Recovered from the number-field mirabolic Eisenstein development. The adelic
determinant modulus and scalar center below are the canonical Core and Mathlib ones. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Topology MeasureTheory MeasureTheory.Measure Set Matrix NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical BigOperators NNReal ENNReal Pointwise RestrictedProduct SchwartzMap

namespace TruthMines.Core.NumberTheory.Automorphic
/-- Constant-free Poisson symmetry of the double-difference Mirabolic theta series:
`(mirabolicCentered n Θ(Φ, g) a)(t) = (|t|^n |det g|)⁻¹ (mirabolicCentered n Θ(Φ̂, (g⁻¹)ᵀ) a⁻¹)(t⁻¹)`. -/
theorem mirabolicCentered_poisson {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (g : AdelicGL n K) (a t : Idele K) :
    mirabolicCentered n (mirabolicTheta Φ g) a t =
      (((Idele.moduleCharacter t) ^ n * (Global.determinantModulus _ _) g : ℝ) : ℂ)⁻¹ *
        mirabolicCentered n (mirabolicTheta (vecFourier (Fin n) K Φ) (glContragredient g))
          a⁻¹ t⁻¹ := by
  let F := mirabolicTheta Φ g
  let G := mirabolicTheta (vecFourier (Fin n) K Φ) (glContragredient g)
  let u₀ := Φ 0
  let v₀ := vecFourier (Fin n) K Φ 0
  let D : ℂ := (((Global.determinantModulus _ _) g : ℝ) : ℂ)⁻¹
  let A : ℂ := (((Idele.moduleCharacter a) ^ n : ℝ) : ℂ)
  let T : ℂ := (((Idele.moduleCharacter t) ^ n : ℝ) : ℂ)
  have hA_ne : A ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos (Idele.moduleCharacter_pos a) n).ne'
  have hT_ne : T ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos (Idele.moduleCharacter_pos t) n).ne'
  have hp : ∀ w : Idele K,
      F w = (((Idele.moduleCharacter w) ^ n : ℝ) : ℂ)⁻¹ * D * (G w⁻¹ + v₀) - u₀ := by
    intro w
    have h1 := mirabolicTheta_poisson hΦ g w
    have h2 : (((Idele.moduleCharacter w) ^ n * (Global.determinantModulus _ _) g : ℝ) : ℂ)⁻¹ =
        (((Idele.moduleCharacter w) ^ n : ℝ) : ℂ)⁻¹ * D := by
      rw [Complex.ofReal_mul, mul_inv]
    rw [h2] at h1
    exact eq_sub_of_add_eq h1
  have hmc_at : (((Idele.moduleCharacter (a * t)) ^ n : ℝ) : ℂ) = A * T := by
    rw [map_mul, mul_pow, Complex.ofReal_mul]
  have hmc_a2t : (((Idele.moduleCharacter (a * (a * t))) ^ n : ℝ) : ℂ) = A * (A * T) := by
    rw [map_mul, map_mul, mul_pow, mul_pow, Complex.ofReal_mul, Complex.ofReal_mul]
  have hmc_ainv : (((Idele.moduleCharacter a⁻¹) ^ n : ℝ) : ℂ) = A⁻¹ := by
    rw [map_inv, inv_pow, Complex.ofReal_inv]
  have hinv1 : (a * t)⁻¹ = a⁻¹ * t⁻¹ := by
    rw [_root_.mul_inv_rev, mul_comm]
  have hinv2 : (a * (a * t))⁻¹ = a⁻¹ * (a⁻¹ * t⁻¹) := by
    rw [_root_.mul_inv_rev, _root_.mul_inv_rev, mul_comm (t⁻¹ * a⁻¹) a⁻¹,
      mul_comm t⁻¹ a⁻¹]
  change (F t - 1 * F (a * t)) - A * (F (a * t) - 1 * F (a * (a * t))) =
    (((Idele.moduleCharacter t) ^ n * (Global.determinantModulus _ _) g : ℝ) : ℂ)⁻¹ *
      ((G t⁻¹ - 1 * G (a⁻¹ * t⁻¹)) -
        (((Idele.moduleCharacter a⁻¹) ^ n : ℝ) : ℂ) *
          (G (a⁻¹ * t⁻¹) - 1 * G (a⁻¹ * (a⁻¹ * t⁻¹))))
  have hfac : (((Idele.moduleCharacter t) ^ n * (Global.determinantModulus _ _) g : ℝ) : ℂ)⁻¹ = T⁻¹ * D := by
    rw [Complex.ofReal_mul, mul_inv]
  rw [hfac, hmc_ainv, hp t, hp (a * t), hp (a * (a * t)), hmc_at, hmc_a2t, hinv1, hinv2]
  dsimp only [T] at hT_ne ⊢
  field_simp [hA_ne, hT_ne]
  ring
/-- Rapid decay at both `|t| → ∞` and `|t| → 0` makes the centered Mirabolic zeta integrand
integrable on `Idele.classSlice K` for **every** `s ∈ ℂ`. -/
theorem integrable_mirabolicCentered_twist {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (χ : CFT.Hecke K) (g : AdelicGL n K) (a : Idele K) (s : ℂ) :
    Integrable (Thesis.Tate.twist (mirabolicCentered n (mirabolicTheta Φ g) a)
      (χ ^ n) ((n : ℂ) * s)) (Idele.classSlice K) := by
  let ha := Idele.moduleCharacter a
  have ha_pos : 0 < ha := Idele.moduleCharacter_pos a
  let R : ℝ := max 1 (max ha⁻¹ (ha ^ 2)⁻¹)
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  let r : ℝ := (max 1 (max ha (ha ^ 2)))⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hr_le1 : r ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)
  have hr_le_R : r ≤ R := le_trans hr_le1 hR_ge1
  have h_large_decay : ∀ {Ψ : (Fin n → Adele K) → ℂ}, Ψ ∈ SchwartzBruhat (Fin n) K →
      ∀ (h : AdelicGL n K) (b : Idele K) (M : ℕ),
        ∃ C ≥ 0, ∀ u : Idele K,
          max 1 (max (Idele.moduleCharacter b)⁻¹ ((Idele.moduleCharacter b) ^ 2)⁻¹) ≤
            Idele.moduleCharacter u →
          ‖mirabolicCentered n (mirabolicTheta Ψ h) b u‖ ≤
            C * ((Idele.moduleCharacter u) ^ M)⁻¹ := by
    intro Ψ hΨ h b M
    obtain ⟨C₀, hC₀_nn, hbd⟩ := mirabolicTheta_rapid_decay_ge_one hΨ h M
    let hb := Idele.moduleCharacter b
    have hb_pos : 0 < hb := Idele.moduleCharacter_pos b
    let C_tot : ℝ := C₀ * (1 + (1 + hb ^ n) * (hb ^ M)⁻¹ + hb ^ n * ((hb ^ 2) ^ M)⁻¹)
    refine ⟨C_tot, by positivity, fun u hu => ?_⟩
    have hu_pos : 0 < Idele.moduleCharacter u := Idele.moduleCharacter_pos u
    have hu1 : 1 ≤ Idele.moduleCharacter u := le_trans (le_max_left _ _) hu
    have hbu1 : 1 ≤ Idele.moduleCharacter (b * u) := by
      rw [map_mul]
      have h1 : hb⁻¹ ≤ Idele.moduleCharacter u :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hu)
      exact (inv_le_iff_one_le_mul₀' hb_pos).mp h1
    have hb2u1 : 1 ≤ Idele.moduleCharacter (b * (b * u)) := by
      rw [map_mul, map_mul, ← mul_assoc, ← sq]
      have h1 : (hb ^ 2)⁻¹ ≤ Idele.moduleCharacter u :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hu)
      exact (inv_le_iff_one_le_mul₀' (pow_pos hb_pos 2)).mp h1
    have h0 := hbd u hu1
    have h1 := hbd (b * u) hbu1
    have h2 := hbd (b * (b * u)) hb2u1
    have hmc_bu : Idele.moduleCharacter (b * u) = hb * Idele.moduleCharacter u := map_mul _ _ _
    have hmc_b2u : Idele.moduleCharacter (b * (b * u)) = hb ^ 2 * Idele.moduleCharacter u := by
      rw [map_mul, map_mul, ← mul_assoc, ← sq]
    rw [hmc_bu, mul_pow, mul_inv] at h1
    rw [hmc_b2u, mul_pow, mul_inv] at h2
    have hcent_eq : mirabolicCentered n (mirabolicTheta Ψ h) b u =
        mirabolicTheta Ψ h u -
          ((1 + hb ^ n : ℝ) : ℂ) * mirabolicTheta Ψ h (b * u) +
          ((hb ^ n : ℝ) : ℂ) * mirabolicTheta Ψ h (b * (b * u)) := by
      unfold mirabolicCentered Thesis.Tate.diff
      push_cast
      ring
    rw [hcent_eq]
    calc ‖mirabolicTheta Ψ h u -
            ((1 + hb ^ n : ℝ) : ℂ) * mirabolicTheta Ψ h (b * u) +
            ((hb ^ n : ℝ) : ℂ) * mirabolicTheta Ψ h (b * (b * u))‖
        ≤ ‖mirabolicTheta Ψ h u -
            ((1 + hb ^ n : ℝ) : ℂ) * mirabolicTheta Ψ h (b * u)‖ +
            ‖((hb ^ n : ℝ) : ℂ) * mirabolicTheta Ψ h (b * (b * u))‖ := norm_add_le _ _
      _ ≤ ‖mirabolicTheta Ψ h u‖ +
            ‖((1 + hb ^ n : ℝ) : ℂ) * mirabolicTheta Ψ h (b * u)‖ +
            ‖((hb ^ n : ℝ) : ℂ) * mirabolicTheta Ψ h (b * (b * u))‖ :=
          add_le_add_left (norm_sub_le _ _) _
      _ = ‖mirabolicTheta Ψ h u‖ +
            (1 + hb ^ n) * ‖mirabolicTheta Ψ h (b * u)‖ +
            hb ^ n * ‖mirabolicTheta Ψ h (b * (b * u))‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      _ ≤ C₀ * ((Idele.moduleCharacter u) ^ M)⁻¹ +
            (1 + hb ^ n) * (C₀ * ((hb ^ M)⁻¹ * ((Idele.moduleCharacter u) ^ M)⁻¹)) +
            hb ^ n * (C₀ * (((hb ^ 2) ^ M)⁻¹ * ((Idele.moduleCharacter u) ^ M)⁻¹)) := by
          refine add_le_add (add_le_add h0 ?_) ?_
          · exact mul_le_mul_of_nonneg_left h1 (by positivity)
          · exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = C_tot * ((Idele.moduleCharacter u) ^ M)⁻¹ := by
          dsimp only [C_tot]
          ring
  obtain ⟨M_lg, hM_lg⟩ := exists_nat_gt ((n : ℝ) * s.re + 1)
  obtain ⟨M_sm, hM_sm⟩ := exists_nat_gt ((n : ℝ) - (n : ℝ) * s.re + 1)
  obtain ⟨C_lg, hC_lg_nn, hbd_lg⟩ := h_large_decay hΦ g a M_lg
  obtain ⟨C_sm0, hC_sm0_nn, hbd_sm0⟩ :=
    h_large_decay (vecFourier_mem hΦ) (glContragredient g) a⁻¹ M_sm
  obtain ⟨B_le, hB_le_nn, hth_le⟩ := mirabolicTheta_bound_le_one hΦ g
  obtain ⟨B_ge, hB_ge_nn, hth_ge⟩ := mirabolicTheta_rapid_decay_ge_one hΦ g 0
  have htheta_mid : ∀ w : Idele K,
      ‖mirabolicTheta Φ g w‖ ≤ B_le * ((Idele.moduleCharacter w) ^ n)⁻¹ + B_ge := by
    intro w
    rcases le_total (Idele.moduleCharacter w) 1 with hw | hw
    · linarith [hth_le w hw]
    · have h1 : ‖mirabolicTheta Φ g w‖ ≤ B_ge := by simpa using hth_ge w hw
      have h2 : 0 ≤ B_le * ((Idele.moduleCharacter w) ^ n)⁻¹ :=
        mul_nonneg hB_le_nn (inv_nonneg.mpr (pow_pos (Idele.moduleCharacter_pos w) n).le)
      linarith
  let r_min : ℝ := min r (min (ha * r) (ha ^ 2 * r))
  have hr_min_pos : 0 < r_min :=
    lt_min hr_pos (lt_min (mul_pos ha_pos hr_pos) (mul_pos (pow_pos ha_pos 2) hr_pos))
  let C_mid_th : ℝ := B_le * (r_min ^ n)⁻¹ + B_ge
  let C_mid0 : ℝ := (2 + 2 * ha ^ n) * C_mid_th
  have hcent_mid : ∀ t : Idele K, r ≤ Idele.moduleCharacter t →
      ‖mirabolicCentered n (mirabolicTheta Φ g) a t‖ ≤ C_mid0 := by
    intro t ht
    have h_lower : ∀ w : Idele K, r_min ≤ Idele.moduleCharacter w →
        ‖mirabolicTheta Φ g w‖ ≤ C_mid_th := by
      intro w hw
      have hw_inv : ((Idele.moduleCharacter w) ^ n)⁻¹ ≤ (r_min ^ n)⁻¹ :=
        inv_anti₀ (pow_pos hr_min_pos n) (pow_le_pow_left₀ hr_min_pos.le hw n)
      exact le_trans (htheta_mid w)
        (add_le_add_left (mul_le_mul_of_nonneg_left hw_inv hB_le_nn) _)
    have ht0 : r_min ≤ Idele.moduleCharacter t := le_trans (min_le_left _ _) ht
    have ht1 : r_min ≤ Idele.moduleCharacter (a * t) := by
      rw [map_mul]
      exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _))
        (mul_le_mul_of_nonneg_left ht ha_pos.le)
    have ht2 : r_min ≤ Idele.moduleCharacter (a * (a * t)) := by
      rw [map_mul, map_mul, ← mul_assoc, ← sq]
      exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _))
        (mul_le_mul_of_nonneg_left ht (pow_pos ha_pos 2).le)
    unfold mirabolicCentered Thesis.Tate.diff
    have hb0 := h_lower t ht0
    have hb1 := h_lower (a * t) ht1
    have hb2 := h_lower (a * (a * t)) ht2
    calc ‖(mirabolicTheta Φ g t - 1 * mirabolicTheta Φ g (a * t)) -
            (((ha ^ n : ℝ) : ℂ)) *
              (mirabolicTheta Φ g (a * t) - 1 * mirabolicTheta Φ g (a * (a * t)))‖
        ≤ (‖mirabolicTheta Φ g t‖ + ‖1 * mirabolicTheta Φ g (a * t)‖) +
            ha ^ n * (‖mirabolicTheta Φ g (a * t)‖ +
              ‖1 * mirabolicTheta Φ g (a * (a * t))‖) := by
          refine le_trans (norm_sub_le _ _) (add_le_add (norm_sub_le _ _) ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_pos ha_pos n).le]
          exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_pos ha_pos n).le
      _ ≤ (C_mid_th + C_mid_th) + ha ^ n * (C_mid_th + C_mid_th) := by
          simp only [one_mul]
          refine add_le_add (add_le_add hb0 hb1)
            (mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) (pow_pos ha_pos n).le)
      _ = C_mid0 := by dsimp only [C_mid0]; ring
  let p_exp : ℝ := (n : ℝ) * s.re - 1
  let K_pow : ℝ := max (r ^ p_exp) (R ^ p_exp)
  have hrpow_ann : ∀ x : ℝ, r ≤ x → x ≤ R → x ^ ((n : ℝ) * s.re) ≤ K_pow * x ^ (1 : ℝ) := by
    intro x hxr hxR
    have hx_pos : 0 < x := lt_of_lt_of_le hr_pos hxr
    have h1 : x ^ ((n : ℝ) * s.re) = x ^ p_exp * x ^ (1 : ℝ) := by
      rw [← Real.rpow_add hx_pos]
      dsimp only [p_exp]
      congr 1
      ring
    rw [h1]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx_pos.le 1)
    rcases le_total 0 p_exp with hp | hp
    · exact le_trans (Real.rpow_le_rpow hx_pos.le hxR hp) (le_max_right _ _)
    · have hneg : 0 ≤ -p_exp := neg_nonneg.mpr hp
      have h2 : x ^ p_exp ≤ r ^ p_exp := by
        rw [← neg_neg p_exp, Real.rpow_neg hx_pos.le, Real.rpow_neg hr_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hr_pos _)
          (Real.rpow_le_rpow hr_pos.le hxr hneg)
      exact le_trans h2 (le_max_left _ _)
  let ε_sm : ℝ := (M_sm : ℝ) + (n : ℝ) * s.re - (n : ℝ)
  have hε_sm_pos : 0 < ε_sm := by dsimp only [ε_sm]; linarith
  let ε_lg : ℝ := (M_lg : ℝ) - (n : ℝ) * s.re
  have hε_lg_pos : 0 < ε_lg := by dsimp only [ε_lg]; linarith
  let C_sm : ℝ := ((Global.determinantModulus _ _) g)⁻¹ * C_sm0
  let C_mid : ℝ := C_mid0 * max K_pow 0
  let S_sm : Set (Idele K) := {t : Idele K | Idele.moduleCharacter t ≤ r}
  let S_ann : Set (Idele K) := {t : Idele K | Idele.moduleCharacter t ≤ R}
  let S_lg : Set (Idele K) := {t : Idele K | R ≤ Idele.moduleCharacter t}
  have hdom : Integrable
      (fun t : Idele K =>
        C_sm * S_sm.indicator (fun u => (Idele.moduleCharacter u) ^ ε_sm) t +
        C_mid * S_ann.indicator (fun u => (Idele.moduleCharacter u) ^ (1 : ℝ)) t +
        C_lg * S_lg.indicator (fun u => (Idele.moduleCharacter u) ^ (-ε_lg)) t)
      (Idele.classSlice K) :=
    (((integrableOn_idele_le_rpow (K := K) hr_pos hε_sm_pos).const_mul C_sm).add
      ((integrableOn_idele_le_rpow (K := K) hR_pos zero_lt_one).const_mul C_mid)).add
      ((integrableOn_idele_ge_neg_rpow (K := K) hR_pos hε_lg_pos).const_mul C_lg)
  have hmeas_cent : Measurable (mirabolicCentered n (mirabolicTheta Φ g) a) := by
    unfold mirabolicCentered Thesis.Tate.diff
    have hm0 := measurable_mirabolicTheta hΦ g
    have hma : Measurable (fun t : Idele K => a * t) :=
      (Homeomorph.mulLeft a).continuous.measurable
    exact (hm0.sub (measurable_const.mul (hm0.comp hma))).sub
      (measurable_const.mul ((hm0.comp hma).sub (measurable_const.mul (hm0.comp (hma.comp hma)))))
  have hmeas : AEStronglyMeasurable
      (Thesis.Tate.twist (mirabolicCentered n (mirabolicTheta Φ g) a) (χ ^ n) ((n : ℂ) * s))
      (Idele.classSlice K) :=
    (hmeas_cent.mul ((χ ^ n).continuous_zetaTwist ((n : ℂ) * s)).measurable).aestronglyMeasurable
  refine hdom.mono' hmeas (.of_forall fun t => ?_)
  have ht_pos : 0 < Idele.moduleCharacter t := Idele.moduleCharacter_pos t
  have hdet_pos : 0 < (Global.determinantModulus _ _) g := Idele.moduleCharacter_pos (adelicGLDetIdele g)
  unfold Thesis.Tate.twist
  rw [norm_mul, CFT.Hecke.norm_zetaTwist]
  have hre : ((n : ℂ) * s).re = (n : ℝ) * s.re := by simp
  rw [hre]
  have h1_nn : 0 ≤ C_sm * S_sm.indicator (fun u => (Idele.moduleCharacter u) ^ ε_sm) t := by
    refine mul_nonneg (mul_nonneg (inv_nonneg.mpr hdet_pos.le) hC_sm0_nn) ?_
    by_cases h : t ∈ S_sm
    · rw [Set.indicator_of_mem h]; exact Real.rpow_nonneg ht_pos.le _
    · rw [Set.indicator_of_notMem h]
  have h2_nn : 0 ≤ C_mid * S_ann.indicator (fun u => (Idele.moduleCharacter u) ^ (1 : ℝ)) t := by
    have hC_mid0_nn : 0 ≤ C_mid0 := by
      dsimp only [C_mid0, C_mid_th]
      positivity
    refine mul_nonneg (mul_nonneg hC_mid0_nn (le_max_right _ _)) ?_
    by_cases h : t ∈ S_ann
    · rw [Set.indicator_of_mem h]; exact Real.rpow_nonneg ht_pos.le _
    · rw [Set.indicator_of_notMem h]
  have h3_nn : 0 ≤ C_lg * S_lg.indicator (fun u => (Idele.moduleCharacter u) ^ (-ε_lg)) t := by
    refine mul_nonneg hC_lg_nn ?_
    by_cases h : t ∈ S_lg
    · rw [Set.indicator_of_mem h]; exact Real.rpow_nonneg ht_pos.le _
    · rw [Set.indicator_of_notMem h]
  rcases le_total (Idele.moduleCharacter t) r with htr | hrt
  · have htinv_ge : max 1 (max (Idele.moduleCharacter a⁻¹)⁻¹
        ((Idele.moduleCharacter a⁻¹) ^ 2)⁻¹) ≤ Idele.moduleCharacter t⁻¹ := by
      dsimp only [r] at htr
      rw [map_inv, map_inv, inv_inv, inv_pow, inv_inv]
      exact (le_inv_comm₀ ht_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).mp htr
    have hsm := hbd_sm0 t⁻¹ htinv_ge
    rw [mirabolicCentered_poisson hΦ g a t, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (pow_pos ht_pos n).le hdet_pos.le), mul_inv]
    have hstep := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsm
        (mul_nonneg (inv_nonneg.mpr (pow_pos ht_pos n).le) (inv_nonneg.mpr hdet_pos.le)))
      (Real.rpow_nonneg ht_pos.le ((n : ℝ) * s.re))
    have hexp : ((Idele.moduleCharacter t) ^ n)⁻¹ * ((Global.determinantModulus _ _) g)⁻¹ *
          (C_sm0 * ((Idele.moduleCharacter t⁻¹) ^ M_sm)⁻¹) *
          (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re) =
        C_sm * (Idele.moduleCharacter t) ^ ε_sm := by
      rw [map_inv, inv_pow, inv_inv]
      have hpow_eq : ((Idele.moduleCharacter t) ^ n)⁻¹ * (Idele.moduleCharacter t) ^ M_sm *
          (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re) =
            (Idele.moduleCharacter t) ^ ε_sm := by
        rw [← Real.rpow_natCast _ n, ← Real.rpow_neg ht_pos.le,
          ← Real.rpow_natCast _ M_sm, ← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
        dsimp only [ε_sm]
        congr 1
        ring
      calc ((Idele.moduleCharacter t) ^ n)⁻¹ * ((Global.determinantModulus _ _) g)⁻¹ *
              (C_sm0 * (Idele.moduleCharacter t) ^ M_sm) *
              (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re)
          = C_sm * (((Idele.moduleCharacter t) ^ n)⁻¹ * (Idele.moduleCharacter t) ^ M_sm *
              (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re)) := by
            dsimp only [C_sm]
            ring
        _ = C_sm * (Idele.moduleCharacter t) ^ ε_sm := by rw [hpow_eq]
    rw [hexp] at hstep
    have hmem : t ∈ S_sm := htr
    rw [Set.indicator_of_mem hmem]
    linarith
  · rcases le_total (Idele.moduleCharacter t) R with htR | hRt
    · have hmid := hcent_mid t hrt
      have hrp := hrpow_ann (Idele.moduleCharacter t) hrt htR
      have hK_le : K_pow * (Idele.moduleCharacter t) ^ (1 : ℝ) ≤
          max K_pow 0 * (Idele.moduleCharacter t) ^ (1 : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht_pos.le 1)
      have hC_mid0_nn : 0 ≤ C_mid0 := by
        dsimp only [C_mid0, C_mid_th]
        positivity
      have hstep : ‖mirabolicCentered n (mirabolicTheta Φ g) a t‖ *
          (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re) ≤
            C_mid * (Idele.moduleCharacter t) ^ (1 : ℝ) := by
        calc ‖mirabolicCentered n (mirabolicTheta Φ g) a t‖ *
              (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re)
            ≤ C_mid0 * (max K_pow 0 * (Idele.moduleCharacter t) ^ (1 : ℝ)) :=
              mul_le_mul hmid (le_trans hrp hK_le)
                (Real.rpow_nonneg ht_pos.le _) hC_mid0_nn
          _ = C_mid * (Idele.moduleCharacter t) ^ (1 : ℝ) := by
              dsimp only [C_mid]
              ring
      have hmem : t ∈ S_ann := htR
      rw [Set.indicator_of_mem hmem]
      linarith
    · have hlg := mul_le_mul_of_nonneg_right (hbd_lg t hRt)
        (Real.rpow_nonneg ht_pos.le ((n : ℝ) * s.re))
      have hexp : C_lg * ((Idele.moduleCharacter t) ^ M_lg)⁻¹ *
          (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re) =
            C_lg * (Idele.moduleCharacter t) ^ (-ε_lg) := by
        rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos]
        dsimp only [ε_lg]
        congr 2
        ring
      rw [hexp] at hlg
      have hmem : t ∈ S_lg := hRt
      rw [Set.indicator_of_mem hmem]
      linarith
/-- Entirety of the centered rank-`n` Mirabolic zeta integral across all of `ℂ`. -/
theorem analyticAt_mirabolicCentered_zeta {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (χ : CFT.Hecke K) (g : AdelicGL n K) (a : Idele K) (s : ℂ) :
    AnalyticAt ℂ (mirabolicZeta n (mirabolicCentered n (mirabolicTheta Φ g) a) χ) s := by
  let m (t : Idele K) : ℝ := (Idele.moduleCharacter t) ^ n
  have hm_meas : Measurable m := (Idele.continuous_moduleCharacter.pow n).measurable
  have hm_pos : ∀ t : Idele K, 0 < m t := fun t => pow_pos (Idele.moduleCharacter_pos t) n
  let f (t : Idele K) : ℂ :=
    mirabolicCentered n (mirabolicTheta Φ g) a t * ↑((χ ^ n) t)
  have htw_eq : ∀ z : ℂ,
      Thesis.Tate.twist (mirabolicCentered n (mirabolicTheta Φ g) a) (χ ^ n) ((n : ℂ) * z) =
        fun t => f t * ((m t : ℝ) : ℂ) ^ z := by
    intro z
    funext t
    unfold Thesis.Tate.twist
    rw [CFT.Hecke.zetaTwist_apply]
    have hpow : ((Idele.moduleCharacter t : ℝ) : ℂ) ^ ((n : ℂ) * z) = ((m t : ℝ) : ℂ) ^ z := by
      simpa [m, Real.rpow_natCast] using
        Complex.cpow_mul_ofReal_nonneg (Idele.moduleCharacter_pos t).le (n : ℝ) z
    rw [hpow]
    dsimp only [f]
    ring
  have hint : ∀ z : ℂ, Integrable (fun t => f t * ((m t : ℝ) : ℂ) ^ z) (Idele.classSlice K) := by
    intro z
    rw [← htw_eq z]
    exact integrable_mirabolicCentered_twist hΦ χ g a z
  have hfn_eq : mirabolicZeta n (mirabolicCentered n (mirabolicTheta Φ g) a) χ =
      fun z => ∫ t, f t * ((m t : ℝ) : ℂ) ^ z ∂Idele.classSlice K := by
    funext z
    unfold mirabolicZeta Thesis.Tate.zeta
    rw [htw_eq z]
  rw [hfn_eq]
  exact Thesis.analyticAt_power_integral m hm_meas hm_pos f hint s

theorem analyticAt_mirabolicCompletedNum {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (χ : CFT.Hecke K) (g : AdelicGL n K) (a : Idele K) (s : ℂ) :
    AnalyticAt ℂ (mirabolicCompletedNum Φ χ g a) s := by
  unfold mirabolicCompletedNum
  have hdet_ne : (((Global.determinantModulus _ _) g : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Idele.moduleCharacter_pos (adelicGLDetIdele g)).ne'
  have hcpow : AnalyticAt ℂ (fun z : ℂ => (((Global.determinantModulus _ _) g : ℝ) : ℂ) ^ z) s := by
    have heq : (fun z : ℂ => (((Global.determinantModulus _ _) g : ℝ) : ℂ) ^ z) =
        fun z => Complex.exp (Complex.log (((Global.determinantModulus _ _) g : ℝ) : ℂ) * z) := by
      funext z
      exact Complex.cpow_def_of_ne_zero hdet_ne z
    rw [heq]
    exact (analyticAt_const.mul analyticAt_id).cexp
  exact (analyticAt_const.mul hcpow).mul (analyticAt_mirabolicCentered_zeta hΦ χ g a s)

/-- Exact global functional equation of the entire numerator `mirabolicCompletedNum`:
`mirabolicCompletedNum Φ χ g a s = mirabolicCompletedNum Φ̂ χ⁻¹ (g⁻¹)ᵀ a⁻¹ (1 - s)`
for every `s ∈ ℂ`. -/
theorem mirabolicCompletedNum_functional_equation {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (χ : CFT.Hecke K) (g : AdelicGL n K) (a : Idele K) (s : ℂ) :
    mirabolicCompletedNum Φ χ g a s =
      mirabolicCompletedNum (vecFourier (Fin n) K Φ) χ⁻¹ (glContragredient g) a⁻¹ (1 - s) := by
  have hper_cent : Idele.Periodic (mirabolicCentered n (mirabolicTheta Φ g) a) := by
    intro t x
    have hp := mirabolicTheta_periodic Φ g
    dsimp only [mirabolicCentered, Thesis.Tate.diff]
    rw [← mul_assoc a t, ← mul_assoc a (a * t), hp t x, hp (a * t) x, hp (a * (a * t)) x]
  have hper_tw := periodic_mirabolicTwist hper_cent n χ s
  have hint_eq := (Idele.Periodic.invert hper_tw).2
  unfold mirabolicCompletedNum mirabolicZeta Thesis.Tate.zeta
  rw [← hint_eq]
  have hdet_cg : adelicGLDetIdele (glContragredient g) = (adelicGLDetIdele g)⁻¹ := by
    simp [adelicGLDetIdele, det_glContragredient]
  have hdet_chi : ((χ⁻¹ (adelicGLDetIdele (glContragredient g)) : _) : ℂ) =
      (χ (adelicGLDetIdele g) : ℂ) := by
    rw [hdet_cg, CFT.Hecke.inv_apply, map_inv χ, inv_inv]
  rw [hdet_chi]
  have hdet_pos : 0 < (Global.determinantModulus _ _) g := Idele.moduleCharacter_pos (adelicGLDetIdele g)
  have hdet_mod : (Global.determinantModulus _ _) (glContragredient g) = ((Global.determinantModulus _ _) g)⁻¹ := by
    exact adelicGLDetMod_glContragredient g
  have hdet_cpow : (((Global.determinantModulus _ _) (glContragredient g) : ℝ) : ℂ) ^ (1 - s) =
      (((Global.determinantModulus _ _) g : ℝ) : ℂ) ^ s * (((Global.determinantModulus _ _) g : ℝ) : ℂ)⁻¹ := by
    rw [hdet_mod, mirabolicReal_cpow_eq_exp (inv_pos.mpr hdet_pos),
      mirabolicReal_cpow_eq_exp hdet_pos, Real.log_inv, Complex.ofReal_neg]
    have hexp_inv : (((Global.determinantModulus _ _) g : ℝ) : ℂ)⁻¹ =
        Complex.exp (-(Real.log ((Global.determinantModulus _ _) g) : ℂ)) := by
      rw [← Complex.ofReal_inv, ← Real.exp_log (inv_pos.mpr hdet_pos),
        Real.log_inv, Complex.ofReal_exp, Complex.ofReal_neg]
    rw [hexp_inv, ← Complex.exp_add]
    congr 1
    ring
  rw [hdet_cpow]
  have hint_pull :
      (((Global.determinantModulus _ _) g : ℝ) : ℂ)⁻¹ *
        (∫ t, Thesis.Tate.twist
          (mirabolicCentered n
            (mirabolicTheta (vecFourier (Fin n) K Φ) (glContragredient g)) a⁻¹)
          (χ⁻¹ ^ n) ((n : ℂ) * (1 - s)) t ∂Idele.classSlice K) =
      ∫ t, Thesis.Tate.twist (mirabolicCentered n (mirabolicTheta Φ g) a)
        (χ ^ n) ((n : ℂ) * s) t⁻¹ ∂Idele.classSlice K := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t => ?_)
    dsimp only
    unfold Thesis.Tate.twist
    rw [mirabolicCentered_poisson hΦ g a t⁻¹, inv_inv, CFT.Hecke.zetaTwist_apply,
      CFT.Hecke.zetaTwist_apply, inv_pow, CFT.Hecke.inv_apply, map_inv (χ ^ n),
      map_inv Idele.moduleCharacter]
    have ht_pos : 0 < Idele.moduleCharacter t := Idele.moduleCharacter_pos t
    have hcpow_t : ((((Idele.moduleCharacter t)⁻¹) ^ n * (Global.determinantModulus _ _) g : ℝ) : ℂ)⁻¹ *
          ((((Idele.moduleCharacter t)⁻¹ : ℝ) : ℂ) ^ ((n : ℂ) * s)) =
        (((Global.determinantModulus _ _) g : ℝ) : ℂ)⁻¹ *
          ((Idele.moduleCharacter t : ℝ) : ℂ) ^ ((n : ℂ) * (1 - s)) := by
      have hfac_mod : ((((Idele.moduleCharacter t)⁻¹) ^ n * (Global.determinantModulus _ _) g : ℝ) : ℂ)⁻¹ =
          (((Idele.moduleCharacter t) ^ n : ℝ) : ℂ) * (((Global.determinantModulus _ _) g : ℝ) : ℂ)⁻¹ := by
        rw [inv_pow, Complex.ofReal_mul, Complex.ofReal_inv, mul_inv, inv_inv]
      rw [hfac_mod, mirabolicReal_cpow_eq_exp (inv_pos.mpr ht_pos), mirabolicReal_cpow_eq_exp ht_pos,
        Real.log_inv, Complex.ofReal_neg]
      have ht_pow_exp : (((Idele.moduleCharacter t) ^ n : ℝ) : ℂ) =
          Complex.exp ((n : ℂ) * (Real.log (Idele.moduleCharacter t) : ℂ)) := by
        have h1 : (n : ℂ) * (Real.log (Idele.moduleCharacter t) : ℂ) =
            ((n * Real.log (Idele.moduleCharacter t) : ℝ) : ℂ) := by push_cast; ring
        rw [h1, ← Complex.ofReal_exp, ← Real.log_pow, Real.exp_log (pow_pos ht_pos n)]
      rw [ht_pow_exp]
      calc (Complex.exp ((n : ℂ) * (Real.log (Idele.moduleCharacter t) : ℂ)) *
              (((Global.determinantModulus _ _) g : ℝ) : ℂ)⁻¹) *
              Complex.exp ((-(Real.log (Idele.moduleCharacter t) : ℂ)) * ((n : ℂ) * s))
          = (((Global.determinantModulus _ _) g : ℝ) : ℂ)⁻¹ *
              (Complex.exp ((n : ℂ) * (Real.log (Idele.moduleCharacter t) : ℂ)) *
                Complex.exp ((-(Real.log (Idele.moduleCharacter t) : ℂ)) * ((n : ℂ) * s))) := by
            ring
        _ = (((Global.determinantModulus _ _) g : ℝ) : ℂ)⁻¹ *
              Complex.exp ((Real.log (Idele.moduleCharacter t) : ℂ) * ((n : ℂ) * (1 - s))) := by
            rw [← Complex.exp_add]
            congr 2
            ring
    have hcpow_t' : (((Idele.moduleCharacter t)⁻¹ ^ n * (Global.determinantModulus _ _) g : ℝ) : ℂ)⁻¹ *
          ((((Idele.moduleCharacter t : ℝ) : ℂ)⁻¹) ^ ((n : ℂ) * s)) =
        (((Global.determinantModulus _ _) g : ℝ) : ℂ)⁻¹ *
          ((Idele.moduleCharacter t : ℝ) : ℂ) ^ ((n : ℂ) * (1 - s)) := by
      simpa [Complex.ofReal_inv] using hcpow_t
    calc (((Global.determinantModulus _ _) g : ℝ) : ℂ)⁻¹ *
            (mirabolicCentered n
              (mirabolicTheta (vecFourier (Fin n) K Φ) (glContragredient g)) a⁻¹ t *
            (↑(((χ ^ n) t)⁻¹) * ((Idele.moduleCharacter t : ℝ) : ℂ) ^ ((n : ℂ) * (1 - s))))
        = mirabolicCentered n
            (mirabolicTheta (vecFourier (Fin n) K Φ) (glContragredient g)) a⁻¹ t *
          ↑(((χ ^ n) t)⁻¹) *
          ((((Global.determinantModulus _ _) g : ℝ) : ℂ)⁻¹ *
            ((Idele.moduleCharacter t : ℝ) : ℂ) ^ ((n : ℂ) * (1 - s))) := by ring
      _ = mirabolicCentered n
            (mirabolicTheta (vecFourier (Fin n) K Φ) (glContragredient g)) a⁻¹ t *
          ↑(((χ ^ n) t)⁻¹) *
          ((((Idele.moduleCharacter t)⁻¹ ^ n * (Global.determinantModulus _ _) g : ℝ) : ℂ)⁻¹ *
            ((((Idele.moduleCharacter t : ℝ) : ℂ)⁻¹) ^ ((n : ℂ) * s))) := by rw [← hcpow_t']
      _ = (((Idele.moduleCharacter t)⁻¹ ^ n * (Global.determinantModulus _ _) g : ℝ) : ℂ)⁻¹ *
            mirabolicCentered n
              (mirabolicTheta (vecFourier (Fin n) K Φ) (glContragredient g)) a⁻¹ t *
          (↑(((χ ^ n) t)⁻¹) *
            ((((Idele.moduleCharacter t)⁻¹ : ℝ) : ℂ) ^ ((n : ℂ) * s))) := by
            rw [Complex.ofReal_inv]
            ring
  rw [← hint_pull]
  ring


end TruthMines.Core.NumberTheory.Automorphic
