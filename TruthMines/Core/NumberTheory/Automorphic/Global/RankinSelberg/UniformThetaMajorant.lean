/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.MatrixHeightAndCounting

/-! # Matrix-uniform theta and Mellin estimates independent of the central character -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology MeasureTheory MeasureTheory.Measure Set Matrix NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical BigOperators NNReal ENNReal Pointwise RestrictedProduct

namespace TruthMines.Core.NumberTheory.Automorphic.Global

theorem tsum_norm_rowScaleRight_ge_one_le {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K) (M : ℕ) :
    ∃ C ≥ 0, ∀ (g : AdelicGL n K) (t : Idele K), 1 ≤ Idele.moduleCharacter t →
      (Summable fun ξ : {x : Fin n → K // x ≠ 0} =>
        ‖Φ (rowScaleRight t g (diagVec (Fin n) K ξ.1))‖) ∧
      (∑' ξ : {x : Fin n → K // x ≠ 0},
        ‖Φ (rowScaleRight t g (diagVec (Fin n) K ξ.1))‖) ≤
        C * (adelicGLHeight g) ^ (n * (M + 3)) * ((Idele.moduleCharacter t) ^ M)⁻¹ := by
  obtain ⟨C₀, hC₀_nn, hΦ_bd⟩ := schwartzBruhat_rowScaleRight_uniform_height_bound hΦ (M + 3)
  obtain ⟨K₀, hK₀_nn, hdecay_bd⟩ := tsum_adele_decay_idele_le K
  refine ⟨C₀ * K₀ ^ n, mul_nonneg hC₀_nn (pow_nonneg hK₀_nn n), fun g t ht => ?_⟩
  obtain ⟨hsum_d, htsum_d⟩ := hdecay_bd t ht
  let Ψ := fun y => Φ (rowScaleRight 1 g y)
  have hc : 0 ≤ C₀ * adelicGLHeight g ^ (n * (M + 3)) :=
    mul_nonneg hC₀_nn (pow_nonneg (adelicGLHeight_pos g).le _)
  obtain ⟨hs, hb⟩ := tsum_norm_diagonalRow_le_of_height Ψ M hc (hΦ_bd g) t hsum_d htsum_d
  simp_rw [rowScaleRight_decomp t g]
  refine ⟨hs, hb.trans_eq ?_⟩
  ring

/-- Uniform `mirabolicTheta` rapid decay for `1 ≤ |t|_{𝔸_K}` across all `g : AdelicGL n K`. -/
theorem mirabolicTheta_uniform_rapid_decay_ge_one {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K) (M : ℕ) :
    ∃ C ≥ 0, ∀ (g : AdelicGL n K) (t : Idele K), 1 ≤ Idele.moduleCharacter t →
      ‖mirabolicTheta Φ g t‖ ≤
        C * (adelicGLHeight g) ^ (n * (M + 3)) * ((Idele.moduleCharacter t) ^ M)⁻¹ := by
  obtain ⟨C, hC_nn, hbd⟩ := tsum_norm_rowScaleRight_ge_one_le hΦ M
  refine ⟨C, hC_nn, fun g t ht => ?_⟩
  obtain ⟨hsum, htsum⟩ := hbd g t ht
  unfold mirabolicTheta
  exact (norm_tsum_le_tsum_norm hsum).trans htsum

/-- Uniform absolute row-series polynomial bound for `|t|_{𝔸_K} ≤ 1` across all `g : AdelicGL n K`:
there exists `C ≥ 0` such that
`∑' ξ : {x : Fin n → K // x ≠ 0}, ‖Φ (rowScaleRight t g (diagVec (Fin n) K ξ.1))‖ ≤ C * (adelicGLHeight g) ^ (3 * n) * |t|^{-n}`
whenever `|t|_{𝔸_K} ≤ 1`. -/
theorem tsum_norm_rowScaleRight_le_one_le {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K) :
    ∃ C ≥ 0, ∀ (g : AdelicGL n K) (t : Idele K), Idele.moduleCharacter t ≤ 1 →
      (Summable fun ξ : {x : Fin n → K // x ≠ 0} =>
        ‖Φ (rowScaleRight t g (diagVec (Fin n) K ξ.1))‖) ∧
      (∑' ξ : {x : Fin n → K // x ≠ 0},
        ‖Φ (rowScaleRight t g (diagVec (Fin n) K ξ.1))‖) ≤
        C * (adelicGLHeight g) ^ (3 * n) * ((Idele.moduleCharacter t) ^ n)⁻¹ := by
  obtain ⟨C₀, hC₀_nn, hΦ_bd⟩ := schwartzBruhat_rowScaleRight_uniform_height_bound hΦ 3
  obtain ⟨K₁, hK₁_nn, hdecay_bd⟩ := tsum_adele_decay_idele_small_le K
  refine ⟨C₀ * K₁ ^ n, mul_nonneg hC₀_nn (pow_nonneg hK₁_nn n), fun g t ht => ?_⟩
  obtain ⟨hsum_d, htsum_d⟩ := hdecay_bd t ht
  let Ψ := fun y => Φ (rowScaleRight 1 g y)
  have hc : 0 ≤ C₀ * adelicGLHeight g ^ (n * 3) :=
    mul_nonneg hC₀_nn (pow_nonneg (adelicGLHeight_pos g).le _)
  obtain ⟨hs, hb⟩ := tsum_norm_diagonalRow_le_of_height Ψ 0 hc (hΦ_bd g) t hsum_d htsum_d
  simp_rw [rowScaleRight_decomp t g]
  refine ⟨hs, hb.trans_eq ?_⟩
  simp only [pow_zero, inv_one, mul_one, mul_pow, inv_pow, Nat.mul_comm n 3]
  ring

/-- Uniform `mirabolicTheta` bound for `|t|_{𝔸_K} ≤ 1` across all `g : AdelicGL n K`. -/
theorem mirabolicTheta_uniform_bound_le_one {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K) :
    ∃ C ≥ 0, ∀ (g : AdelicGL n K) (t : Idele K), Idele.moduleCharacter t ≤ 1 →
      ‖mirabolicTheta Φ g t‖ ≤
        C * (adelicGLHeight g) ^ (3 * n) * ((Idele.moduleCharacter t) ^ n)⁻¹ := by
  obtain ⟨C, hC_nn, hbd⟩ := tsum_norm_rowScaleRight_le_one_le hΦ
  refine ⟨C, hC_nn, fun g t ht => ?_⟩
  obtain ⟨hsum, htsum⟩ := hbd g t ht
  unfold mirabolicTheta
  exact (norm_tsum_le_tsum_norm hsum).trans htsum

/-- Uniform rapid decay of `mirabolicCentered n (mirabolicTheta Ψ h) b u` on the entire half-space
`1 ≤ |u|_{𝔸_K}` across all `h : AdelicGL n K`. -/
theorem mirabolicCentered_uniform_decay_ge_one {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Ψ : (Fin n → Adele K) → ℂ} (hΨ : Ψ ∈ SchwartzBruhat (Fin n) K)
    (b : Idele K) (M : ℕ) :
    ∃ C ≥ 0, ∀ (h : AdelicGL n K) (u : Idele K), 1 ≤ Idele.moduleCharacter u →
      ‖mirabolicCentered n (mirabolicTheta Ψ h) b u‖ ≤
        C * (adelicGLHeight h) ^ (n * (M + 3)) * ((Idele.moduleCharacter u) ^ M)⁻¹ := by
  obtain ⟨C_ge, hC_ge_nn, hbd_ge⟩ := mirabolicTheta_uniform_rapid_decay_ge_one hΨ M
  obtain ⟨C_le, hC_le_nn, hbd_le⟩ := mirabolicTheta_uniform_bound_le_one hΨ
  let hb : ℝ := Idele.moduleCharacter b
  have hb_pos : 0 < hb := Idele.moduleCharacter_pos b
  let C_shift (k : ℕ) : ℝ := C_ge * ((hb ^ k) ^ M)⁻¹ + C_le * ((hb ^ k) ^ (n + M))⁻¹
  have hshift_bd : ∀ (k : ℕ) (h : AdelicGL n K) (u : Idele K), 1 ≤ Idele.moduleCharacter u →
      ‖mirabolicTheta Ψ h (b ^ k * u)‖ ≤
        C_shift k * (adelicGLHeight h) ^ (n * (M + 3)) *
          ((Idele.moduleCharacter u) ^ M)⁻¹ := by
    intro k h u hu1
    have hu_pos : 0 < Idele.moduleCharacter u := Idele.moduleCharacter_pos u
    have hmc : Idele.moduleCharacter (b ^ k * u) = hb ^ k * Idele.moduleCharacter u := by
      rw [map_mul, map_pow]
    have hH_le : (adelicGLHeight h) ^ (3 * n) ≤ (adelicGLHeight h) ^ (n * (M + 3)) := by
      refine pow_le_pow_right₀ (one_le_adelicGLHeight h) ?_
      rw [mul_comm 3 n]
      exact Nat.mul_le_mul_left n (by omega)
    rcases le_or_gt 1 (Idele.moduleCharacter (b ^ k * u)) with hge | hlt
    · have h1 := hbd_ge h (b ^ k * u) hge
      rw [hmc, mul_pow, mul_inv] at h1
      have hC_le : C_ge * ((hb ^ k) ^ M)⁻¹ ≤ C_shift k := by
        dsimp only [C_shift]
        have : 0 ≤ C_le * ((hb ^ k) ^ (n + M))⁻¹ :=
          mul_nonneg hC_le_nn (inv_nonneg.mpr (pow_pos (pow_pos hb_pos k) _).le)
        linarith
      calc ‖mirabolicTheta Ψ h (b ^ k * u)‖
          ≤ (C_ge * ((hb ^ k) ^ M)⁻¹) * (adelicGLHeight h) ^ (n * (M + 3)) *
              ((Idele.moduleCharacter u) ^ M)⁻¹ := by linarith [h1]
        _ ≤ C_shift k * (adelicGLHeight h) ^ (n * (M + 3)) *
              ((Idele.moduleCharacter u) ^ M)⁻¹ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC_le (pow_nonneg (adelicGLHeight_pos h).le _))
              (inv_nonneg.mpr (pow_pos hu_pos M).le)
    · have h1 := hbd_le h (b ^ k * u) hlt.le
      rw [hmc] at hlt h1
      have hprod_M : (hb ^ k) ^ M * (Idele.moduleCharacter u) ^ M ≤ 1 := by
        rw [← mul_pow]
        exact pow_le_one₀ (mul_nonneg (pow_pos hb_pos k).le hu_pos.le) hlt.le
      have h_um' : 1 ≤ ((hb ^ k) ^ M)⁻¹ * ((Idele.moduleCharacter u) ^ M)⁻¹ := by
        have hpos_prod : 0 < (hb ^ k) ^ M * (Idele.moduleCharacter u) ^ M :=
          mul_pos (pow_pos (pow_pos hb_pos k) M) (pow_pos hu_pos M)
        rw [← mul_inv]
        exact (one_le_inv₀ hpos_prod).mpr hprod_M
      have hpow_cmp : ((hb ^ k * Idele.moduleCharacter u) ^ n)⁻¹ ≤
          ((hb ^ k) ^ (n + M))⁻¹ * ((Idele.moduleCharacter u) ^ M)⁻¹ := by
        rw [mul_pow, mul_inv, pow_add, mul_inv, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (pow_pos (pow_pos hb_pos k) n).le)
        have h_u_inv_le1 : ((Idele.moduleCharacter u) ^ n)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
        exact h_u_inv_le1.trans h_um'
      have hC_le : C_le * ((hb ^ k) ^ (n + M))⁻¹ ≤ C_shift k := by
        dsimp only [C_shift]
        have : 0 ≤ C_ge * ((hb ^ k) ^ M)⁻¹ :=
          mul_nonneg hC_ge_nn (inv_nonneg.mpr (pow_pos (pow_pos hb_pos k) M).le)
        linarith
      calc ‖mirabolicTheta Ψ h (b ^ k * u)‖
          ≤ C_le * (adelicGLHeight h) ^ (3 * n) *
              ((hb ^ k * Idele.moduleCharacter u) ^ n)⁻¹ := h1
        _ ≤ C_le * (adelicGLHeight h) ^ (n * (M + 3)) *
              (((hb ^ k) ^ (n + M))⁻¹ * ((Idele.moduleCharacter u) ^ M)⁻¹) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hH_le hC_le_nn) hpow_cmp
              (inv_nonneg.mpr (pow_pos (mul_pos (pow_pos hb_pos k) hu_pos) n).le)
              (mul_nonneg hC_le_nn (pow_nonneg (adelicGLHeight_pos h).le _))
        _ = (C_le * ((hb ^ k) ^ (n + M))⁻¹) * (adelicGLHeight h) ^ (n * (M + 3)) *
              ((Idele.moduleCharacter u) ^ M)⁻¹ := by ring
        _ ≤ C_shift k * (adelicGLHeight h) ^ (n * (M + 3)) *
              ((Idele.moduleCharacter u) ^ M)⁻¹ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC_le (pow_nonneg (adelicGLHeight_pos h).le _))
              (inv_nonneg.mpr (pow_pos hu_pos M).le)
  let C_tot : ℝ := C_shift 0 + (1 + hb ^ n) * C_shift 1 + hb ^ n * C_shift 2
  refine ⟨C_tot, ?_, fun h u hu1 => ?_⟩
  · have hcs : ∀ k : ℕ, 0 ≤ C_shift k := fun k =>
      add_nonneg
        (mul_nonneg hC_ge_nn (inv_nonneg.mpr (pow_pos (pow_pos hb_pos k) M).le))
        (mul_nonneg hC_le_nn (inv_nonneg.mpr (pow_pos (pow_pos hb_pos k) _).le))
    have := hcs 0; have := hcs 1; have := hcs 2
    dsimp only [C_tot]
    positivity
  · have hcent_eq : mirabolicCentered n (mirabolicTheta Ψ h) b u =
        mirabolicTheta Ψ h (b ^ 0 * u) -
          ((1 + hb ^ n : ℝ) : ℂ) * mirabolicTheta Ψ h (b ^ 1 * u) +
          ((hb ^ n : ℝ) : ℂ) * mirabolicTheta Ψ h (b ^ 2 * u) := by
      unfold mirabolicCentered Thesis.Tate.centeredWeight Thesis.Tate.diff
      dsimp only [hb]
      rw [pow_zero, one_mul u, pow_one, sq, mul_assoc]
      push_cast
      ring
    rw [hcent_eq]
    have h0 := hshift_bd 0 h u hu1
    have h1 := hshift_bd 1 h u hu1
    have h2 := hshift_bd 2 h u hu1
    calc ‖mirabolicTheta Ψ h (b ^ 0 * u) -
            ((1 + hb ^ n : ℝ) : ℂ) * mirabolicTheta Ψ h (b ^ 1 * u) +
            ((hb ^ n : ℝ) : ℂ) * mirabolicTheta Ψ h (b ^ 2 * u)‖
        ≤ ‖mirabolicTheta Ψ h (b ^ 0 * u) -
            ((1 + hb ^ n : ℝ) : ℂ) * mirabolicTheta Ψ h (b ^ 1 * u)‖ +
            ‖((hb ^ n : ℝ) : ℂ) * mirabolicTheta Ψ h (b ^ 2 * u)‖ := norm_add_le _ _
      _ ≤ ‖mirabolicTheta Ψ h (b ^ 0 * u)‖ +
            ‖((1 + hb ^ n : ℝ) : ℂ) * mirabolicTheta Ψ h (b ^ 1 * u)‖ +
            ‖((hb ^ n : ℝ) : ℂ) * mirabolicTheta Ψ h (b ^ 2 * u)‖ :=
          add_le_add_left (norm_sub_le _ _) _
      _ = ‖mirabolicTheta Ψ h (b ^ 0 * u)‖ +
            (1 + hb ^ n) * ‖mirabolicTheta Ψ h (b ^ 1 * u)‖ +
            hb ^ n * ‖mirabolicTheta Ψ h (b ^ 2 * u)‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      _ ≤ C_shift 0 * (adelicGLHeight h) ^ (n * (M + 3)) * ((Idele.moduleCharacter u) ^ M)⁻¹ +
            (1 + hb ^ n) *
              (C_shift 1 * (adelicGLHeight h) ^ (n * (M + 3)) *
                ((Idele.moduleCharacter u) ^ M)⁻¹) +
            hb ^ n *
              (C_shift 2 * (adelicGLHeight h) ^ (n * (M + 3)) *
                ((Idele.moduleCharacter u) ^ M)⁻¹) := by
          refine add_le_add (add_le_add h0 ?_) ?_
          · exact mul_le_mul_of_nonneg_left h1 (by positivity)
          · exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = C_tot * (adelicGLHeight h) ^ (n * (M + 3)) *
            ((Idele.moduleCharacter u) ^ M)⁻¹ := by dsimp only [C_tot]; ring

/-- Uniform closed-ball polynomial height bound for the entire numerator, simultaneously over finite-order characters. -/

theorem mirabolicCompletedNum_uniform_closedBall_bound
    {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (a : Idele K) (s₀ : ℂ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
      ∀ (ω : CFT.Hecke K) (g : AdelicGL n K), determinantModulus n K g = 1 →
        ∀ s ∈ Metric.closedBall s₀ B,
          ‖mirabolicCompletedNum Φ ω g a s‖ ≤ C * (adelicGLHeight g) ^ N := by
  let S_max : ℝ := ‖s₀‖ + B
  have hS_nn : 0 ≤ S_max := add_nonneg (norm_nonneg s₀) hB
  obtain ⟨M, hM⟩ := exists_nat_gt ((n : ℝ) * (S_max + 1) + 1)
  obtain ⟨C₁, hC₁_nn, hbd₁⟩ := mirabolicCentered_uniform_decay_ge_one hΦ a M
  obtain ⟨C₂, hC₂_nn, hbd₂⟩ :=
    mirabolicCentered_uniform_decay_ge_one (vecFourier_mem hΦ) a⁻¹ M
  let N : ℕ := n * (M + 3)
  let S_ge : Set (Idele K) := {t : Idele K | 1 ≤ Idele.moduleCharacter t}
  let S_le : Set (Idele K) := {t : Idele K | Idele.moduleCharacter t ≤ 1}
  have hint_ge : Integrable (S_ge.indicator fun t => (Idele.moduleCharacter t) ^ (-(1 : ℝ)))
      (Idele.classSlice K) :=
    integrableOn_idele_ge_neg_rpow zero_lt_one zero_lt_one
  have hint_le : Integrable (S_le.indicator fun t => (Idele.moduleCharacter t) ^ (1 : ℝ))
      (Idele.classSlice K) :=
    integrableOn_idele_le_rpow zero_lt_one zero_lt_one
  let dom : Idele K → ℝ := fun t =>
    C₁ * S_ge.indicator (fun u => (Idele.moduleCharacter u) ^ (-(1 : ℝ))) t +
      C₂ * S_le.indicator (fun u => (Idele.moduleCharacter u) ^ (1 : ℝ)) t
  have hdom_int : Integrable dom (Idele.classSlice K) :=
    (hint_ge.const_mul C₁).add (hint_le.const_mul C₂)
  have hdom_nn : ∀ t : Idele K, 0 ≤ dom t := by
    intro t
    dsimp only [dom]
    refine add_nonneg (mul_nonneg hC₁_nn ?_) (mul_nonneg hC₂_nn ?_)
    · by_cases ht : t ∈ S_ge
      · rw [Set.indicator_of_mem ht]; exact Real.rpow_nonneg (Idele.moduleCharacter_pos t).le _
      · rw [Set.indicator_of_notMem ht]
    · by_cases ht : t ∈ S_le
      · rw [Set.indicator_of_mem ht]; exact Real.rpow_nonneg (Idele.moduleCharacter_pos t).le _
      · rw [Set.indicator_of_notMem ht]
  let I_dom : ℝ := ∫ t, dom t ∂Idele.classSlice K
  have hI_nn : 0 ≤ I_dom := integral_nonneg hdom_nn
  refine ⟨I_dom, N, hI_nn, fun ω g hg_det s hs_ball => ?_⟩
  have hs_norm : ‖s‖ ≤ S_max := by
    have h1 : ‖s - s₀‖ ≤ B := by simpa [Metric.mem_closedBall, dist_eq_norm] using hs_ball
    have h2 : ‖s‖ ≤ ‖s - s₀‖ + ‖s₀‖ := by
      calc ‖s‖ = ‖(s - s₀) + s₀‖ := by ring_nf
        _ ≤ ‖s - s₀‖ + ‖s₀‖ := norm_add_le _ _
    dsimp only [S_max]
    linarith
  have hs_re_le : s.re ≤ S_max := (Complex.re_le_norm s).trans hs_norm
  have hs_re_ge : -S_max ≤ s.re := by
    have h1 : (-s).re ≤ ‖-s‖ := Complex.re_le_norm (-s)
    rw [Complex.neg_re, norm_neg] at h1
    linarith [h1.trans hs_norm]
  have hpt_bd : ∀ t : Idele K,
      ‖Thesis.Tate.twist (mirabolicCentered n (mirabolicTheta Φ g) a)
        ω ((n : ℂ) * s) t‖ ≤
        (adelicGLHeight g) ^ N * dom t := by
    intro t
    have ht_pos : 0 < Idele.moduleCharacter t := Idele.moduleCharacter_pos t
    have htw_norm :
        ‖Thesis.Tate.twist (mirabolicCentered n (mirabolicTheta Φ g) a)
          ω ((n : ℂ) * s) t‖ =
          ‖mirabolicCentered n (mirabolicTheta Φ g) a t‖ *
            (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re) := by
      unfold Thesis.Tate.twist
      rw [norm_mul, CFT.Hecke.norm_zetaTwist]
      simp [Complex.mul_re]
    rw [htw_norm]
    rcases le_or_gt 1 (Idele.moduleCharacter t) with ht_ge | ht_lt
    · have hc := hbd₁ g t ht_ge
      have hexp_le : -(M : ℝ) + (n : ℝ) * s.re ≤ -(1 : ℝ) := by
        have hns : (n : ℝ) * s.re ≤ (n : ℝ) * S_max :=
          mul_le_mul_of_nonneg_left hs_re_le (Nat.cast_nonneg n)
        linarith
      have hrpow_cmp : ((Idele.moduleCharacter t) ^ M)⁻¹ *
          (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re) ≤
          (Idele.moduleCharacter t) ^ (-(1 : ℝ)) := by
        rw [← Real.rpow_natCast (Idele.moduleCharacter t) M, ← Real.rpow_neg ht_pos.le,
          ← Real.rpow_add ht_pos]
        exact Real.rpow_le_rpow_of_exponent_le ht_ge hexp_le
      have hge_mem : t ∈ S_ge := ht_ge
      have h2_nn : 0 ≤ C₂ * S_le.indicator (fun u => (Idele.moduleCharacter u) ^ (1 : ℝ)) t := by
        refine mul_nonneg hC₂_nn ?_
        by_cases hle : t ∈ S_le
        · rw [Set.indicator_of_mem hle]; exact Real.rpow_nonneg ht_pos.le 1
        · rw [Set.indicator_of_notMem hle]
      calc ‖mirabolicCentered n (mirabolicTheta Φ g) a t‖ *
              (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re)
          ≤ (C₁ * (adelicGLHeight g) ^ N * ((Idele.moduleCharacter t) ^ M)⁻¹) *
              (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re) :=
            mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg ht_pos.le _)
        _ = (adelicGLHeight g) ^ N * (C₁ * (((Idele.moduleCharacter t) ^ M)⁻¹ *
              (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re))) := by ring
        _ ≤ (adelicGLHeight g) ^ N * (C₁ * (Idele.moduleCharacter t) ^ (-(1 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_cmp hC₁_nn)
              (pow_nonneg (adelicGLHeight_pos g).le N)
        _ ≤ (adelicGLHeight g) ^ N * dom t := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (adelicGLHeight_pos g).le N)
            dsimp only [dom]
            rw [Set.indicator_of_mem hge_mem]
            linarith
    · have ht_inv_ge : 1 ≤ Idele.moduleCharacter t⁻¹ := by
        rw [map_inv]
        exact (one_le_inv₀ ht_pos).mpr ht_lt.le
      have hpoiss := mirabolicCentered_poisson hΦ g a t
      rw [hg_det, mul_one] at hpoiss
      have hc_dual := hbd₂ (Gn.tinv g) t⁻¹ ht_inv_ge
      rw [adelicGLHeight_tinv, map_inv, inv_pow, inv_inv] at hc_dual
      have hcent_bd :
          ‖mirabolicCentered n (mirabolicTheta Φ g) a t‖ ≤
            C₂ * (adelicGLHeight g) ^ N *
              (((Idele.moduleCharacter t) ^ n)⁻¹ * (Idele.moduleCharacter t) ^ M) := by
        rw [hpoiss, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (pow_pos ht_pos n).le]
        calc ((Idele.moduleCharacter t) ^ n)⁻¹ *
                ‖mirabolicCentered n
                  (mirabolicTheta (vecFourier (Fin n) K Φ) (Gn.tinv g)) a⁻¹ t⁻¹‖
            ≤ ((Idele.moduleCharacter t) ^ n)⁻¹ *
                (C₂ * (adelicGLHeight g) ^ N * (Idele.moduleCharacter t) ^ M) :=
              mul_le_mul_of_nonneg_left hc_dual (inv_nonneg.mpr (pow_pos ht_pos n).le)
          _ = C₂ * (adelicGLHeight g) ^ N *
                (((Idele.moduleCharacter t) ^ n)⁻¹ * (Idele.moduleCharacter t) ^ M) := by ring
      have hexp_ge : 1 ≤ -(n : ℝ) + (M : ℝ) + (n : ℝ) * s.re := by
        have hns : -(n : ℝ) * S_max ≤ (n : ℝ) * s.re := by
          have h1 := mul_le_mul_of_nonneg_left hs_re_ge (Nat.cast_nonneg n)
          linarith
        linarith
      have hrpow_cmp :
          (((Idele.moduleCharacter t) ^ n)⁻¹ * (Idele.moduleCharacter t) ^ M) *
            (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re) ≤
          (Idele.moduleCharacter t) ^ (1 : ℝ) := by
        rw [← Real.rpow_natCast (Idele.moduleCharacter t) n, ← Real.rpow_neg ht_pos.le,
          ← Real.rpow_natCast (Idele.moduleCharacter t) M,
          ← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
        exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht_lt.le hexp_ge
      have hle_mem : t ∈ S_le := ht_lt.le
      have h1_nn : 0 ≤ C₁ * S_ge.indicator (fun u => (Idele.moduleCharacter u) ^ (-(1 : ℝ))) t := by
        refine mul_nonneg hC₁_nn ?_
        by_cases hge : t ∈ S_ge
        · rw [Set.indicator_of_mem hge]; exact Real.rpow_nonneg ht_pos.le _
        · rw [Set.indicator_of_notMem hge]
      calc ‖mirabolicCentered n (mirabolicTheta Φ g) a t‖ *
              (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re)
          ≤ (C₂ * (adelicGLHeight g) ^ N *
              (((Idele.moduleCharacter t) ^ n)⁻¹ * (Idele.moduleCharacter t) ^ M)) *
              (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re) :=
            mul_le_mul_of_nonneg_right hcent_bd (Real.rpow_nonneg ht_pos.le _)
        _ = (adelicGLHeight g) ^ N * (C₂ *
              ((((Idele.moduleCharacter t) ^ n)⁻¹ * (Idele.moduleCharacter t) ^ M) *
                (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re))) := by ring
        _ ≤ (adelicGLHeight g) ^ N * (C₂ * (Idele.moduleCharacter t) ^ (1 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_cmp hC₂_nn)
              (pow_nonneg (adelicGLHeight_pos g).le N)
        _ ≤ (adelicGLHeight g) ^ N * dom t := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (adelicGLHeight_pos g).le N)
            dsimp only [dom]
            rw [Set.indicator_of_mem hle_mem]
            linarith
  have hnum_eq : mirabolicCompletedNum Φ ω g a s =
      mirabolicZeta n (mirabolicCentered n (mirabolicTheta Φ g) a) ω s := by
    unfold mirabolicCompletedNum
    rw [hg_det, Complex.ofReal_one, Complex.one_cpow, one_mul]
  rw [hnum_eq]
  unfold mirabolicZeta Thesis.Tate.zeta
  calc ‖∫ t, Thesis.Tate.twist (mirabolicCentered n (mirabolicTheta Φ g) a)
          ω ((n : ℂ) * s) t ∂Idele.classSlice K‖
      ≤ ∫ t, ‖Thesis.Tate.twist (mirabolicCentered n (mirabolicTheta Φ g) a)
          ω ((n : ℂ) * s) t‖ ∂Idele.classSlice K :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t, (adelicGLHeight g) ^ N * dom t ∂Idele.classSlice K :=
        integral_mono (integrable_mirabolicCentered_twist hΦ ω g a s).norm
          (hdom_int.const_mul _) hpt_bd
    _ = I_dom * (adelicGLHeight g) ^ N := by
        rw [integral_const_mul, mul_comm]

/-- Uniform ball polynomial height bound on **both** `mirabolicCompletedNum Φ ω g a s` and its
complex derivative `deriv (mirabolicCompletedNum Φ ω g a) s` across all `g ∈ AdelicGL n K` with
`determinantModulus n K g = 1` and all `s ∈ Metric.ball s₀ R`. -/
theorem mirabolicCompletedNum_and_deriv_uniform_ball_bound
    {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (a : Idele K) (s₀ : ℂ) {R : ℝ} (hR : 0 < R) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
      ∀ (ω : CFT.Hecke K) (g : AdelicGL n K), determinantModulus n K g = 1 →
        ∀ s ∈ Metric.ball s₀ R,
          ‖mirabolicCompletedNum Φ ω g a s‖ ≤ C * (adelicGLHeight g) ^ N ∧
            ‖deriv (mirabolicCompletedNum Φ ω g a) s‖ ≤ C * (adelicGLHeight g) ^ N := by
  have hR1 : 0 ≤ R + 1 := by linarith
  obtain ⟨C, N, hC_nn, hbd⟩ :=
    mirabolicCompletedNum_uniform_closedBall_bound hΦ a s₀ (R + 1) hR1
  refine ⟨C, N, hC_nn, fun ω g hg_det s hs_ball => ?_⟩
  have hs_sub : s ∈ Metric.closedBall s₀ (R + 1) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hs_ball)
  refine ⟨hbd ω g hg_det s hs_sub, ?_⟩
  have hdiff : Differentiable ℂ (mirabolicCompletedNum Φ ω g a) :=
    fun z => (analyticAt_mirabolicCompletedNum hΦ ω g a z).differentiableAt
  have hsphere_sub : Metric.sphere s 1 ⊆ Metric.closedBall s₀ (R + 1) := by
    intro z hz
    rw [Metric.mem_sphere] at hz
    rw [Metric.mem_closedBall]
    have hs_dist : dist s s₀ < R := Metric.mem_ball.mp hs_ball
    calc dist z s₀ ≤ dist z s + dist s s₀ := dist_triangle z s s₀
      _ ≤ 1 + R := by linarith
      _ = R + 1 := add_comm 1 R
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (c := s) (R := 1) (C := C * (adelicGLHeight g) ^ N)
    zero_lt_one hdiff.diffContOnCl fun z hz => hbd ω g hg_det z (hsphere_sub hz)
  simpa only [div_one] using hcauchy

end TruthMines.Core.NumberTheory.Automorphic.Global
