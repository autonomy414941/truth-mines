/-
Copyright (c) 2026 Truth Mines Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.PSeries
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
public import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
public import Mathlib.NumberTheory.ModularForms.LFunction
public import TruthMines.SquarefreeSmallConductorConverse.AtkinLehnerGroup

/-!
# Paired Hecke Mellin Inversion and Analytic Continuation on the Upper Half-Plane

This module establishes the analytic engine connecting Dirichlet series functional equations to
slash identities under the determinant-`1` Fricke involution `frickeGL M hM = !![0, -1/√M; √M, 0]`:

1. `fourierCuspSeries A`: for any polynomial-growth sequence `A : ℕ → ℂ` with `A 0 = 0`, the
   Fourier series `∑' n, A n * exp (2π i n τ)` defines a holomorphic function on `ℍ` (`MDiff`),
   decays exponentially as `Im(τ) → ∞` (`IsZeroAtImInfty`), is invariant under `transGL (r : ℝ)`
   for `r : ℤ` and under `-1 : GL (Fin 2) ℝ` for even weight `k`, and agrees with any `CuspForm`
   whose `qExpansion 1` coefficients equal `A`.
2. `hecke_paired_fricke_slash`: if `Λ_A, Λ_B : ℂ → ℂ` are entire of finite order in vertical
   strips, represent the completed Dirichlet series `(√M / (2π))^s Γ(s) ∑ A_n n^{-s}` and
   `(√M / (2π))^s Γ(s) ∑ B_n n^{-s}` on some right half-plane, and satisfy
   `Λ_A (k - s) = ε * Λ_B s`, then on all of `ℍ`:
   `fourierCuspSeries A ∣[k] frickeGL M hM = (I ^ (-k) * ε) • fourierCuspSeries B`.
   The vertical-strip `O(1 / (1 + t^2))` decay is proved directly from `Complex.Gamma_add_one` and
   `PhragmenLindelof.vertical_strip` without requiring Stirling's asymptotic formula.
3. `completedLSeries_of_fricke_slash`: the exact converse (necessity) direction via `IsStrongFEPair`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Complex Real Set Filter Asymptotics MeasureTheory UpperHalfPlane ModularForm
open scoped Topology Manifold MatrixGroups ModularForm

namespace TruthMines.SquarefreeSmallConductorConverse

/-! ### Section 1: Polynomial-Growth Cusp Series on `ℍ` -/

/-- A sequence `A : ℕ → ℂ` has polynomial cusp growth if `A 0 = 0` and `‖A n‖ ≤ C * n ^ B`
for all `n ≥ 1`. -/
def HasPolyGrowth (A : ℕ → ℂ) : Prop :=
  A 0 = 0 ∧ ∃ (C : ℝ) (B : ℕ), 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ‖A n‖ ≤ C * (n : ℝ) ^ B

lemma HasPolyGrowth.mul_bounded {A c : ℕ → ℂ} (hA : HasPolyGrowth A)
    (hc : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ‖c n‖ ≤ K) :
    HasPolyGrowth (fun n => c n * A n) := by
  rcases hA with ⟨hA0, C, B, hC, hbound⟩
  rcases hc with ⟨K, hK, hcbound⟩
  refine ⟨by simp [hA0], K * C, B, mul_nonneg hK hC, fun n hn => ?_⟩
  calc ‖c n * A n‖ = ‖c n‖ * ‖A n‖ := norm_mul _ _
    _ ≤ K * (C * (n : ℝ) ^ B) := mul_le_mul (hcbound n) (hbound n hn) (norm_nonneg _) hK
    _ = (K * C) * (n : ℝ) ^ B := by ring

/-- Individual Fourier term `A n * exp (2π i n z)` on `ℂ`. -/
def fourierCuspTerm (A : ℕ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  A n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * z)

/-- The cusp Fourier series `F_A(τ) = ∑_{n ≥ 0} A_n e^{2π i n τ}` on the upper half-plane `ℍ`. -/
def fourierCuspSeries (A : ℕ → ℂ) (τ : ℍ) : ℂ :=
  ∑' n : ℕ, fourierCuspTerm A n (τ : ℂ)

lemma norm_fourierCuspTerm (A : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    ‖fourierCuspTerm A n z‖ = ‖A n‖ * Real.exp (-2 * Real.pi * (n : ℝ) * z.im) := by
  dsimp [fourierCuspTerm]
  rw [norm_mul, Complex.norm_exp]
  congr 2
  simp [Complex.mul_re, Complex.mul_im]

/-- Summability of `n ^ B * exp (-c * n)` for `c > 0` via `summable_pow_mul_geometric_of_norm_lt_one`. -/
lemma summable_pow_mul_exp_neg (B : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => (n : ℝ) ^ B * Real.exp (-c * (n : ℝ))) := by
  have hr : ‖Real.exp (-c)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  refine (summable_pow_mul_geometric_of_norm_lt_one B hr).congr (fun n => ?_)
  rw [← Real.exp_nat_mul]
  congr 2
  ring

lemma fourierCuspTerm_norm_le {A : ℕ → ℂ} {C : ℝ} {B : ℕ}
    (hA0 : A 0 = 0) (hbound : ∀ n : ℕ, 1 ≤ n → ‖A n‖ ≤ C * (n : ℝ) ^ B)
    {y₀ : ℝ} (hy₀ : 0 < y₀) {z : ℂ} (hz : y₀ ≤ z.im) (n : ℕ) :
    ‖fourierCuspTerm A n z‖ ≤
      (C * (n : ℝ) ^ B * Real.exp (-Real.pi * y₀ * (n : ℝ))) * Real.exp (-Real.pi * z.im) := by
  rw [norm_fourierCuspTerm]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [hA0, norm_zero, zero_mul]
    have h0 : 0 ≤ C := by
      have h1 := hbound 1 le_rfl
      simp only [Nat.cast_one, one_pow, mul_one] at h1
      exact (norm_nonneg _).trans h1
    rcases Nat.eq_zero_or_pos B with rfl | hB
    · positivity
    · simp [Nat.ne_of_gt hB]
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hzim : 0 < z.im := hy₀.trans_le hz
    have hpi : 0 < Real.pi := Real.pi_pos
    have hexp : Real.exp (-2 * Real.pi * (n : ℝ) * z.im) ≤
        Real.exp (-Real.pi * y₀ * (n : ℝ)) * Real.exp (-Real.pi * z.im) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : Real.pi * y₀ * (n : ℝ) ≤ Real.pi * z.im * (n : ℝ) := by gcongr
      have h2 : Real.pi * z.im * 1 ≤ Real.pi * z.im * (n : ℝ) := by gcongr
      linarith
    have hA_le : ‖A n‖ ≤ C * (n : ℝ) ^ B := hbound n hn
    have hCB_nonneg : 0 ≤ C * (n : ℝ) ^ B := (norm_nonneg _).trans hA_le
    calc ‖A n‖ * Real.exp (-2 * Real.pi * (n : ℝ) * z.im)
      _ ≤ (C * (n : ℝ) ^ B) *
          (Real.exp (-Real.pi * y₀ * (n : ℝ)) * Real.exp (-Real.pi * z.im)) :=
          mul_le_mul hA_le hexp (Real.exp_nonneg _) hCB_nonneg
      _ = (C * (n : ℝ) ^ B * Real.exp (-Real.pi * y₀ * (n : ℝ))) *
          Real.exp (-Real.pi * z.im) := by ring

lemma fourierCuspTerm_summable {A : ℕ → ℂ} (hA : HasPolyGrowth A) {z : ℂ} (hz : 0 < z.im) :
    Summable (fun n : ℕ => fourierCuspTerm A n z) := by
  rcases hA with ⟨hA0, C, B, _, hbound⟩
  have h_major : Summable (fun n : ℕ =>
      (C * (n : ℝ) ^ B * Real.exp (-Real.pi * z.im * (n : ℝ))) * Real.exp (-Real.pi * z.im)) := by
    have hc : 0 < Real.pi * z.im := mul_pos Real.pi_pos hz
    have h1 := (summable_pow_mul_exp_neg B hc).mul_left C
    have h2 := h1.mul_right (Real.exp (-Real.pi * z.im))
    refine h2.congr (fun n => ?_)
    have hex : -(Real.pi * z.im) * (n : ℝ) = -Real.pi * z.im * (n : ℝ) := by ring
    rw [hex]; ring
  exact Summable.of_norm_bounded h_major (fourierCuspTerm_norm_le hA0 hbound hz le_rfl)

/-- Uniform exponential decay of `fourierCuspSeries A` on `{τ : ℍ | y₀ ≤ τ.im}` (`y₀ > 0`). -/
lemma fourierCuspSeries_exp_decay {A : ℕ → ℂ} (hA : HasPolyGrowth A) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ τ : ℍ, y₀ ≤ τ.im →
      ‖fourierCuspSeries A τ‖ ≤ K₀ * Real.exp (-Real.pi * τ.im) := by
  rcases hA with ⟨hA0, C, B, hC, hbound⟩
  have hc : 0 < Real.pi * y₀ := mul_pos Real.pi_pos hy₀
  have hsum : Summable (fun n : ℕ => C * (n : ℝ) ^ B * Real.exp (-Real.pi * y₀ * (n : ℝ))) := by
    refine ((summable_pow_mul_exp_neg B hc).mul_left C).congr (fun n => ?_)
    have hex : -(Real.pi * y₀) * (n : ℝ) = -Real.pi * y₀ * (n : ℝ) := by ring
    rw [hex]; ring
  refine ⟨∑' n : ℕ, (C * (n : ℝ) ^ B * Real.exp (-Real.pi * y₀ * (n : ℝ))),
    tsum_nonneg (fun n => by positivity), fun τ hτ => ?_⟩
  dsimp [fourierCuspSeries]
  have hmaj : Summable (fun n : ℕ =>
      (C * (n : ℝ) ^ B * Real.exp (-Real.pi * y₀ * (n : ℝ))) * Real.exp (-Real.pi * τ.im)) :=
    hsum.mul_right (Real.exp (-Real.pi * τ.im))
  have hterm : ∀ n : ℕ, ‖fourierCuspTerm A n (τ : ℂ)‖ ≤
      (C * (n : ℝ) ^ B * Real.exp (-Real.pi * y₀ * (n : ℝ))) * Real.exp (-Real.pi * τ.im) :=
    fourierCuspTerm_norm_le hA0 hbound hy₀ hτ
  calc ‖∑' n : ℕ, fourierCuspTerm A n (τ : ℂ)‖
    _ ≤ ∑' n : ℕ, ‖fourierCuspTerm A n (τ : ℂ)‖ :=
        norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hmaj)
    _ ≤ ∑' n : ℕ, (C * (n : ℝ) ^ B * Real.exp (-Real.pi * y₀ * (n : ℝ))) *
          Real.exp (-Real.pi * τ.im) :=
        Summable.tsum_le_tsum hterm
          (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hmaj) hmaj
    _ = (∑' n : ℕ, (C * (n : ℝ) ^ B * Real.exp (-Real.pi * y₀ * (n : ℝ)))) *
          Real.exp (-Real.pi * τ.im) :=
        tsum_mul_right

lemma fourierCuspSeries_isZeroAtImInfty {A : ℕ → ℂ} (hA : HasPolyGrowth A) :
    IsZeroAtImInfty (fourierCuspSeries A) := by
  obtain ⟨K₀, _, hdecay⟩ := fourierCuspSeries_exp_decay hA zero_lt_one
  rw [IsZeroAtImInfty, Filter.ZeroAtFilter, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (g := fun τ : ℍ => K₀ * Real.exp (-Real.pi * τ.im))
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · rw [atImInfty, eventually_comap]
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy τ hτ
    subst hτ
    exact hdecay τ hy
  · have h1 : Tendsto (fun y : ℝ => K₀ * Real.exp (-Real.pi * y)) atTop (𝓝 (K₀ * 0)) := by
      refine Tendsto.const_mul K₀ ?_
      apply Real.tendsto_exp_atBot.comp
      exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos) tendsto_id
    rw [mul_zero] at h1
    exact h1.comp Filter.tendsto_comap

/-- Any polynomial-growth cusp Fourier series is holomorphic (`MDiff`) on `ℍ`. -/
lemma fourierCuspSeries_mdifferentiable {A : ℕ → ℂ} (hA : HasPolyGrowth A) :
    MDiff (fourierCuspSeries A) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hdiff_half : ∀ y₀ : ℝ, 0 < y₀ →
      DifferentiableOn ℂ (fun w : ℂ => ∑' n : ℕ, fourierCuspTerm A n w) {w : ℂ | y₀ < w.im} := by
    intro y₀ hy₀
    rcases hA with ⟨hA0, C, B, _, hbound⟩
    have hc : 0 < Real.pi * y₀ := mul_pos Real.pi_pos hy₀
    have hu : Summable (fun n : ℕ =>
        (C * (n : ℝ) ^ B * Real.exp (-Real.pi * y₀ * (n : ℝ))) * Real.exp (-Real.pi * y₀)) := by
      refine (((summable_pow_mul_exp_neg B hc).mul_left C).mul_right
        (Real.exp (-Real.pi * y₀))).congr (fun n => ?_)
      have hex : -(Real.pi * y₀) * (n : ℝ) = -Real.pi * y₀ * (n : ℝ) := by ring
      rw [hex]; ring
    refine Complex.differentiableOn_tsum_of_summable_norm hu (fun n => ?_)
      (isOpen_lt continuous_const Complex.continuous_im) (fun n w hw => ?_)
    · unfold fourierCuspTerm
      fun_prop
    · rw [Set.mem_ofPred_eq] at hw
      have hw_le : y₀ ≤ w.im := le_of_lt hw
      have h1 := fourierCuspTerm_norm_le hA0 hbound hy₀ hw_le n
      have h2 : Real.exp (-Real.pi * w.im) ≤ Real.exp (-Real.pi * y₀) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
      exact h1.trans (mul_le_mul_of_nonneg_left h2
        (nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1) (Real.exp_pos _)))
  have hdiff_all : DifferentiableOn ℂ (fun w : ℂ => ∑' n : ℕ, fourierCuspTerm A n w)
      {w : ℂ | 0 < w.im} := by
    intro z hz
    have hz_pos : 0 < z.im := by rwa [Set.mem_ofPred_eq] at hz
    have hy₀ : 0 < z.im / 2 := half_pos hz_pos
    have hz_mem : z ∈ {w : ℂ | z.im / 2 < w.im} := by
      rw [Set.mem_ofPred_eq]; exact half_lt_self hz_pos
    have hopen : IsOpen {w : ℂ | z.im / 2 < w.im} :=
      isOpen_lt continuous_const Complex.continuous_im
    exact ((hdiff_half (z.im / 2) hy₀).differentiableAt
      (hopen.mem_nhds hz_mem)).differentiableWithinAt
  refine hdiff_all.congr (fun z hz => ?_)
  have hz_pos : 0 < z.im := by rwa [Set.mem_ofPred_eq] at hz
  simp [fourierCuspSeries, ofComplex_apply_of_im_pos hz_pos]

/-- Determinant-`1` slash action evaluation formula without conjugation or determinant factors. -/
lemma slash_apply_of_det_eq_one {k : ℤ} {g : GL (Fin 2) ℝ} (hg : g.det.val = 1)
    (f : ℍ → ℂ) (τ : ℍ) :
    (f ∣[k] g) τ = f (g • τ) * denom g τ ^ (-k) := by
  rw [ModularForm.slash_apply]
  simp [σ, hg]

/-- Any cusp Fourier series is invariant under integer translations `transGL (r : ℝ)` (`r : ℤ`). -/
lemma fourierCuspSeries_slash_transGL (A : ℕ → ℂ) (k : ℤ) (r : ℤ) :
    fourierCuspSeries A ∣[k] transGL (r : ℝ) = fourierCuspSeries A := by
  ext τ
  rw [slash_apply_of_det_eq_one (transGL_det (r : ℝ))]
  have hpos : 0 < (transGL (r : ℝ)).det.val := by rw [transGL_det]; exact zero_lt_one
  have hdenom : denom (transGL (r : ℝ)) τ = 1 := by
    dsimp [denom]
    change (((transGL (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℝ) : ℂ) * (τ : ℂ) +
      (((transGL (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℝ) : ℂ) = 1
    simp
  have hsmul : ((transGL (r : ℝ) • τ : ℍ) : ℂ) = (τ : ℂ) + (r : ℂ) := by
    rw [coe_smul_of_det_pos hpos, hdenom, div_one]
    dsimp [num]
    change (((transGL (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℝ) : ℂ) * (τ : ℂ) +
      (((transGL (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℝ) : ℂ) = (τ : ℂ) + (r : ℂ)
    simp
  rw [hdenom, one_zpow, mul_one]
  dsimp [fourierCuspSeries, fourierCuspTerm]
  congr 1
  ext n
  rw [hsmul]
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((τ : ℂ) + (r : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (τ : ℂ) +
        (((n : ℤ) * r : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Any cusp Fourier series is invariant under `-1 : GL (Fin 2) ℝ` at even weight `k`. -/
lemma fourierCuspSeries_slash_neg_one (A : ℕ → ℂ) {k : ℤ} (hk : Even k) :
    fourierCuspSeries A ∣[k] (-1 : GL (Fin 2) ℝ) = fourierCuspSeries A := by
  have hdet : (-1 : GL (Fin 2) ℝ).det.val = 1 := by
    change (-1 : Matrix (Fin 2) (Fin 2) ℝ).det = 1
    simp [Matrix.det_fin_two]
  have hpos : 0 < (-1 : GL (Fin 2) ℝ).det.val := by rw [hdet]; exact zero_lt_one
  ext τ
  rw [slash_apply_of_det_eq_one hdet]
  have hdenom : denom (-1 : GL (Fin 2) ℝ) τ = -1 := by
    dsimp [denom]
    change (((-1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℝ) : ℂ) * (τ : ℂ) +
      (((-1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℝ) : ℂ) = -1
    simp
  have hnum : num (-1 : GL (Fin 2) ℝ) τ = -(τ : ℂ) := by
    dsimp [num]
    change (((-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℝ) : ℂ) * (τ : ℂ) +
      (((-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℝ) : ℂ) = -(τ : ℂ)
    simp
  have hsmul : (-1 : GL (Fin 2) ℝ) • τ = τ := by
    ext
    rw [coe_smul_of_det_pos hpos, hnum, hdenom, neg_div_neg_eq, div_one]
  have hzpow : (-1 : ℂ) ^ (-k) = 1 := hk.neg.neg_one_zpow
  rw [hsmul, hdenom, hzpow, mul_one]

/-- The `qExpansion 1` coefficients of any `CuspForm` on an arithmetic subgroup with period `1`
satisfy `HasPolyGrowth` and reconstruct the cusp form via `fourierCuspSeries`. -/
lemma cuspForm_hasPolyGrowth_and_eq_fourierCuspSeries
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ} (hk : 0 < k)
    (hper1 : (1 : ℝ) ∈ Γ.strictPeriods) (F : CuspForm Γ k) :
    HasPolyGrowth (fun n => (qExpansion 1 F).coeff n) ∧
      fourierCuspSeries (fun n => (qExpansion 1 F).coeff n) = (F : ℍ → ℂ) := by
  have h0 : (qExpansion 1 F).coeff 0 = 0 :=
    CuspFormClass.qExpansion_coeff_zero F one_pos hper1
  obtain ⟨C₀, hC₀⟩ := CuspFormClass.exists_bound F
  have hC₀_nonneg : 0 ≤ C₀ := by
    have hI := hC₀ UpperHalfPlane.I
    have hI_im : (UpperHalfPlane.I : ℍ).im = 1 := UpperHalfPlane.I_im
    rw [hI_im, Real.one_rpow, div_one] at hI
    exact (norm_nonneg _).trans hI
  set B : ℕ := ⌈(k : ℝ) / 2⌉₊
  have hk_pos_R : (0 : ℝ) < (k : ℝ) / 2 := by positivity
  refine ⟨⟨h0, C₀ * Real.exp (2 * Real.pi), B, by positivity, fun n hn => ?_⟩, ?_⟩
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hy : 0 < (1 : ℝ) / (n : ℝ) := div_pos one_pos hn_pos
    have hcoeff := ModularFormClass.qExpansion_coeff_eq_intervalIntegral F one_pos hper1 n hy
    simp only [Complex.ofReal_one, div_one, one_mul] at hcoeff
    dsimp only
    rw [hcoeff]
    have h_im_u : ∀ u : ℝ, 0 < ((u : ℂ) + ↑((1 : ℝ) / (n : ℝ)) * Complex.I).im := by
      intro u; simpa using hy
    have hint_bound : ∀ u ∈ Set.uIoc (0 : ℝ) 1,
        ‖1 / Function.Periodic.qParam 1 (u + ↑((1 : ℝ) / (n : ℝ)) * Complex.I) ^ n *
          F ⟨u + ↑((1 : ℝ) / (n : ℝ)) * Complex.I, h_im_u u⟩‖ ≤
          Real.exp (2 * Real.pi) * (C₀ * (n : ℝ) ^ B) := by
      intro u _
      rw [norm_mul, one_div, norm_inv, norm_pow]
      have hq_norm : ‖Function.Periodic.qParam 1 ((u : ℂ) + ↑((1 : ℝ) / (n : ℝ)) * Complex.I)‖ =
          Real.exp (-2 * Real.pi / (n : ℝ)) := by
        simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, Complex.norm_exp]
        congr 1
        simp [Complex.mul_re, Complex.mul_im]
        ring
      rw [hq_norm, ← Real.exp_nat_mul]
      have hexp_eq : ((n : ℝ) * (-2 * Real.pi / (n : ℝ))) = -(2 * Real.pi) := by
        field_simp [hn_pos.ne']
      rw [hexp_eq, Real.exp_neg, inv_inv]
      set τ_u : ℍ := ⟨(u : ℂ) + ↑((1 : ℝ) / (n : ℝ)) * Complex.I, h_im_u u⟩
      have hF_le : ‖F τ_u‖ ≤ C₀ / τ_u.im ^ ((k : ℝ) / 2) := hC₀ τ_u
      have him_eq : τ_u.im = 1 / (n : ℝ) := by simp [τ_u]
      rw [him_eq, one_div, Real.inv_rpow hn_pos.le, div_inv_eq_mul] at hF_le
      have hrpow_le : (n : ℝ) ^ ((k : ℝ) / 2) ≤ (n : ℝ) ^ B := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (Nat.le_ceil _)
      have hF_le' : ‖F τ_u‖ ≤ C₀ * (n : ℝ) ^ B :=
        hF_le.trans (mul_le_mul_of_nonneg_left hrpow_le hC₀_nonneg)
      exact mul_le_mul_of_nonneg_left hF_le' (Real.exp_nonneg _)
    have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const hint_bound
    simpa [mul_comm, mul_left_comm, mul_assoc] using hnorm_int
  · ext τ
    have : Fact (IsCusp OnePoint.infty Γ) := ⟨Γ.isCusp_of_mem_strictPeriods one_pos hper1⟩
    have hsum := UpperHalfPlane.hasSum_qExpansion one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex F hper1)
      (ModularFormClass.holo F) (ModularFormClass.bdd_at_infty F) τ
    dsimp [fourierCuspSeries, fourierCuspTerm]
    refine (hsum.congr_fun (fun n => ?_)).tsum_eq
    simp only [smul_eq_mul, Function.Periodic.qParam, Complex.ofReal_one, div_one,
      ← Complex.exp_nat_mul]
    congr 2
    ring

/-! ### Section 2: Scaled Imaginary-Axis Slice, Gamma Decay, and Phragmén–Lindelöf Strip Bound -/

/-- Scaled imaginary-axis restriction `g_A(y) = F_A(i y / √M)` for `y ∈ ℝ`. -/
def cuspRealSlice (M : ℕ) (A : ℕ → ℂ) (y : ℝ) : ℂ :=
  fourierCuspSeries A (ofComplex (Complex.I * ((y / Real.sqrt (M : ℝ) : ℝ) : ℂ)))

lemma cuspRealSlice_continuousAt {M : ℕ} (hM : 0 < M) {A : ℕ → ℂ} (hA : HasPolyGrowth A)
    {y : ℝ} (hy : 0 < y) :
    ContinuousAt (cuspRealSlice M A) y := by
  have hs_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hM)
  have hmap_cont : Continuous (fun t : ℝ => Complex.I * ((t / Real.sqrt (M : ℝ) : ℝ) : ℂ)) := by
    fun_prop
  have hz_im : 0 < (Complex.I * ((y / Real.sqrt (M : ℝ) : ℝ) : ℂ)).im := by
    simpa using div_pos hy hs_pos
  have hofC : ContinuousAt ofComplex
      (Complex.I * ((y / Real.sqrt (M : ℝ) : ℝ) : ℂ)) :=
    (UpperHalfPlane.mdifferentiableAt_ofComplex hz_im).continuousAt
  unfold cuspRealSlice
  exact ContinuousAt.comp (f := fun t : ℝ => Complex.I * ((t / Real.sqrt (M : ℝ) : ℝ) : ℂ))
    (g := fun z : ℂ => fourierCuspSeries A (ofComplex z))
    ((fourierCuspSeries_mdifferentiable hA).continuous.continuousAt.comp hofC)
    hmap_cont.continuousAt

lemma cuspRealSlice_continuousOn {M : ℕ} (hM : 0 < M) {A : ℕ → ℂ} (hA : HasPolyGrowth A) :
    ContinuousOn (cuspRealSlice M A) (Ioi 0) :=
  fun _ hy => (cuspRealSlice_continuousAt hM hA hy).continuousWithinAt

lemma cuspRealSlice_hasSum {M : ℕ} (hM : 0 < M) {A : ℕ → ℂ} (hA : HasPolyGrowth A)
    {y : ℝ} (hy : 0 < y) :
    HasSum (fun n : ℕ =>
      A n * (Real.exp (-(2 * Real.pi / Real.sqrt (M : ℝ) * (n : ℝ)) * y) : ℂ))
      (cuspRealSlice M A y) := by
  have hs_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hM)
  have hz_im : 0 < (Complex.I * ((y / Real.sqrt (M : ℝ) : ℝ) : ℂ)).im := by
    simpa using div_pos hy hs_pos
  have hsum := (fourierCuspTerm_summable hA hz_im).hasSum
  dsimp [cuspRealSlice, fourierCuspSeries]
  rw [ofComplex_apply_of_im_pos hz_im]
  refine hsum.congr_fun (fun n => ?_)
  dsimp [fourierCuspTerm]
  congr 1
  have hex : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
      (Complex.I * ((y / Real.sqrt (M : ℝ) : ℝ) : ℂ)) =
      ((-(2 * Real.pi / Real.sqrt (M : ℝ) * (n : ℝ)) * y : ℝ) : ℂ) := by
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    push_cast
    calc 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
          (Complex.I * ((y : ℂ) / (Real.sqrt (M : ℝ) : ℂ)))
      _ = 2 * (Real.pi : ℂ) * (n : ℂ) * (Complex.I * Complex.I) *
          ((y : ℂ) / (Real.sqrt (M : ℝ) : ℂ)) := by ring
      _ = -(2 * (Real.pi : ℂ) / (Real.sqrt (M : ℝ) : ℂ) * (n : ℂ)) * (y : ℂ) := by
          rw [hI2]; ring
  rw [hex, Complex.ofReal_exp]

/-- Polynomial blowup bound `‖cuspRealSlice M A y‖ ≤ K / y ^ (B + 2)` valid for all `y > 0`. -/
lemma cuspRealSlice_norm_le_inv_pow {M : ℕ} (hM : 0 < M) {A : ℕ → ℂ} (hA : HasPolyGrowth A) :
    ∃ (K : ℝ) (m : ℕ), 0 ≤ K ∧ ∀ y : ℝ, 0 < y →
      ‖cuspRealSlice M A y‖ ≤ K / y ^ m := by
  rcases hA with ⟨hA0, C, B, hC, hbound⟩
  have hs_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hM)
  set c : ℝ := 2 * Real.pi / Real.sqrt (M : ℝ)
  have hc_pos : 0 < c := div_pos (by positivity) hs_pos
  set m : ℕ := B + 2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by dsimp [m]; positivity
  set L : ℝ := ((m : ℝ) / c) ^ m
  have hsum_inv : Summable (fun n : ℕ => C * L * (1 / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left (C * L)
  refine ⟨∑' n : ℕ, C * L * (1 / (n : ℝ) ^ 2), m,
    tsum_nonneg (fun n => by dsimp [L]; positivity), fun y hy => ?_⟩
  have hA' : HasPolyGrowth A := ⟨hA0, C, B, hC, hbound⟩
  have hhas := cuspRealSlice_hasSum hM hA' hy
  rw [← hhas.tsum_eq]
  have hterm : ∀ n : ℕ,
      ‖A n * (Real.exp (-(c * (n : ℝ)) * y) : ℂ)‖ ≤
        (C * L * (1 / (n : ℝ) ^ 2)) * (1 / y ^ m) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hA0]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      have hstep : c * (n : ℝ) * y / (m : ℝ) ≤ Real.exp (c * (n : ℝ) * y / (m : ℝ)) :=
        (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
      have hpow : (c * (n : ℝ) * y / (m : ℝ)) ^ m ≤ Real.exp (c * (n : ℝ) * y) := by
        calc (c * (n : ℝ) * y / (m : ℝ)) ^ m
          _ ≤ (Real.exp (c * (n : ℝ) * y / (m : ℝ))) ^ m :=
              pow_le_pow_left₀ (by positivity) hstep m
          _ = Real.exp ((m : ℝ) * (c * (n : ℝ) * y / (m : ℝ))) := (Real.exp_nat_mul _ m).symm
          _ = Real.exp (c * (n : ℝ) * y) := by rw [mul_div_cancel₀ _ hm_pos.ne']
      have hexp_le : Real.exp (-(c * (n : ℝ)) * y) ≤ L / ((n : ℝ) ^ m * y ^ m) := by
        have hneg : -(c * (n : ℝ)) * y = -(c * (n : ℝ) * y) := by ring
        rw [hneg, Real.exp_neg, le_div_iff₀ (mul_pos (pow_pos hn_pos m) (pow_pos hy m)),
          inv_mul_le_iff₀ (Real.exp_pos _)]
        calc (n : ℝ) ^ m * y ^ m
          _ = L * (c * (n : ℝ) * y / (m : ℝ)) ^ m := by
              dsimp only [L]
              rw [div_pow (m : ℝ) c, div_pow (c * (n : ℝ) * y) (m : ℝ), mul_pow, mul_pow]
              have hc_ne : c ^ m ≠ 0 := pow_ne_zero m hc_pos.ne'
              have hm_ne : (m : ℝ) ^ m ≠ 0 := pow_ne_zero m hm_pos.ne'
              field_simp [hc_ne, hm_ne]
          _ ≤ L * Real.exp (c * (n : ℝ) * y) :=
              mul_le_mul_of_nonneg_left hpow (by dsimp [L]; positivity)
          _ = Real.exp (c * (n : ℝ) * y) * L := mul_comm _ _
      calc ‖A n‖ * Real.exp (-(c * (n : ℝ)) * y)
        _ ≤ (C * (n : ℝ) ^ B) * (L / ((n : ℝ) ^ m * y ^ m)) :=
            mul_le_mul (hbound n hn) hexp_le (Real.exp_nonneg _)
              (mul_nonneg hC (pow_nonneg hn_pos.le B))
        _ = (C * L * (1 / (n : ℝ) ^ 2)) * (1 / y ^ m) := by
            dsimp [m]
            rw [pow_add]
            have hnB_ne : (n : ℝ) ^ B ≠ 0 := pow_ne_zero B hn_pos.ne'
            have hn2_ne : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hn_pos.ne'
            have hym_ne : y ^ (B + 2) ≠ 0 := pow_ne_zero (B + 2) hy.ne'
            field_simp [hnB_ne, hn2_ne, hym_ne]
  have hmaj : Summable (fun n : ℕ => (C * L * (1 / (n : ℝ) ^ 2)) * (1 / y ^ m)) :=
    hsum_inv.mul_right (1 / y ^ m)
  calc ‖∑' n : ℕ, A n * (Real.exp (-(c * (n : ℝ)) * y) : ℂ)‖
    _ ≤ ∑' n : ℕ, ‖A n * (Real.exp (-(c * (n : ℝ)) * y) : ℂ)‖ :=
        norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hmaj)
    _ ≤ ∑' n : ℕ, (C * L * (1 / (n : ℝ) ^ 2)) * (1 / y ^ m) :=
        Summable.tsum_le_tsum hterm
          (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hmaj) hmaj
    _ = (∑' n : ℕ, C * L * (1 / (n : ℝ) ^ 2)) / y ^ m := by
        rw [tsum_mul_right, mul_one_div]

/-- `cuspRealSlice M A` is `MellinConvergent` at every `s` with sufficiently large `s.re`. -/
lemma cuspRealSlice_exists_mellinConvergent {M : ℕ} (hM : 0 < M)
    {A : ℕ → ℂ} (hA : HasPolyGrowth A) :
    ∃ σ₁ : ℝ, 0 < σ₁ ∧ ∀ s : ℂ, σ₁ < s.re → MellinConvergent (cuspRealSlice M A) s := by
  obtain ⟨K₁, m, hK₁, h_near_zero⟩ := cuspRealSlice_norm_le_inv_pow hM hA
  have hs_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hM)
  obtain ⟨K₂, hK₂, h_at_top⟩ :=
    fourierCuspSeries_exp_decay hA (y₀ := 1 / Real.sqrt (M : ℝ)) (div_pos one_pos hs_pos)
  refine ⟨(m : ℝ) + 1, by positivity, fun s hs => ?_⟩
  rw [MellinConvergent, ← Ioc_union_Ioi_eq_Ioi (@zero_le_one ℝ _ _ _ _), integrableOn_union]
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ => (t : ℂ) ^ (s - 1) • cuspRealSlice M A t) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    have ht_pos : 0 < t := ht
    have hc1 : ContinuousAt (fun x : ℝ => (x : ℂ) ^ (s - 1)) t :=
      (continuousAt_cpow_const (ofReal_mem_slitPlane.mpr ht_pos)).comp
        Complex.continuous_ofReal.continuousAt
    exact (hc1.smul (cuspRealSlice_continuousAt hM hA ht_pos)).continuousWithinAt
  constructor
  · refine Integrable.mono'
      (g := fun t : ℝ => K₁ * t ^ (s.re - 1 - (m : ℝ))) ?_
      (hmeas.mono_set Ioc_subset_Ioi_self) ?_
    · change IntegrableOn (fun t : ℝ => K₁ * t ^ (s.re - 1 - (m : ℝ))) (Ioc 0 1)
      rw [← integrableOn_Icc_iff_integrableOn_Ioc]
      exact ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul K₁))
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1, sub_re, one_re]
      calc t ^ (s.re - 1) * ‖cuspRealSlice M A t‖
        _ ≤ t ^ (s.re - 1) * (K₁ / t ^ m) :=
            mul_le_mul_of_nonneg_left (h_near_zero t ht.1) (Real.rpow_nonneg ht.1.le _)
        _ = K₁ * t ^ (s.re - 1 - (m : ℝ)) := by
            rw [← Real.rpow_natCast t m, div_eq_mul_inv, ← Real.rpow_neg ht.1.le,
              mul_left_comm, ← Real.rpow_add ht.1, ← sub_eq_add_neg]
  · set c' : ℝ := Real.pi / Real.sqrt (M : ℝ)
    have hc'_pos : 0 < c' := div_pos Real.pi_pos hs_pos
    have hgamma := Real.GammaIntegral_convergent (s := s.re) (by linarith)
    have hgamma_scaled : IntegrableOn
        (fun t : ℝ => K₂ * c' ^ (1 - s.re) *
          (Real.exp (-(c' * t)) * (c' * t) ^ (s.re - 1))) (Ioi 1) := by
      have hcomp : IntegrableOn
          (fun t : ℝ => Real.exp (-(c' * t)) * (c' * t) ^ (s.re - 1)) (Ioi 0) := by
        have h0 : c' * 0 = 0 := mul_zero c'
        rw [← h0, ← integrableOn_Ioi_comp_mul_left_iff _ 0 hc'_pos] at hgamma
        exact hgamma
      exact (hcomp.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul _
    refine Integrable.mono' hgamma_scaled (hmeas.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    have ht_pos : 0 < t := zero_lt_one.trans ht
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, sub_re, one_re]
    have hz_im : 0 < (Complex.I * ((t / Real.sqrt (M : ℝ) : ℝ) : ℂ)).im := by
      simpa using div_pos ht_pos hs_pos
    set τ_t : ℍ := ofComplex (Complex.I * ((t / Real.sqrt (M : ℝ) : ℝ) : ℂ))
    have hτ_im_eq : τ_t.im = t / Real.sqrt (M : ℝ) := by
      dsimp [τ_t]
      rw [← coe_im, ofComplex_apply_of_im_pos hz_im]
      simp
    have hτ_im : 1 / Real.sqrt (M : ℝ) ≤ τ_t.im := by
      rw [hτ_im_eq]
      exact div_le_div_of_nonneg_right (le_of_lt ht) hs_pos.le
    have hslice_le : ‖cuspRealSlice M A t‖ ≤ K₂ * Real.exp (-(c' * t)) := by
      have h1 : ‖fourierCuspSeries A τ_t‖ ≤ K₂ * Real.exp (-Real.pi * τ_t.im) :=
        h_at_top τ_t hτ_im
      rw [hτ_im_eq] at h1
      have h_exp_arg : -Real.pi * (t / Real.sqrt (M : ℝ)) = -(c' * t) := by
        dsimp [c']; ring
      rw [h_exp_arg] at h1
      exact h1
    calc t ^ (s.re - 1) * ‖cuspRealSlice M A t‖
      _ ≤ t ^ (s.re - 1) * (K₂ * Real.exp (-(c' * t))) :=
          mul_le_mul_of_nonneg_left hslice_le (Real.rpow_nonneg ht_pos.le _)
      _ = K₂ * c' ^ (1 - s.re) * (Real.exp (-(c' * t)) * (c' * t) ^ (s.re - 1)) := by
          rw [Real.mul_rpow hc'_pos.le ht_pos.le]
          have hcancel : c' ^ (1 - s.re) * c' ^ (s.re - 1) = 1 := by
            rw [← Real.rpow_add hc'_pos]
            norm_num
          calc t ^ (s.re - 1) * (K₂ * Real.exp (-(c' * t)))
            _ = K₂ * Real.exp (-(c' * t)) * (1 * t ^ (s.re - 1)) := by ring
            _ = K₂ * Real.exp (-(c' * t)) *
                  ((c' ^ (1 - s.re) * c' ^ (s.re - 1)) * t ^ (s.re - 1)) := by rw [hcancel]
            _ = K₂ * c' ^ (1 - s.re) *
                  (Real.exp (-(c' * t)) * (c' ^ (s.re - 1) * t ^ (s.re - 1))) := by ring

/-! ### Section 3: Completed Dirichlet Series, Vertical Decay, and Paired Hecke Mellin Inversion -/

/-- Standard finite-order growth in vertical strips (Weil 1967): on every closed vertical strip
`a ≤ Re(s) ≤ b`, `‖Λ(s)‖ ≤ C * exp (B * (1 + |Im(s)|) ^ N_ord)` for some `N_ord, C, B`.
Includes "bounded in vertical strips" as the case `N_ord = 0, B = 0`. -/
def HasFiniteOrderInStrips (Λ : ℂ → ℂ) : Prop :=
  ∀ a b : ℝ, a ≤ b → ∃ (N_ord : ℕ) (C B : ℝ), 0 < C ∧ 0 ≤ B ∧
    ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖Λ s‖ ≤ C * Real.exp (B * (1 + |s.im|) ^ N_ord)

/-- Hecke-normalized completed Dirichlet series package at level scale `M > 0`:
`Λ` is entire, has finite order in vertical strips, and agrees on some right half-plane `Re(s) > σ₀`
with `∑_{n ≥ 0} (√M / (2π))^s Γ(s) A_n n^{-s}`. -/
structure CompletedLSeries (M : ℕ) (A : ℕ → ℂ) (Λ : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ Λ
  finite_order : HasFiniteOrderInStrips Λ
  hasSum_right : ∃ σ₀ : ℝ, ∀ s : ℂ, σ₀ < s.re →
    HasSum (fun n : ℕ =>
      ((Real.sqrt (M : ℝ) / (2 * Real.pi) : ℝ) : ℂ) ^ s * Complex.Gamma s * A n / (n : ℂ) ^ s)
      (Λ s)

/-- Uniform horizontal bound `‖Γ(s)‖ ≤ ℝ.Γ(Re(s))` for `Re(s) > 0` from Euler's integral. -/
lemma norm_Gamma_le_Gamma_re {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Real.Gamma_eq_integral hs, Complex.GammaIntegral]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  have hx_pos : 0 < x := hx
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
    Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, sub_re, one_re]

/-- Stirling-free quartic vertical decay `‖Γ(σ + i t)‖ ≤ C_Γ / (1 + |t|) ^ 4` for `σ > 0`
via four applications of `Complex.Gamma_add_one`. -/
lemma norm_Gamma_vertical_decay {σ : ℝ} (hσ : 0 < σ) :
    ∃ C_Γ : ℝ, 0 < C_Γ ∧ ∀ t : ℝ,
      ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_Γ / (1 + |t|) ^ 4 := by
  set c₀ : ℝ := min σ 1 / 2
  have hc₀_pos : 0 < c₀ := half_pos (lt_min hσ zero_lt_one)
  refine ⟨Real.Gamma (σ + 4) / c₀ ^ 4,
    div_pos (Real.Gamma_pos_of_pos (by linarith)) (pow_pos hc₀_pos 4), fun t => ?_⟩
  set z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hfactor : ∀ j : ℕ, c₀ * (1 + |t|) ≤ ‖z + (j : ℂ)‖ := by
    intro j
    have hre : (z + (j : ℂ)).re = σ + (j : ℝ) := by simp [z]
    have him : (z + (j : ℂ)).im = t := by simp [z]
    have h1 : σ ≤ ‖z + (j : ℂ)‖ := by
      calc σ ≤ σ + (j : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg j)
        _ = (z + (j : ℂ)).re := hre.symm
        _ ≤ |(z + (j : ℂ)).re| := le_abs_self _
        _ ≤ ‖z + (j : ℂ)‖ := Complex.abs_re_le_norm _
    have h2 : |t| ≤ ‖z + (j : ℂ)‖ := by
      rw [← him]
      exact Complex.abs_im_le_norm _
    have hc1 : c₀ ≤ σ / 2 := by dsimp [c₀]; linarith [min_le_left σ 1]
    have hc2 : c₀ ≤ 1 / 2 := by dsimp [c₀]; linarith [min_le_right σ 1]
    have hc2t : c₀ * |t| ≤ (1 / 2) * |t| :=
      mul_le_mul_of_nonneg_right hc2 (abs_nonneg t)
    linarith
  have hz_ne : ∀ j : ℕ, z + (j : ℂ) ≠ 0 := by
    intro j hj
    have hle := hfactor j
    rw [hj, norm_zero] at hle
    have hpos : 0 < c₀ * (1 + |t|) := mul_pos hc₀_pos (by positivity)
    linarith
  have hshift : Complex.Gamma (z + 4) =
      (z + 3) * (z + 2) * (z + 1) * z * Complex.Gamma z := by
    have hs0 : Complex.Gamma (z + 1) = z * Complex.Gamma z := by
      simpa using Complex.Gamma_add_one z (by simpa using hz_ne 0)
    have hs1 : Complex.Gamma (z + 2) = (z + 1) * Complex.Gamma (z + 1) := by
      have : z + 2 = (z + 1) + 1 := by ring
      rw [this, Complex.Gamma_add_one (z + 1) (by simpa using hz_ne 1)]
    have hs2 : Complex.Gamma (z + 3) = (z + 2) * Complex.Gamma (z + 2) := by
      have : z + 3 = (z + 2) + 1 := by ring
      rw [this, Complex.Gamma_add_one (z + 2) (by simpa using hz_ne 2)]
    have hs3 : Complex.Gamma (z + 4) = (z + 3) * Complex.Gamma (z + 3) := by
      have : z + 4 = (z + 3) + 1 := by ring
      rw [this, Complex.Gamma_add_one (z + 3) (by simpa using hz_ne 3)]
    rw [hs3, hs2, hs1, hs0]
    ring
  have hre4 : (z + 4).re = σ + 4 := by simp [z]
  have hΓ4 : ‖Complex.Gamma (z + 4)‖ ≤ Real.Gamma (σ + 4) := by
    rw [← hre4]
    exact norm_Gamma_le_Gamma_re (by rw [hre4]; linarith)
  rw [hshift, norm_mul, norm_mul, norm_mul, norm_mul] at hΓ4
  have hprod_ge : (c₀ * (1 + |t|)) ^ 4 ≤
      ‖z + 3‖ * ‖z + 2‖ * ‖z + 1‖ * ‖z‖ := by
    have f0 : c₀ * (1 + |t|) ≤ ‖z‖ := by simpa using hfactor 0
    have f1 : c₀ * (1 + |t|) ≤ ‖z + 1‖ := by simpa using hfactor 1
    have f2 : c₀ * (1 + |t|) ≤ ‖z + 2‖ := by simpa using hfactor 2
    have f3 : c₀ * (1 + |t|) ≤ ‖z + 3‖ := by simpa using hfactor 3
    have hpos_b : 0 ≤ c₀ * (1 + |t|) := by positivity
    calc (c₀ * (1 + |t|)) ^ 4
      _ = ((c₀ * (1 + |t|)) * (c₀ * (1 + |t|))) * (c₀ * (1 + |t|)) * (c₀ * (1 + |t|)) := by ring
      _ ≤ (‖z + 3‖ * ‖z + 2‖) * ‖z + 1‖ * ‖z‖ := by
          gcongr
  rw [le_div_iff₀ (by positivity)]
  calc ‖Complex.Gamma z‖ * (1 + |t|) ^ 4
    _ = ((c₀ * (1 + |t|)) ^ 4 * ‖Complex.Gamma z‖) / c₀ ^ 4 := by
        rw [mul_pow]
        field_simp [hc₀_pos.ne']
    _ ≤ ((‖z + 3‖ * ‖z + 2‖ * ‖z + 1‖ * ‖z‖) * ‖Complex.Gamma z‖) / c₀ ^ 4 := by
        gcongr
    _ ≤ Real.Gamma (σ + 4) / c₀ ^ 4 := by
        gcongr

/-- Identification of `Λ` with `mellin (cuspRealSlice M A)` and `O((1 + |t|)^{-4})` vertical decay
on every abscissa `σ` sufficiently far to the right. -/
lemma completedLSeries_eq_mellin_and_line_decay {M : ℕ} (hM : 0 < M)
    {A : ℕ → ℂ} (hA : HasPolyGrowth A) {Λ : ℂ → ℂ} (hΛ : CompletedLSeries M A Λ) :
    ∃ σ₂ : ℝ, 0 < σ₂ ∧ ∀ σ : ℝ, σ₂ < σ →
      MellinConvergent (cuspRealSlice M A) (σ : ℂ) ∧
      (∀ t : ℝ, Λ ((σ : ℂ) + (t : ℂ) * Complex.I) =
        mellin (cuspRealSlice M A) ((σ : ℂ) + (t : ℂ) * Complex.I)) ∧
      (∃ C_σ : ℝ, 0 < C_σ ∧ ∀ t : ℝ,
        ‖Λ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_σ / (1 + |t|) ^ 4) := by
  obtain ⟨σ₁, hσ₁_pos, hmconv⟩ := cuspRealSlice_exists_mellinConvergent hM hA
  obtain ⟨σ₀, hsum_right⟩ := hΛ.hasSum_right
  rcases hA with ⟨hA0, C, B, hC, hbound⟩
  have hA' : HasPolyGrowth A := ⟨hA0, C, B, hC, hbound⟩
  refine ⟨max σ₁ (max σ₀ ((B : ℝ) + 2)), lt_of_lt_of_le hσ₁_pos (le_max_left _ _),
    fun σ hσ => ?_⟩
  have hσ_gt_σ₁ : σ₁ < σ := (le_max_left _ _).trans_lt hσ
  have hσ_gt_σ₀ : σ₀ < σ := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hσ
  have hσ_gt_B : (B : ℝ) + 2 < σ := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hσ
  have hσ_pos : 0 < σ := hσ₁_pos.trans hσ_gt_σ₁
  have hsM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hM)
  set c : ℝ := 2 * Real.pi / Real.sqrt (M : ℝ)
  have hc_pos : 0 < c := div_pos (by positivity) hsM_pos
  set p : ℕ → ℝ := fun n => c * (n : ℝ)
  have hp : ∀ n : ℕ, A n = 0 ∨ 0 < p n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Or.inl hA0
    · exact Or.inr (mul_pos hc_pos (by exact_mod_cast hn))
  have hdir_summable : Summable (fun n : ℕ => ‖A n‖ / (n : ℝ) ^ σ) := by
    have hmaj : Summable (fun n : ℕ => C * (n : ℝ) ^ ((B : ℝ) - σ)) :=
      (Real.summable_nat_rpow.mpr (by linarith)).mul_left C
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hmaj
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [hA0, norm_zero, zero_div, Nat.cast_zero]
      exact mul_nonneg hC (Real.rpow_nonneg (le_refl (0 : ℝ)) _)
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      calc ‖A n‖ / (n : ℝ) ^ σ
        _ ≤ (C * (n : ℝ) ^ B) / (n : ℝ) ^ σ :=
            div_le_div_of_nonneg_right (hbound n hn) (Real.rpow_nonneg hn_pos.le _)
        _ = C * (n : ℝ) ^ ((B : ℝ) - σ) := by
            rw [← Real.rpow_natCast (n : ℝ) B, mul_div_assoc, ← Real.rpow_sub hn_pos]
  have hp_summable : ∀ s : ℂ, s.re = σ → Summable (fun n : ℕ => ‖A n‖ / (p n) ^ s.re) := by
    intro s hs_re
    rw [hs_re]
    have h1 := hdir_summable.mul_left (c ^ (-σ))
    refine h1.congr (fun n => ?_)
    dsimp [p]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hA0]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [Real.mul_rpow hc_pos.le hn_pos.le, Real.rpow_neg hc_pos.le]
      ring
  have hmellin_eq : ∀ t : ℝ,
      Λ ((σ : ℂ) + (t : ℂ) * Complex.I) =
        mellin (cuspRealSlice M A) ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    intro t
    set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    have hs_re : s.re = σ := by simp [s]
    have hm := hasSum_mellin (a := A) (p := p) (F := cuspRealSlice M A) (s := s)
      hp (by rw [hs_re]; exact hσ_pos)
      (fun y hy => by
        refine (cuspRealSlice_hasSum hM hA' hy).congr_fun (fun n => ?_)
        dsimp [p, c])
      (hp_summable s hs_re)
    have hL := hsum_right s (by rw [hs_re]; exact hσ_gt_σ₀)
    refine hL.unique (hm.congr_fun (fun n => ?_))
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hA0]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      dsimp [p]
      have hcinv : ((Real.sqrt (M : ℝ) / (2 * Real.pi) : ℝ) : ℂ) ^ s = ((c : ℂ) ^ s)⁻¹ := by
        have hc_inv_eq : Real.sqrt (M : ℝ) / (2 * Real.pi) = c⁻¹ := by
          dsimp [c]; rw [inv_div]
        rw [hc_inv_eq, Complex.ofReal_inv,
          Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hc_pos.le]; exact Real.pi_pos.ne)]
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hc_pos.le hn_pos.le,
        Complex.ofReal_natCast, hcinv]
      have hc_cpow_ne : (c : ℂ) ^ s ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
        exact Or.inl (Complex.ofReal_ne_zero.mpr hc_pos.ne')
      have hn_cpow_ne : (n : ℂ) ^ s ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
        exact Or.inl (Nat.cast_ne_zero.mpr hn.ne')
      field_simp [hc_cpow_ne, hn_cpow_ne]
  obtain ⟨C_Γ, hC_Γ_pos, hΓ_decay⟩ := norm_Gamma_vertical_decay hσ_pos
  set r_M : ℝ := Real.sqrt (M : ℝ) / (2 * Real.pi)
  have hr_M_pos : 0 < r_M := div_pos hsM_pos (by positivity)
  set S_A : ℝ := ∑' n : ℕ, ‖A n‖ / (n : ℝ) ^ σ
  have hS_A_nonneg : 0 ≤ S_A := tsum_nonneg (fun _ => by positivity)
  set C_σ : ℝ := r_M ^ σ * C_Γ * (S_A + 1)
  have hC_σ_pos : 0 < C_σ := by dsimp [C_σ]; positivity
  refine ⟨hmconv (σ : ℂ) (by simpa using hσ_gt_σ₁), hmellin_eq, C_σ, hC_σ_pos, fun t => ?_⟩
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hs_re : s.re = σ := by simp [s]
  have hL := hsum_right s (by rw [hs_re]; exact hσ_gt_σ₀)
  rw [← hL.tsum_eq]
  have hterm_le : ∀ n : ℕ,
      ‖((r_M : ℂ) ^ s * Complex.Gamma s * A n / (n : ℂ) ^ s)‖ ≤
        (r_M ^ σ * ‖Complex.Gamma s‖) * (‖A n‖ / (n : ℝ) ^ σ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hA0]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [norm_div, norm_mul, norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos hr_M_pos,
         ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, hs_re]
      exact le_of_eq (by ring)
  have hmaj : Summable (fun n : ℕ => (r_M ^ σ * ‖Complex.Gamma s‖) * (‖A n‖ / (n : ℝ) ^ σ)) :=
    hdir_summable.mul_left _
  calc ‖∑' n : ℕ, (r_M : ℂ) ^ s * Complex.Gamma s * A n / (n : ℂ) ^ s‖
    _ ≤ ∑' n : ℕ, ‖(r_M : ℂ) ^ s * Complex.Gamma s * A n / (n : ℂ) ^ s‖ :=
        norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hmaj)
    _ ≤ ∑' n : ℕ, (r_M ^ σ * ‖Complex.Gamma s‖) * (‖A n‖ / (n : ℝ) ^ σ) :=
        Summable.tsum_le_tsum hterm_le
          (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hmaj) hmaj
    _ = (r_M ^ σ * ‖Complex.Gamma s‖) * S_A := tsum_mul_left
    _ ≤ (r_M ^ σ * (C_Γ / (1 + |t|) ^ 4)) * (S_A + 1) := by
        have h1 : ‖Complex.Gamma s‖ ≤ C_Γ / (1 + |t|) ^ 4 := hΓ_decay t
        have h2 : S_A ≤ S_A + 1 := le_add_of_nonneg_right zero_le_one
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hr_M_pos.le _)) h2
          hS_A_nonneg (by positivity)
    _ = C_σ / (1 + |t|) ^ 4 := by
        dsimp [C_σ]
        ring

/-- Uniform `O(1 / (1 + t^2))` vertical decay across a closed strip `[a, b]` (`a < b`) once
`O((1 + |t|)^{-4})` holds on both boundary lines `Re(w) = a` and `Re(w) = b`, via
`PhragmenLindelof.vertical_strip` applied to `(w - a + 1)^2 * Λ(w)`. -/
lemma vertical_strip_inv_one_add_sq_of_boundary_quartic {Λ : ℂ → ℂ}
    (hent : Differentiable ℂ Λ) (hord : HasFiniteOrderInStrips Λ)
    {a b C_bd : ℝ} (hab : a < b) (hC_bd : 0 < C_bd)
    (hleft : ∀ t : ℝ, ‖Λ ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_bd / (1 + |t|) ^ 4)
    (hright : ∀ t : ℝ, ‖Λ ((b : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_bd / (1 + |t|) ^ 4) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ u ∈ Icc a b, ∀ t : ℝ,
      ‖Λ ((u : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M₀ / (1 + t ^ 2) := by
  set P : ℂ → ℂ := fun w => (w - (a : ℂ) + 1) ^ 2
  set F : ℂ → ℂ := fun w => P w * Λ w
  have hF_diff : Differentiable ℂ F := by
    dsimp [F, P]
    exact ((differentiable_id.sub (differentiable_const _)).add
      (differentiable_const _)).pow 2 |>.mul hent
  have hP_upper : ∀ w : ℂ, a ≤ w.re → w.re ≤ b →
      ‖P w‖ ≤ (b - a + 1) ^ 2 * (1 + |w.im|) ^ 2 := by
    intro w hwa hwb
    dsimp [P]
    rw [norm_pow]
    have hw_eq : w - (a : ℂ) + 1 = ((w.re - a + 1 : ℝ) : ℂ) + (w.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    have h1 : ‖w - (a : ℂ) + 1‖ ≤ (b - a + 1) * (1 + |w.im|) := by
      rw [hw_eq]
      calc ‖((w.re - a + 1 : ℝ) : ℂ) + (w.im : ℂ) * Complex.I‖
        _ ≤ ‖((w.re - a + 1 : ℝ) : ℂ)‖ + ‖(w.im : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |w.re - a + 1| + |w.im| := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul,
              Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
        _ = (w.re - a + 1) + |w.im| := by rw [abs_of_pos (by linarith)]
        _ ≤ (b - a + 1) + (b - a + 1) * |w.im| := by
            have hba1 : 1 ≤ b - a + 1 := by linarith
            have hmul : 1 * |w.im| ≤ (b - a + 1) * |w.im| :=
              mul_le_mul_of_nonneg_right hba1 (abs_nonneg _)
            linarith
        _ = (b - a + 1) * (1 + |w.im|) := by ring
    calc ‖w - (a : ℂ) + 1‖ ^ 2
      _ ≤ ((b - a + 1) * (1 + |w.im|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (b - a + 1) ^ 2 * (1 + |w.im|) ^ 2 := mul_pow _ _ 2
  have hP_lower : ∀ w : ℂ, a ≤ w.re → (1 / 4 : ℝ) * (1 + w.im ^ 2) ≤ ‖P w‖ := by
    intro w hwa
    dsimp [P]
    rw [norm_pow]
    have hre : 1 ≤ ‖w - (a : ℂ) + 1‖ := by
      calc (1 : ℝ) ≤ w.re - a + 1 := by linarith
        _ = (w - (a : ℂ) + 1).re := by simp
        _ ≤ |(w - (a : ℂ) + 1).re| := le_abs_self _
        _ ≤ ‖w - (a : ℂ) + 1‖ := Complex.abs_re_le_norm _
    have him : |w.im| ≤ ‖w - (a : ℂ) + 1‖ := by
      have : (w - (a : ℂ) + 1).im = w.im := by simp
      rw [← this]
      exact Complex.abs_im_le_norm _
    have hhalf : (1 / 2 : ℝ) * (1 + |w.im|) ≤ ‖w - (a : ℂ) + 1‖ := by linarith
    calc (1 / 4 : ℝ) * (1 + w.im ^ 2)
      _ ≤ (1 / 4 : ℝ) * (1 + |w.im|) ^ 2 := by
          have habs2 : |w.im| ^ 2 = w.im ^ 2 := sq_abs w.im
          nlinarith [abs_nonneg w.im]
      _ = ((1 / 2 : ℝ) * (1 + |w.im|)) ^ 2 := by ring
      _ ≤ ‖w - (a : ℂ) + 1‖ ^ 2 := pow_le_pow_left₀ (by positivity) hhalf 2
  set C_top : ℝ := (b - a + 1) ^ 2 * C_bd
  have hC_top_pos : 0 < C_top := by
    dsimp [C_top]
    have : 0 < b - a + 1 := by linarith
    positivity
  have hbd_line : ∀ w : ℂ, (w.re = a ∧ (∀ t : ℝ, ‖Λ ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_bd / (1 + |t|) ^ 4)) ∨
      (w.re = b ∧ (∀ t : ℝ, ‖Λ ((b : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_bd / (1 + |t|) ^ 4)) →
      ‖F w‖ ≤ C_top := by
    intro w hw
    rcases hw with ⟨hwre, hline⟩ | ⟨hwre, hline⟩
    · have hw_eq : w = (a : ℂ) + (w.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hwre]
      have hP := hP_upper w (by rw [hwre]) (by rw [hwre]; exact hab.le)
      have hL : ‖Λ w‖ ≤ C_bd / (1 + |w.im|) ^ 4 := by
        have h1 := hline w.im; rwa [← hw_eq] at h1
      dsimp [F]
      rw [norm_mul]
      calc ‖P w‖ * ‖Λ w‖
        _ ≤ ((b - a + 1) ^ 2 * (1 + |w.im|) ^ 2) * (C_bd / (1 + |w.im|) ^ 4) :=
            mul_le_mul hP hL (norm_nonneg _) (by positivity)
        _ = C_top / (1 + |w.im|) ^ 2 := by
            dsimp [C_top]
            have hne : (1 + |w.im|) ^ 2 ≠ 0 := by positivity
            have hpow4 : (1 + |w.im|) ^ 4 = (1 + |w.im|) ^ 2 * (1 + |w.im|) ^ 2 := by ring
            rw [hpow4]
            field_simp [hne]
        _ ≤ C_top / 1 := by
            gcongr
            nlinarith [abs_nonneg w.im]
        _ = C_top := div_one _
    · have hw_eq : w = (b : ℂ) + (w.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hwre]
      have hP := hP_upper w (by rw [hwre]; exact hab.le) (by rw [hwre])
      have hL : ‖Λ w‖ ≤ C_bd / (1 + |w.im|) ^ 4 := by
        have h1 := hline w.im; rwa [← hw_eq] at h1
      dsimp [F]
      rw [norm_mul]
      calc ‖P w‖ * ‖Λ w‖
        _ ≤ ((b - a + 1) ^ 2 * (1 + |w.im|) ^ 2) * (C_bd / (1 + |w.im|) ^ 4) :=
            mul_le_mul hP hL (norm_nonneg _) (by positivity)
        _ = C_top / (1 + |w.im|) ^ 2 := by
            dsimp [C_top]
            have hne : (1 + |w.im|) ^ 2 ≠ 0 := by positivity
            have hpow4 : (1 + |w.im|) ^ 4 = (1 + |w.im|) ^ 2 * (1 + |w.im|) ^ 2 := by ring
            rw [hpow4]
            field_simp [hne]
        _ ≤ C_top / 1 := by
            gcongr
            nlinarith [abs_nonneg w.im]
        _ = C_top := div_one _
  -- Verify double-exponential growth condition for `PhragmenLindelof.vertical_strip`
  obtain ⟨N_ord, C_ord, B_ord, hC_ord, hB_ord, hΛ_ord⟩ := hord a b hab.le
  set c : ℝ := Real.pi / (2 * (b - a))
  have hc_pos : 0 < c := div_pos Real.pi_pos (by linarith)
  have hc_lt : c < Real.pi / (b - a) := by
    dsimp [c]
    have hba : 0 < b - a := sub_pos.mpr hab
    rw [div_lt_div_iff₀ (by positivity) hba]
    nlinarith [Real.pi_pos]
  set m : ℕ := N_ord + 2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by dsimp [m]; positivity
  set B_big : ℝ := (B_ord + 1) * ((m : ℝ) / c) ^ m * Real.exp c
  have hF_bigO : ∃ c' < Real.pi / (b - a), ∃ B',
      F =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Ioo a b)]
        fun z => Real.exp (B' * Real.exp (c' * |z.im|)) := by
    refine ⟨c, hc_lt, B_big, ?_⟩
    refine Asymptotics.IsBigO.of_bound ((b - a + 1) ^ 2 * C_ord) ?_
    rw [Filter.eventually_inf_principal]
    refine Eventually.of_forall (fun z hz => ?_)
    have hza : a ≤ z.re := le_of_lt hz.1
    have hzb : z.re ≤ b := le_of_lt hz.2
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hu1 : 1 ≤ 1 + |z.im| := le_add_of_nonneg_right (abs_nonneg _)
    have h_u_pow2 : (1 + |z.im|) ^ 2 ≤ Real.exp ((1 + |z.im|) ^ m) := by
      have h1 : (1 + |z.im|) ^ 2 ≤ (1 + |z.im|) ^ m :=
        pow_le_pow_right₀ hu1 (by dsimp [m]; omega)
      exact h1.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    have h_u_powN : (1 + |z.im|) ^ N_ord ≤ (1 + |z.im|) ^ m :=
      pow_le_pow_right₀ hu1 (by dsimp [m]; omega)
    have h_um_exp : (1 + |z.im|) ^ m ≤ ((m : ℝ) / c) ^ m * Real.exp c * Real.exp (c * |z.im|) := by
      have hstep : c * (1 + |z.im|) / (m : ℝ) ≤ Real.exp (c * (1 + |z.im|) / (m : ℝ)) :=
        (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
      have hpow : (c * (1 + |z.im|) / (m : ℝ)) ^ m ≤ Real.exp (c * (1 + |z.im|)) := by
        calc (c * (1 + |z.im|) / (m : ℝ)) ^ m
          _ ≤ (Real.exp (c * (1 + |z.im|) / (m : ℝ))) ^ m :=
              pow_le_pow_left₀ (by positivity) hstep m
          _ = Real.exp ((m : ℝ) * (c * (1 + |z.im|) / (m : ℝ))) := (Real.exp_nat_mul _ m).symm
          _ = Real.exp (c * (1 + |z.im|)) := by rw [mul_div_cancel₀ _ hm_pos.ne']
      calc (1 + |z.im|) ^ m
        _ = ((m : ℝ) / c) ^ m * (c * (1 + |z.im|) / (m : ℝ)) ^ m := by
            rw [div_pow (m : ℝ) c, div_pow (c * (1 + |z.im|)) (m : ℝ), mul_pow]
            have hc_ne : c ^ m ≠ 0 := pow_ne_zero m hc_pos.ne'
            have hm_ne : (m : ℝ) ^ m ≠ 0 := pow_ne_zero m hm_pos.ne'
            field_simp [hc_ne, hm_ne]
        _ ≤ ((m : ℝ) / c) ^ m * Real.exp (c * (1 + |z.im|)) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = ((m : ℝ) / c) ^ m * Real.exp c * Real.exp (c * |z.im|) := by
            rw [mul_add, mul_one, Real.exp_add, mul_assoc]
    dsimp [F]
    rw [norm_mul]
    calc ‖P z‖ * ‖Λ z‖
      _ ≤ ((b - a + 1) ^ 2 * (1 + |z.im|) ^ 2) *
          (C_ord * Real.exp (B_ord * (1 + |z.im|) ^ N_ord)) :=
          mul_le_mul (hP_upper z hza hzb) (hΛ_ord z hza hzb) (norm_nonneg _) (by positivity)
      _ = ((b - a + 1) ^ 2 * C_ord) *
          ((1 + |z.im|) ^ 2 * Real.exp (B_ord * (1 + |z.im|) ^ N_ord)) := by ring
      _ ≤ ((b - a + 1) ^ 2 * C_ord) *
          (Real.exp ((1 + |z.im|) ^ m) * Real.exp (B_ord * (1 + |z.im|) ^ m)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul h_u_pow2
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h_u_powN hB_ord))
            (Real.exp_nonneg _) (by positivity)
      _ = ((b - a + 1) ^ 2 * C_ord) * Real.exp ((B_ord + 1) * (1 + |z.im|) ^ m) := by
          rw [← Real.exp_add]
          congr 2
          ring
      _ ≤ ((b - a + 1) ^ 2 * C_ord) * Real.exp (B_big * Real.exp (c * |z.im|)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          calc (B_ord + 1) * (1 + |z.im|) ^ m
            _ ≤ (B_ord + 1) * (((m : ℝ) / c) ^ m * Real.exp c * Real.exp (c * |z.im|)) :=
                mul_le_mul_of_nonneg_left h_um_exp (by positivity)
            _ = B_big * Real.exp (c * |z.im|) := by dsimp [B_big]; ring
  refine ⟨4 * C_top, by positivity, fun u hu t => ?_⟩
  set w : ℂ := (u : ℂ) + (t : ℂ) * Complex.I
  have hw_re : w.re = u := by simp [w]
  have hw_im : w.im = t := by simp [w]
  have hFw : ‖F w‖ ≤ C_top :=
    PhragmenLindelof.vertical_strip hF_diff.diffContOnCl hF_bigO
      (fun z hz => hbd_line z (Or.inl ⟨hz, hleft⟩))
      (fun z hz => hbd_line z (Or.inr ⟨hz, hright⟩))
      (by rw [hw_re]; exact hu.1) (by rw [hw_re]; exact hu.2)
  dsimp [F] at hFw
  rw [norm_mul] at hFw
  have hPl : (1 / 4 : ℝ) * (1 + t ^ 2) ≤ ‖P w‖ := by
    rw [← hw_im]
    exact hP_lower w (by rw [hw_re]; exact hu.1)
  rw [le_div_iff₀ (by positivity)]
  calc ‖Λ w‖ * (1 + t ^ 2)
    _ = 4 * ((1 / 4 : ℝ) * (1 + t ^ 2) * ‖Λ w‖) := by ring
    _ ≤ 4 * (‖P w‖ * ‖Λ w‖) := by
        gcongr
    _ ≤ 4 * C_top := by linarith

/-- Paired Mellin inversion on `(0, ∞)` via rectangle contour shift and `mellinInv_mellin_eq`. -/
lemma cuspRealSlice_paired_inversion {M : ℕ} (hM : 0 < M) {k : ℤ}
    {A B : ℕ → ℂ} (hA : HasPolyGrowth A) (hB : HasPolyGrowth B)
    {Λ_A Λ_B : ℂ → ℂ} (hΛA : CompletedLSeries M A Λ_A) (hΛB : CompletedLSeries M B Λ_B)
    {ε : ℂ} (hfeq : ∀ s : ℂ, Λ_A ((k : ℂ) - s) = ε * Λ_B s) :
    ∀ y : ℝ, 0 < y →
      cuspRealSlice M A (1 / y) = ε * ((y : ℂ) ^ k) * cuspRealSlice M B y := by
  obtain ⟨σA, hσA_pos, hA_line⟩ := completedLSeries_eq_mellin_and_line_decay hM hA hΛA
  obtain ⟨σB, hσB_pos, hB_line⟩ := completedLSeries_eq_mellin_and_line_decay hM hB hΛB
  set σ : ℝ := max (max σA σB) ((k : ℝ) + 1) + 1
  have hσ_gt_A : σA < σ :=
    ((le_max_left σA σB).trans (le_max_left _ _)).trans_lt (lt_add_one _)
  have hσ_gt_B : σB < σ :=
    ((le_max_right σA σB).trans (le_max_left _ _)).trans_lt (lt_add_one _)
  have hσ_gt_k : (k : ℝ) < σ := by
    have : (k : ℝ) + 1 ≤ max (max σA σB) ((k : ℝ) + 1) := le_max_right _ _
    linarith
  obtain ⟨hmconvA, hmellinA, CA, hCA_pos, hdecayA⟩ := hA_line σ hσ_gt_A
  obtain ⟨hmconvB, hmellinB, CB, hCB_pos, hdecayB⟩ := hB_line σ hσ_gt_B
  set a : ℝ := (k : ℝ) - σ
  have hab : a < σ := by dsimp [a]; linarith
  set C_bd : ℝ := max CA ((‖ε‖ + 1) * CB)
  have hC_bd_pos : 0 < C_bd := lt_of_lt_of_le hCA_pos (le_max_left _ _)
  have hleft_A : ∀ t : ℝ, ‖Λ_A ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_bd / (1 + |t|) ^ 4 := by
    intro t
    have harg : (a : ℂ) + (t : ℂ) * Complex.I = (k : ℂ) - ((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) := by
      dsimp [a]; push_cast; ring
    rw [harg, hfeq, norm_mul]
    calc ‖ε‖ * ‖Λ_B ((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)‖
      _ ≤ (‖ε‖ + 1) * (CB / (1 + |-t|) ^ 4) := by
          refine mul_le_mul (by linarith) (hdecayB (-t)) (norm_nonneg _) (by positivity)
      _ = ((‖ε‖ + 1) * CB) / (1 + |t|) ^ 4 := by rw [abs_neg]; ring
      _ ≤ C_bd / (1 + |t|) ^ 4 :=
          div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  have hright_A : ∀ t : ℝ, ‖Λ_A ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_bd / (1 + |t|) ^ 4 :=
    fun t => (hdecayA t).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  obtain ⟨M₀, hM₀_pos, hstrip⟩ :=
    vertical_strip_inv_one_add_sq_of_boundary_quartic hΛA.entire hΛA.finite_order
      hab hC_bd_pos hleft_A hright_A
  have h_inv_sq_le : ∀ t : ℝ, 1 / (1 + |t|) ^ 4 ≤ 1 / (1 + t ^ 2) := by
    intro t
    rw [one_div_le_one_div (by positivity) (by positivity)]
    have habs2 : |t| ^ 2 = t ^ 2 := sq_abs t
    have hu : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t]
    have hu1 : 1 ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t]
    calc 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := hu
      _ ≤ (1 + |t|) ^ 2 * (1 + |t|) ^ 2 := le_mul_of_one_le_right (by positivity) hu1
      _ = (1 + |t|) ^ 4 := by ring
  have hvertA : VerticalIntegrable (mellin (cuspRealSlice M A)) σ := by
    rw [VerticalIntegrable]
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ => Λ_A ((σ : ℂ) + (t : ℂ) * Complex.I)) volume :=
      (hΛA.entire.continuous.comp (by fun_prop)).aestronglyMeasurable
    have hint_Λ : Integrable (fun t : ℝ => Λ_A ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
      refine Integrable.mono' (integrable_inv_one_add_sq.const_mul M₀) hmeas
        (Eventually.of_forall fun t => ?_)
      simpa [div_eq_mul_inv] using hstrip σ ⟨hab.le, le_rfl⟩ t
    exact hint_Λ.congr (Eventually.of_forall fun t => hmellinA t)
  have hvertB : VerticalIntegrable (mellin (cuspRealSlice M B)) σ := by
    rw [VerticalIntegrable]
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ => Λ_B ((σ : ℂ) + (t : ℂ) * Complex.I)) volume :=
      (hΛB.entire.continuous.comp (by fun_prop)).aestronglyMeasurable
    have hint_Λ : Integrable (fun t : ℝ => Λ_B ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
      refine Integrable.mono' (integrable_inv_one_add_sq.const_mul CB) hmeas
        (Eventually.of_forall fun t => ?_)
      have h1 := hdecayB t
      have h2 := mul_le_mul_of_nonneg_left (h_inv_sq_le t) hCB_pos.le
      calc ‖Λ_B ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        _ ≤ CB * (1 / (1 + |t|) ^ 4) := by simpa [div_eq_mul_inv] using h1
        _ ≤ CB * (1 + t ^ 2)⁻¹ := by simpa [one_div] using h2
    exact hint_Λ.congr (Eventually.of_forall fun t => hmellinB t)
  -- Evaluate for any `y > 0`
  intro y hy
  have hy_inv_pos : 0 < 1 / y := one_div_pos.mpr hy
  have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hinvA := mellinInv_mellin_eq σ (cuspRealSlice M A) hy_inv_pos hmconvA hvertA
    (cuspRealSlice_continuousAt hM hA hy_inv_pos)
  have hinvB := mellinInv_mellin_eq σ (cuspRealSlice M B) hy hmconvB hvertB
    (cuspRealSlice_continuousAt hM hB hy)
  set H : ℂ → ℂ := fun w => (y : ℂ) ^ w * Λ_A w
  have hH_diff : Differentiable ℂ H := by
    have hH_eq : H = fun w => Complex.exp (Complex.log (y : ℂ) * w) * Λ_A w := by
      ext w; dsimp [H]; rw [Complex.cpow_def_of_ne_zero hy_ne]
    rw [hH_eq]
    exact (Complex.differentiable_exp.comp
      ((differentiable_const _).mul differentiable_id)).mul hΛA.entire
  set Y₀ : ℝ := max (y ^ a) (y ^ σ)
  have hY₀_pos : 0 < Y₀ := lt_of_lt_of_le (Real.rpow_pos_of_pos hy a) (le_max_left _ _)
  have hy_rpow_le : ∀ u ∈ Icc a σ, y ^ u ≤ Y₀ := by
    intro u hu
    rcases le_or_gt 1 y with hy1 | hy1
    · exact (Real.rpow_le_rpow_of_exponent_le hy1 hu.2).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge hy hy1.le hu.1).trans (le_max_left _ _)
  have hH_strip_bound : ∀ u ∈ Icc a σ, ∀ t : ℝ,
      ‖H ((u : ℂ) + (t : ℂ) * Complex.I)‖ ≤ (Y₀ * M₀) * (1 + t ^ 2)⁻¹ := by
    intro u hu t
    dsimp [H]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
    have hre : ((u : ℂ) + (t : ℂ) * Complex.I).re = u := by simp
    rw [hre]
    calc y ^ u * ‖Λ_A ((u : ℂ) + (t : ℂ) * Complex.I)‖
      _ ≤ Y₀ * (M₀ / (1 + t ^ 2)) :=
          mul_le_mul (hy_rpow_le u hu) (hstrip u hu t) (norm_nonneg _) hY₀_pos.le
      _ = (Y₀ * M₀) * (1 + t ^ 2)⁻¹ := by ring
  have hH_vert_int : ∀ u ∈ Icc a σ,
      Integrable (fun t : ℝ => H ((u : ℂ) + (t : ℂ) * Complex.I)) := by
    intro u hu
    refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (Y₀ * M₀))
      ((hH_diff.continuous.comp (by fun_prop)).aestronglyMeasurable)
      (Eventually.of_forall fun t => hH_strip_bound u hu t)
  -- Shift the vertical line integral of `H` from `Re(w) = σ` to `Re(w) = a` via Cauchy's theorem
  have hshift_int :
      (∫ t : ℝ, H ((σ : ℂ) + (t : ℂ) * Complex.I)) =
        (∫ t : ℝ, H ((a : ℂ) + (t : ℂ) * Complex.I)) := by
    have hrect : ∀ T : ℝ,
        Complex.I * (∫ t : ℝ in (-T)..T, H ((σ : ℂ) + (t : ℂ) * Complex.I)) -
          Complex.I * (∫ t : ℝ in (-T)..T, H ((a : ℂ) + (t : ℂ) * Complex.I)) =
          (∫ u : ℝ in a..σ, H ((u : ℂ) + (T : ℂ) * Complex.I)) -
            (∫ u : ℝ in a..σ, H ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) := by
      intro T
      set z₁ : ℂ := (a : ℂ) + ((-T : ℝ) : ℂ) * Complex.I
      set z₂ : ℂ := (σ : ℂ) + (T : ℂ) * Complex.I
      have h1 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H z₁ z₂
        hH_diff.differentiableOn
      have hz₁_re : z₁.re = a := by simp [z₁]
      have hz₁_im : z₁.im = -T := by simp [z₁]
      have hz₂_re : z₂.re = σ := by simp [z₂]
      have hz₂_im : z₂.im = T := by simp [z₂]
      rw [hz₁_re, hz₁_im, hz₂_re, hz₂_im] at h1
      simp only [smul_eq_mul] at h1
      linear_combination h1
    have h_horiz_zero : ∀ sgn : ℝ, |sgn| = 1 →
        Tendsto (fun T : ℝ => ∫ u : ℝ in a..σ, H ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I))
          atTop (𝓝 0) := by
      intro sgn hsgn
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero'
        (g := fun T : ℝ => (σ - a) * (Y₀ * M₀) * (1 + T ^ 2)⁻¹)
        (Eventually.of_forall fun _ => norm_nonneg _)
        (Eventually.of_forall fun T => ?_) ?_
      · have huIoc : Set.uIoc a σ ⊆ Icc a σ := by
          rw [Set.uIoc_of_le hab.le]; exact Ioc_subset_Icc_self
        have hbd_u : ∀ u ∈ Set.uIoc a σ,
            ‖H ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖ ≤
              (Y₀ * M₀) * (1 + T ^ 2)⁻¹ := by
          intro u hu
          have hsq : (sgn * T) ^ 2 = T ^ 2 := by
            rw [mul_pow, ← sq_abs sgn, hsgn, one_pow, one_mul]
          simpa [hsq] using hH_strip_bound u (huIoc hu) (sgn * T)
        have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd_u
        rw [abs_of_pos (sub_pos.mpr hab)] at hint
        linarith
      · have h_inv : Tendsto (fun T : ℝ => (1 + T ^ 2)⁻¹) atTop (𝓝 0) := by
          apply Tendsto.inv_tendsto_atTop
          exact tendsto_const_nhds.add_atTop (Filter.tendsto_pow_atTop (by norm_num))
        simpa using h_inv.const_mul ((σ - a) * (Y₀ * M₀))
    have htop := h_horiz_zero 1 (by norm_num)
    have hbot := h_horiz_zero (-1) (by norm_num)
    simp only [one_mul, neg_one_mul] at htop hbot
    have hdiff_rhs : Tendsto (fun T : ℝ =>
        (∫ u : ℝ in a..σ, H ((u : ℂ) + (T : ℂ) * Complex.I)) -
          (∫ u : ℝ in a..σ, H ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)))
        atTop (𝓝 0) := by
      simpa using htop.sub hbot
    have hleft_tend := (intervalIntegral_tendsto_integral
      (hH_vert_int σ ⟨hab.le, le_rfl⟩) tendsto_neg_atTop_atBot tendsto_id).const_mul Complex.I
    have hright_tend := (intervalIntegral_tendsto_integral
      (hH_vert_int a ⟨le_rfl, hab.le⟩) tendsto_neg_atTop_atBot tendsto_id).const_mul Complex.I
    have hdiff_lhs := (hleft_tend.sub hright_tend).congr hrect
    have heq0 : Complex.I * (∫ t : ℝ, H ((σ : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I * (∫ t : ℝ, H ((a : ℂ) + (t : ℂ) * Complex.I)) = 0 :=
      tendsto_nhds_unique hdiff_lhs hdiff_rhs
    have hmul : Complex.I * ((∫ t : ℝ, H ((σ : ℂ) + (t : ℂ) * Complex.I)) -
        (∫ t : ℝ, H ((a : ℂ) + (t : ℂ) * Complex.I))) = 0 := by
      linear_combination heq0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left Complex.I_ne_zero)
  -- Express `cuspRealSlice M A (1 / y)` and `cuspRealSlice M B y` via `H`
  have hA_eq_H : cuspRealSlice M A (1 / y) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, H ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    rw [← hinvA, mellinInv, Complex.real_smul]
    congr 1
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp [H]
    rw [← hmellinA t]
    congr 1
    rw [one_div, Complex.ofReal_inv,
      Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hy.le]; exact Real.pi_pos.ne),
      Complex.cpow_neg, inv_inv]
  have hHa_eq_B : (∫ t : ℝ, H ((a : ℂ) + (t : ℂ) * Complex.I)) =
      (ε * (y : ℂ) ^ k) *
        ∫ t : ℝ, (y : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
          mellin (cuspRealSlice M B) ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    rw [← MeasureTheory.integral_neg_eq_self (fun t : ℝ => H ((a : ℂ) + (t : ℂ) * Complex.I))]
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp [H]
    have harg : (a : ℂ) + ((-t : ℝ) : ℂ) * Complex.I =
        (k : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I) := by
      dsimp [a]; push_cast; ring
    rw [harg, hfeq, hmellinB t, sub_eq_add_neg, Complex.cpow_add _ _ hy_ne, Complex.cpow_intCast]
    ring
  rw [hA_eq_H, hshift_int, hHa_eq_B]
  have hB_mellinInv : cuspRealSlice M B y =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, (y : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
          mellin (cuspRealSlice M B) ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    rw [← hinvB, mellinInv, Complex.real_smul]
    rfl
  rw [hB_mellinInv]
  ring

/-- Identity theorem on `ℍ`: two holomorphic functions on `ℍ` that agree along the positive
imaginary axis `{ofComplex (I * (y / s)) | y > 0}` (`s > 0`) are equal everywhere on `ℍ`. -/
lemma eq_of_mdifferentiable_eq_on_imag_axis {f₁ f₂ : ℍ → ℂ}
    (hf₁ : MDiff f₁) (hf₂ : MDiff f₂) {s : ℝ} (hs : 0 < s)
    (heq : ∀ y : ℝ, 0 < y →
      f₁ (ofComplex (Complex.I * ((y / s : ℝ) : ℂ))) =
        f₂ (ofComplex (Complex.I * ((y / s : ℝ) : ℂ)))) :
    f₁ = f₂ := by
  set U : Set ℂ := {z : ℂ | 0 < z.im}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hU_conv : Convex ℝ U := by
    intro z₁ hz₁ z₂ hz₂ u v hu hv huv
    rw [Set.mem_ofPred_eq] at hz₁ hz₂ ⊢
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · simp only [zero_add] at huv; subst huv
      nlinarith
    · have hvz : 0 ≤ v * z₂.im := mul_nonneg hv hz₂.le
      nlinarith
  have h1 : AnalyticOnNhd ℂ (f₁ ∘ ofComplex) U :=
    (UpperHalfPlane.mdifferentiable_iff.mp hf₁).analyticOnNhd hU_open
  have h2 : AnalyticOnNhd ℂ (f₂ ∘ ofComplex) U :=
    (UpperHalfPlane.mdifferentiable_iff.mp hf₂).analyticOnNhd hU_open
  set z₀ : ℂ := Complex.I * ((1 / s : ℝ) : ℂ)
  have hz₀ : z₀ ∈ U := by
    rw [Set.mem_ofPred_eq]; simpa [z₀] using div_pos one_pos hs
  set seq : ℕ → ℂ := fun m => Complex.I * (((1 + 1 / ((m : ℝ) + 1)) / s : ℝ) : ℂ)
  have hseq_ne : ∀ m : ℕ, seq m ≠ z₀ := by
    intro m hm
    have him := congr_arg Complex.im hm
    simp only [seq, z₀, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul, zero_add] at him
    have hdiv : 1 + 1 / ((m : ℝ) + 1) = 1 := (div_left_inj' hs.ne').mp him
    have hpos : 0 < 1 / ((m : ℝ) + 1) := div_pos one_pos (by positivity)
    linarith
  have hseq_tend : Tendsto seq atTop (𝓝[≠] z₀) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun m => Set.mem_compl_singleton_iff.mpr (hseq_ne m)⟩
    have hreal : Tendsto (fun m : ℕ => (1 + 1 / ((m : ℝ) + 1)) / s) atTop (𝓝 (1 / s)) := by
      have hinv0 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hadd := ((tendsto_const_nhds (x := (1 : ℝ))).add hinv0).div_const s
      rwa [add_zero] at hadd
    exact (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal))
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, (f₁ ∘ ofComplex) z = (f₂ ∘ ofComplex) z := by
    refine hseq_tend.frequently ((Eventually.of_forall fun m : ℕ => ?_).frequently)
    have hy_pos : 0 < 1 + 1 / ((m : ℝ) + 1) := by positivity
    exact heq _ hy_pos
  have heqOn := h1.eqOn_of_preconnected_of_frequently_eq h2 hU_conv.isPreconnected hz₀ hfreq
  ext τ
  have hτ_mem : (τ : ℂ) ∈ U := τ.im_pos
  have hval := heqOn hτ_mem
  simpa [Function.comp_apply, UpperHalfPlane.ofComplex_apply] using hval

/-- **Hecke's Paired Mellin Converse Theorem**: if `A, B : ℕ → ℂ` have polynomial cusp growth and
their completed Dirichlet series `Λ_A, Λ_B` at scale `M > 0` satisfy `Λ_A (k - s) = ε * Λ_B s`
(`k > 0`), then `fourierCuspSeries A ∣[k] frickeGL M hM = (I ^ (-k) * ε) • fourierCuspSeries B`
everywhere on `ℍ`. -/
theorem hecke_paired_fricke_slash {M : ℕ} (hM : 0 < M) {k : ℤ}
    {A B : ℕ → ℂ} (hA : HasPolyGrowth A) (hB : HasPolyGrowth B)
    {Λ_A Λ_B : ℂ → ℂ} (hΛA : CompletedLSeries M A Λ_A) (hΛB : CompletedLSeries M B Λ_B)
    {ε : ℂ} (hfeq : ∀ s : ℂ, Λ_A ((k : ℂ) - s) = ε * Λ_B s) :
    fourierCuspSeries A ∣[k] frickeGL M hM =
      (Complex.I ^ (-k) * ε) • fourierCuspSeries B := by
  have hs_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hM)
  have hs_ne : Real.sqrt (M : ℝ) ≠ 0 := hs_pos.ne'
  have hinv := cuspRealSlice_paired_inversion hM hA hB hΛA hΛB hfeq
  refine eq_of_mdifferentiable_eq_on_imag_axis
    ((fourierCuspSeries_mdifferentiable hA).slash k (frickeGL M hM))
    ((fourierCuspSeries_mdifferentiable hB).const_smul (Complex.I ^ (-k) * ε))
    hs_pos (fun y hy => ?_)
  set τ : ℍ := ofComplex (Complex.I * ((y / Real.sqrt (M : ℝ) : ℝ) : ℂ))
  have hz_im : 0 < (Complex.I * ((y / Real.sqrt (M : ℝ) : ℝ) : ℂ)).im := by
    simpa using div_pos hy hs_pos
  have hτ_coe : (τ : ℂ) = Complex.I * ((y / Real.sqrt (M : ℝ) : ℝ) : ℂ) := by
    dsimp [τ]; rw [ofComplex_apply_of_im_pos hz_im]
  rw [slash_apply_of_det_eq_one (frickeGL_det M hM), Pi.smul_apply, smul_eq_mul]
  have hdenom : denom (frickeGL M hM) τ = Complex.I * (y : ℂ) := by
    dsimp [denom]
    change (((frickeGL M hM : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℝ) : ℂ) * (τ : ℂ) +
      (((frickeGL M hM : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℝ) : ℂ) = Complex.I * (y : ℂ)
    rw [frickeGL_apply_10, frickeGL_apply_11, hτ_coe]
    push_cast
    have hsC_ne : (Real.sqrt (M : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_ne
    field_simp [hsC_ne]; ring
  have hnum : num (frickeGL M hM) τ = -((Real.sqrt (M : ℝ) : ℂ))⁻¹ := by
    dsimp [num]
    change (((frickeGL M hM : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℝ) : ℂ) * (τ : ℂ) +
      (((frickeGL M hM : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℝ) : ℂ) = -((Real.sqrt (M : ℝ) : ℂ))⁻¹
    rw [frickeGL_apply_00, frickeGL_apply_01]
    push_cast
    ring
  have hdet_pos : 0 < (frickeGL M hM).det.val := by rw [frickeGL_det]; exact zero_lt_one
  have hsmul : frickeGL M hM • τ =
      ofComplex (Complex.I * (((1 / y) / Real.sqrt (M : ℝ) : ℝ) : ℂ)) := by
    have hz_inv_im : 0 < (Complex.I * (((1 / y) / Real.sqrt (M : ℝ) : ℝ) : ℂ)).im := by
      simpa using div_pos (one_div_pos.mpr hy) hs_pos
    ext
    rw [coe_smul_of_det_pos hdet_pos, hnum, hdenom, ofComplex_apply_of_im_pos hz_inv_im]
    push_cast
    have hsC_ne : (Real.sqrt (M : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_ne
    have hyC_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
    rw [div_eq_iff (mul_ne_zero hI_ne hyC_ne)]
    calc -((Real.sqrt (M : ℝ) : ℂ))⁻¹
      _ = (Complex.I * Complex.I) * ((Real.sqrt (M : ℝ) : ℂ))⁻¹ := by
          rw [Complex.I_mul_I]; ring
      _ = Complex.I * (1 / (y : ℂ) / (Real.sqrt (M : ℝ) : ℂ)) * (Complex.I * (y : ℂ)) := by
          field_simp [hsC_ne, hyC_ne]
  rw [hsmul, hdenom, mul_zpow]
  change cuspRealSlice M A (1 / y) * (Complex.I ^ (-k) * (y : ℂ) ^ (-k)) =
    Complex.I ^ (-k) * ε * cuspRealSlice M B y
  rw [hinv y hy]
  have hyC_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hy_cancel : (y : ℂ) ^ k * (y : ℂ) ^ (-k) = 1 := by
    rw [← zpow_add₀ hyC_ne, add_neg_cancel, zpow_zero]
  calc ε * (y : ℂ) ^ k * cuspRealSlice M B y * (Complex.I ^ (-k) * (y : ℂ) ^ (-k))
    _ = Complex.I ^ (-k) * ε * cuspRealSlice M B y * ((y : ℂ) ^ k * (y : ℂ) ^ (-k)) := by ring
    _ = Complex.I ^ (-k) * ε * cuspRealSlice M B y := by rw [hy_cancel, mul_one]

/-- **Forward Necessity Direction**: if `fourierCuspSeries A ∣[k] frickeGL M hM =
(I ^ (-k) * ε) • fourierCuspSeries B` (`k > 0`, `ε ≠ 0`), then the Mellin transforms of
`cuspRealSlice M A` and `cuspRealSlice M B` form valid `CompletedLSeries` satisfying
`Λ_A (k - s) = ε * Λ_B s` everywhere on `ℂ`. -/
theorem completedLSeries_of_fricke_slash {M : ℕ} (hM : 0 < M) {k : ℤ} (hk : 0 < k)
    {A B : ℕ → ℂ} (hA : HasPolyGrowth A) (hB : HasPolyGrowth B)
    {ε : ℂ} (hε : ε ≠ 0)
    (hslash : fourierCuspSeries A ∣[k] frickeGL M hM =
      (Complex.I ^ (-k) * ε) • fourierCuspSeries B) :
    let Λ_A := mellin (cuspRealSlice M A)
    let Λ_B := mellin (cuspRealSlice M B)
    CompletedLSeries M A Λ_A ∧ CompletedLSeries M B Λ_B ∧
      ∀ s : ℂ, Λ_A ((k : ℂ) - s) = ε * Λ_B s := by
  have hs_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hM)
  have hs_ne : Real.sqrt (M : ℝ) ≠ 0 := hs_pos.ne'
  have hfeq_real : ∀ y ∈ Ioi (0 : ℝ),
      cuspRealSlice M A (1 / y) = (ε * ((y ^ (k : ℝ) : ℝ) : ℂ)) • cuspRealSlice M B y := by
    intro y hy
    have hy_pos : 0 < y := hy
    set τ : ℍ := ofComplex (Complex.I * ((y / Real.sqrt (M : ℝ) : ℝ) : ℂ))
    have hz_im : 0 < (Complex.I * ((y / Real.sqrt (M : ℝ) : ℝ) : ℂ)).im := by
      simpa using div_pos hy_pos hs_pos
    have hτ_coe : (τ : ℂ) = Complex.I * ((y / Real.sqrt (M : ℝ) : ℝ) : ℂ) := by
      dsimp [τ]; rw [ofComplex_apply_of_im_pos hz_im]
    have hval := congr_fun hslash τ
    rw [slash_apply_of_det_eq_one (frickeGL_det M hM), Pi.smul_apply, smul_eq_mul] at hval
    have hdenom : denom (frickeGL M hM) τ = Complex.I * (y : ℂ) := by
      dsimp [denom]
      change (((frickeGL M hM : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℝ) : ℂ) * (τ : ℂ) +
        (((frickeGL M hM : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℝ) : ℂ) = Complex.I * (y : ℂ)
      rw [frickeGL_apply_10, frickeGL_apply_11, hτ_coe]
      push_cast
      have hsC_ne : (Real.sqrt (M : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_ne
      field_simp [hsC_ne]; ring
    have hnum : num (frickeGL M hM) τ = -((Real.sqrt (M : ℝ) : ℂ))⁻¹ := by
      dsimp [num]
      change (((frickeGL M hM : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℝ) : ℂ) * (τ : ℂ) +
        (((frickeGL M hM : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℝ) : ℂ) = -((Real.sqrt (M : ℝ) : ℂ))⁻¹
      rw [frickeGL_apply_00, frickeGL_apply_01]
      push_cast; ring
    have hdet_pos : 0 < (frickeGL M hM).det.val := by rw [frickeGL_det]; exact zero_lt_one
    have hsmul : frickeGL M hM • τ =
        ofComplex (Complex.I * (((1 / y) / Real.sqrt (M : ℝ) : ℝ) : ℂ)) := by
      have hz_inv_im : 0 < (Complex.I * (((1 / y) / Real.sqrt (M : ℝ) : ℝ) : ℂ)).im := by
        simpa using div_pos (one_div_pos.mpr hy_pos) hs_pos
      ext
      rw [coe_smul_of_det_pos hdet_pos, hnum, hdenom, ofComplex_apply_of_im_pos hz_inv_im]
      push_cast
      have hsC_ne : (Real.sqrt (M : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_ne
      have hyC_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos.ne'
      rw [div_eq_iff (mul_ne_zero Complex.I_ne_zero hyC_ne)]
      calc -((Real.sqrt (M : ℝ) : ℂ))⁻¹
        _ = (Complex.I * Complex.I) * ((Real.sqrt (M : ℝ) : ℂ))⁻¹ := by
            rw [Complex.I_mul_I]; ring
        _ = Complex.I * (1 / (y : ℂ) / (Real.sqrt (M : ℝ) : ℂ)) * (Complex.I * (y : ℂ)) := by
            field_simp [hsC_ne, hyC_ne]
    rw [hsmul, hdenom, mul_zpow] at hval
    change cuspRealSlice M A (1 / y) * (Complex.I ^ (-k) * (y : ℂ) ^ (-k)) =
      Complex.I ^ (-k) * ε * cuspRealSlice M B y at hval
    have hIk_ne : Complex.I ^ (-k) ≠ 0 := zpow_ne_zero _ Complex.I_ne_zero
    have hyC_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos.ne'
    have hyk_eq : ((y ^ (k : ℝ) : ℝ) : ℂ) = (y : ℂ) ^ k := by
      rw [Real.rpow_intCast, Complex.ofReal_zpow]
    rw [smul_eq_mul, hyk_eq]
    have hmul := congr_arg (fun z => z * ((Complex.I ^ (-k))⁻¹ * (y : ℂ) ^ k)) hval
    have hcancel_L : cuspRealSlice M A (1 / y) * (Complex.I ^ (-k) * (y : ℂ) ^ (-k)) *
        ((Complex.I ^ (-k))⁻¹ * (y : ℂ) ^ k) = cuspRealSlice M A (1 / y) := by
      have hy_c : (y : ℂ) ^ (-k) * (y : ℂ) ^ k = 1 := by
        rw [← zpow_add₀ hyC_ne, neg_add_cancel, zpow_zero]
      have hI_c : Complex.I ^ (-k) * (Complex.I ^ (-k))⁻¹ = 1 := mul_inv_cancel₀ hIk_ne
      calc cuspRealSlice M A (1 / y) * (Complex.I ^ (-k) * (y : ℂ) ^ (-k)) *
            ((Complex.I ^ (-k))⁻¹ * (y : ℂ) ^ k)
        _ = cuspRealSlice M A (1 / y) * (Complex.I ^ (-k) * (Complex.I ^ (-k))⁻¹) *
              ((y : ℂ) ^ (-k) * (y : ℂ) ^ k) := by ring
        _ = cuspRealSlice M A (1 / y) := by rw [hI_c, hy_c, mul_one, mul_one]
    have hcancel_R : Complex.I ^ (-k) * ε * cuspRealSlice M B y *
        ((Complex.I ^ (-k))⁻¹ * (y : ℂ) ^ k) = ε * (y : ℂ) ^ k * cuspRealSlice M B y := by
      have hI_c : Complex.I ^ (-k) * (Complex.I ^ (-k))⁻¹ = 1 := mul_inv_cancel₀ hIk_ne
      calc Complex.I ^ (-k) * ε * cuspRealSlice M B y * ((Complex.I ^ (-k))⁻¹ * (y : ℂ) ^ k)
        _ = (Complex.I ^ (-k) * (Complex.I ^ (-k))⁻¹) * (ε * (y : ℂ) ^ k * cuspRealSlice M B y) := by
            ring
        _ = ε * (y : ℂ) ^ k * cuspRealSlice M B y := by rw [hI_c, one_mul]
    rw [hcancel_L, hcancel_R] at hmul
    exact hmul
  -- Rapid decay at `atTop` for `WeakFEPair`
  have htop_decay : ∀ {D : ℕ → ℂ}, HasPolyGrowth D → ∀ r : ℝ,
      (fun y : ℝ => cuspRealSlice M D y - 0) =O[atTop] (fun y : ℝ => y ^ r) := by
    intro D hD r
    obtain ⟨K₂, _, h_at_top⟩ :=
      fourierCuspSeries_exp_decay hD (y₀ := 1 / Real.sqrt (M : ℝ)) (div_pos one_pos hs_pos)
    set c' : ℝ := Real.pi / Real.sqrt (M : ℝ)
    have hc'_pos : 0 < c' := div_pos Real.pi_pos hs_pos
    have hexp_little := (isLittleO_exp_neg_mul_rpow_atTop hc'_pos r).isBigO
    refine Asymptotics.IsBigO.trans ?_ hexp_little
    refine Asymptotics.IsBigO.of_bound K₂ ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    have hy_pos : 0 < y := zero_lt_one.trans_le hy
    have hz_im : 0 < (Complex.I * ((y / Real.sqrt (M : ℝ) : ℝ) : ℂ)).im := by
      simpa using div_pos hy_pos hs_pos
    set τ_y : ℍ := ofComplex (Complex.I * ((y / Real.sqrt (M : ℝ) : ℝ) : ℂ))
    have hτ_im : τ_y.im = y / Real.sqrt (M : ℝ) := by
      dsimp [τ_y]; rw [← coe_im, ofComplex_apply_of_im_pos hz_im]; simp
    have h1 := h_at_top τ_y (by rw [hτ_im]; exact div_le_div_of_nonneg_right hy hs_pos.le)
    rw [hτ_im] at h1
    rw [sub_zero, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have harg : -Real.pi * (y / Real.sqrt (M : ℝ)) = -c' * y := by dsimp [c']; ring
    rw [← harg]
    exact h1
  let P : WeakFEPair ℂ :=
    { f := cuspRealSlice M A
      g := cuspRealSlice M B
      k := (k : ℝ)
      ε := ε
      f₀ := 0
      g₀ := 0
      hf_int := (cuspRealSlice_continuousOn hM hA).locallyIntegrableOn measurableSet_Ioi
      hg_int := (cuspRealSlice_continuousOn hM hB).locallyIntegrableOn measurableSet_Ioi
      hk := by exact_mod_cast hk
      hε := hε
      h_feq := hfeq_real
      hf_top := htop_decay hA
      hg_top := htop_decay hB }
  have hP_strong : IsStrongFEPair P := ⟨rfl, rfl⟩
  have hΛA_eq : P.Λ = mellin (cuspRealSlice M A) := hP_strong.Λ_eq
  have hΛB_eq : P.symm.Λ = mellin (cuspRealSlice M B) := hP_strong.symm_Λ_eq
  -- Boundedness in vertical strips (`N_ord = 0, B = 0`) for any strong FE pair!
  have h_bvs : ∀ Q : WeakFEPair ℂ, IsStrongFEPair Q →
      (∃ K_Q : ℝ, 0 ≤ K_Q ∧ ∀ y ≥ 1, ‖Q.f y‖ ≤ K_Q * Real.exp (-(Real.pi / Real.sqrt (M : ℝ)) * y)) →
      (∃ K_Q' : ℝ, 0 ≤ K_Q' ∧ ∀ y ≥ 1, ‖Q.g y‖ ≤ K_Q' * Real.exp (-(Real.pi / Real.sqrt (M : ℝ)) * y)) →
      HasFiniteOrderInStrips (mellin Q.f) := by
    intro Q hQs ⟨K₁, hK₁, hQf⟩ ⟨K₂, hK₂, hQg⟩ a b hab
    set c' : ℝ := Real.pi / Real.sqrt (M : ℝ)
    have hc'_pos : 0 < c' := div_pos Real.pi_pos hs_pos
    -- Split `mellin Q.f s` over `(0, 1]` and `(1, ∞)` using `Q.f (1/u) = Q.ε * u^Q.k * Q.g u`
    have h_mellin := fun s : ℂ => (hQs.hasMellin s)
    -- Bound on `(1, ∞)` at exponent `max b 1` and on `(0, 1]` via substitution `u = 1 / t`!
    set β₁ : ℝ := max b 1
    set β₂ : ℝ := max (Q.k - a + 1) 1
    have hint1 : IntegrableOn (fun t : ℝ => K₁ * (Real.exp (-c' * t) * t ^ (β₁ - 1))) (Ioi 1) := by
      have hg1 := Real.GammaIntegral_convergent (s := β₁) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      have h0 : c' * 0 = 0 := mul_zero c'
      rw [← h0, ← integrableOn_Ioi_comp_mul_left_iff _ 0 hc'_pos] at hg1
      have hg2 : IntegrableOn
          (fun t : ℝ => K₁ * c' ^ (1 - β₁) * (Real.exp (-(c' * t)) * (c' * t) ^ (β₁ - 1)))
          (Ioi 1) :=
        (hg1.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul (K₁ * c' ^ (1 - β₁))
      refine hg2.congr_fun (fun t ht => ?_) measurableSet_Ioi
      dsimp only
      have ht_pos : 0 < t := zero_lt_one.trans ht
      rw [Real.mul_rpow hc'_pos.le ht_pos.le]
      have hc_canc : c' ^ (1 - β₁) * c' ^ (β₁ - 1) = 1 := by
        rw [← Real.rpow_add hc'_pos]; norm_num
      have hex : -(c' * t) = -c' * t := by ring
      rw [hex]
      calc K₁ * c' ^ (1 - β₁) * (Real.exp (-c' * t) * (c' ^ (β₁ - 1) * t ^ (β₁ - 1)))
        _ = K₁ * (c' ^ (1 - β₁) * c' ^ (β₁ - 1)) * (Real.exp (-c' * t) * t ^ (β₁ - 1)) := by ring
        _ = K₁ * (Real.exp (-c' * t) * t ^ (β₁ - 1)) := by rw [hc_canc, mul_one]
    have hint0 : IntegrableOn (fun t : ℝ =>
        ‖Q.ε‖ * K₂ * (Real.exp (-c' * (1 / t)) * t ^ (a - Q.k - 1))) (Ioc 0 1) := by
      set m0 : ℕ := ⌈max (Q.k - a + 1) 0⌉₊ + 1
      have hm0_pos : (0 : ℝ) < (m0 : ℝ) := by dsimp [m0]; positivity
      set L0 : ℝ := ((m0 : ℝ) / c') ^ m0
      have hconst : IntegrableOn (fun _ : ℝ => ‖Q.ε‖ * K₂ * L0) (Ioc (0 : ℝ) 1) :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      refine Integrable.mono' hconst ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
        intro t ht
        have ht_pos : 0 < t := ht.1
        refine ContinuousAt.continuousWithinAt ?_
        have hc_div : ContinuousAt (fun x : ℝ => -c' * (1 / x)) t :=
          continuousAt_const.mul (continuousAt_const.div continuousAt_id ht_pos.ne')
        have hc_pow : ContinuousAt (fun x : ℝ => x ^ (a - Q.k - 1)) t :=
          Real.continuousAt_rpow_const t (a - Q.k - 1) (Or.inl ht_pos.ne')
        exact continuousAt_const.mul ((Real.continuous_exp.continuousAt.comp hc_div).mul hc_pow)
      · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
        have ht_pos : 0 < t := ht.1
        have ht_le1 : t ≤ 1 := ht.2
        rw [Real.norm_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hstep : c' * (1 / t) / (m0 : ℝ) ≤ Real.exp (c' * (1 / t) / (m0 : ℝ)) :=
          (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
        have hpow : (c' * (1 / t) / (m0 : ℝ)) ^ m0 ≤ Real.exp (c' * (1 / t)) := by
          calc (c' * (1 / t) / (m0 : ℝ)) ^ m0
            _ ≤ (Real.exp (c' * (1 / t) / (m0 : ℝ))) ^ m0 :=
                pow_le_pow_left₀ (by positivity) hstep m0
            _ = Real.exp ((m0 : ℝ) * (c' * (1 / t) / (m0 : ℝ))) := (Real.exp_nat_mul _ m0).symm
            _ = Real.exp (c' * (1 / t)) := by rw [mul_div_cancel₀ _ hm0_pos.ne']
        have hexp_le : Real.exp (-c' * (1 / t)) ≤ L0 * t ^ m0 := by
          have hneg : -c' * (1 / t) = -(c' * (1 / t)) := by ring
          rw [hneg, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
          have ht_m0 : (1 : ℝ) = (L0 * t ^ m0) * (c' * (1 / t) / (m0 : ℝ)) ^ m0 := by
            dsimp only [L0]
            rw [div_pow (m0 : ℝ) c', div_pow (c' * (1 / t)) (m0 : ℝ), mul_pow, one_div, inv_pow]
            have hc_ne : c' ^ m0 ≠ 0 := pow_ne_zero m0 hc'_pos.ne'
            have hm_ne : (m0 : ℝ) ^ m0 ≠ 0 := pow_ne_zero m0 hm0_pos.ne'
            have ht_ne : t ^ m0 ≠ 0 := pow_ne_zero m0 ht_pos.ne'
            field_simp [hc_ne, hm_ne, ht_ne]
          calc (1 : ℝ) = (L0 * t ^ m0) * (c' * (1 / t) / (m0 : ℝ)) ^ m0 := ht_m0
            _ ≤ (L0 * t ^ m0) * Real.exp (c' * (1 / t)) :=
                mul_le_mul_of_nonneg_left hpow (by dsimp [L0]; positivity)
        have hexp_rpow : t ^ (m0 : ℝ) * t ^ (a - Q.k - 1) ≤ 1 := by
          rw [← Real.rpow_add ht_pos]
          have hexp_nonneg : 0 ≤ (m0 : ℝ) + (a - Q.k - 1) := by
            have hceil : Q.k - a + 1 ≤ (⌈max (Q.k - a + 1) 0⌉₊ : ℝ) :=
              (le_max_left _ _).trans (Nat.le_ceil _)
            dsimp [m0]; push_cast; linarith
          exact Real.rpow_le_one ht_pos.le ht_le1 hexp_nonneg
        calc Real.exp (-c' * (1 / t)) * t ^ (a - Q.k - 1)
          _ ≤ (L0 * t ^ m0) * t ^ (a - Q.k - 1) :=
              mul_le_mul_of_nonneg_right hexp_le (Real.rpow_nonneg ht_pos.le _)
          _ = L0 * (t ^ (m0 : ℝ) * t ^ (a - Q.k - 1)) := by rw [Real.rpow_natCast]; ring
          _ ≤ L0 * 1 := mul_le_mul_of_nonneg_left hexp_rpow (by dsimp [L0]; positivity)
          _ = L0 := mul_one L0
    set C_strip : ℝ :=
      (∫ (t : ℝ) in Ioc (0 : ℝ) 1, ‖Q.ε‖ * K₂ * (Real.exp (-c' * (1 / t)) * t ^ (a - Q.k - 1))) +
        (∫ (t : ℝ) in Ioi (1 : ℝ), K₁ * (Real.exp (-c' * t) * t ^ (β₁ - 1))) + 1
    have h1_nonneg : 0 ≤ ∫ (t : ℝ) in Ioc (0 : ℝ) 1,
        ‖Q.ε‖ * K₂ * (Real.exp (-c' * (1 / t)) * t ^ (a - Q.k - 1)) :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioc (fun t ht => by
        have ht_pos : 0 < t := ht.1; positivity)
    have h2_nonneg : 0 ≤ ∫ (t : ℝ) in Ioi (1 : ℝ), K₁ * (Real.exp (-c' * t) * t ^ (β₁ - 1)) :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi (fun t ht => by
        have ht_pos : 0 < t := zero_lt_one.trans ht; positivity)
    refine ⟨0, C_strip, 0, by dsimp [C_strip]; linarith, le_rfl, fun s hsa hsb => ?_⟩
    simp only [pow_zero, mul_one, Real.exp_zero]
    have hm_int : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • Q.f t) (Ioi 0) :=
      (h_mellin s).1
    rw [mellin, ← Ioc_union_Ioi_eq_Ioi (@zero_le_one ℝ _ _ _ _)]
    rw [MeasureTheory.setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hm_int.mono_set Ioc_subset_Ioi_self) (hm_int.mono_set (Ioi_subset_Ioi zero_le_one))]
    have h_norm0 : ‖∫ (t : ℝ) in Ioc (0 : ℝ) 1, (t : ℂ) ^ (s - 1) • Q.f t‖ ≤
        ∫ (t : ℝ) in Ioc (0 : ℝ) 1,
          ‖Q.ε‖ * K₂ * (Real.exp (-c' * (1 / t)) * t ^ (a - Q.k - 1)) := by
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      refine MeasureTheory.integral_mono_ae
        ((hm_int.mono_set Ioc_subset_Ioi_self).norm) hint0 ?_
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
      dsimp only
      have ht_pos : 0 < t := ht.1
      have ht_le1 : t ≤ 1 := ht.2
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, sub_re, one_re]
      have hinv_ge1 : 1 ≤ 1 / t := one_le_one_div ht_pos ht_le1
      have hfe : Q.f t = (Q.ε * (((1 / t) ^ Q.k : ℝ) : ℂ)) • Q.g (1 / t) := by
        have h1 := Q.h_feq (1 / t) (one_div_pos.mpr ht_pos)
        rw [one_div_one_div] at h1
        exact h1
      rw [hfe, norm_smul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      have hg_bd := hQg (1 / t) hinv_ge1
      have hrpow_t : t ^ (s.re - 1) * (1 / t) ^ Q.k ≤ t ^ (a - Q.k - 1) := by
        rw [one_div, Real.inv_rpow ht_pos.le, ← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos]
        exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht_le1 (by linarith)
      calc t ^ (s.re - 1) * (‖Q.ε‖ * (1 / t) ^ Q.k * ‖Q.g (1 / t)‖)
        _ ≤ t ^ (s.re - 1) * (‖Q.ε‖ * (1 / t) ^ Q.k * (K₂ * Real.exp (-c' * (1 / t)))) := by
            gcongr
        _ = ‖Q.ε‖ * K₂ * Real.exp (-c' * (1 / t)) * (t ^ (s.re - 1) * (1 / t) ^ Q.k) := by ring
        _ ≤ ‖Q.ε‖ * K₂ * Real.exp (-c' * (1 / t)) * t ^ (a - Q.k - 1) :=
            mul_le_mul_of_nonneg_left hrpow_t (by positivity)
        _ = ‖Q.ε‖ * K₂ * (Real.exp (-c' * (1 / t)) * t ^ (a - Q.k - 1)) := by ring
    have h_norm1 : ‖∫ (t : ℝ) in Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) • Q.f t‖ ≤
        ∫ (t : ℝ) in Ioi (1 : ℝ), K₁ * (Real.exp (-c' * t) * t ^ (β₁ - 1)) := by
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      refine MeasureTheory.integral_mono_ae
        ((hm_int.mono_set (Ioi_subset_Ioi zero_le_one)).norm) hint1 ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      dsimp only
      have ht_ge1 : 1 ≤ t := le_of_lt ht
      have ht_pos : 0 < t := zero_lt_one.trans ht
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, sub_re, one_re]
      have hf_bd := hQf t ht_ge1
      have hrpow_t : t ^ (s.re - 1) ≤ t ^ (β₁ - 1) :=
        Real.rpow_le_rpow_of_exponent_le ht_ge1 (by dsimp [β₁]; linarith [le_max_left b 1])
      calc t ^ (s.re - 1) * ‖Q.f t‖
        _ ≤ t ^ (β₁ - 1) * (K₁ * Real.exp (-c' * t)) :=
            mul_le_mul hrpow_t hf_bd (norm_nonneg _) (Real.rpow_nonneg ht_pos.le _)
        _ = K₁ * (Real.exp (-c' * t) * t ^ (β₁ - 1)) := by ring
    simp only [smul_eq_mul] at h_norm0 h_norm1 ⊢
    calc ‖(∫ (t : ℝ) in Ioc (0 : ℝ) 1, (t : ℂ) ^ (s - 1) * Q.f t) +
            (∫ (t : ℝ) in Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) * Q.f t)‖
      _ ≤ ‖∫ (t : ℝ) in Ioc (0 : ℝ) 1, (t : ℂ) ^ (s - 1) * Q.f t‖ +
            ‖∫ (t : ℝ) in Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) * Q.f t‖ := norm_add_le _ _
      _ ≤ C_strip := by dsimp [C_strip]; linarith
  -- Package `CompletedLSeries` for both `A` and `B`
  have hdec_slice : ∀ {D : ℕ → ℂ}, HasPolyGrowth D →
      ∃ K_D : ℝ, 0 ≤ K_D ∧ ∀ y ≥ 1,
        ‖cuspRealSlice M D y‖ ≤ K_D * Real.exp (-(Real.pi / Real.sqrt (M : ℝ)) * y) := by
    intro D hD
    obtain ⟨K_D, hKD_nonneg, h_at_top⟩ :=
      fourierCuspSeries_exp_decay hD (y₀ := 1 / Real.sqrt (M : ℝ)) (div_pos one_pos hs_pos)
    refine ⟨K_D, hKD_nonneg, fun y hy => ?_⟩
    have hy_pos : 0 < y := zero_lt_one.trans_le hy
    have hz_im : 0 < (Complex.I * ((y / Real.sqrt (M : ℝ) : ℝ) : ℂ)).im := by
      simpa using div_pos hy_pos hs_pos
    set τ_y : ℍ := ofComplex (Complex.I * ((y / Real.sqrt (M : ℝ) : ℝ) : ℂ))
    have hτ_im : τ_y.im = y / Real.sqrt (M : ℝ) := by
      dsimp [τ_y]; rw [← coe_im, ofComplex_apply_of_im_pos hz_im]; simp
    have h1 := h_at_top τ_y (by rw [hτ_im]; exact div_le_div_of_nonneg_right hy hs_pos.le)
    rw [hτ_im] at h1
    have harg : -Real.pi * (y / Real.sqrt (M : ℝ)) = -(Real.pi / Real.sqrt (M : ℝ)) * y := by ring
    rw [← harg]
    exact h1
  have hsum_mellin_right : ∀ {D : ℕ → ℂ}, HasPolyGrowth D →
      ∃ σ₀ : ℝ, ∀ s : ℂ, σ₀ < s.re →
        HasSum (fun n : ℕ =>
          ((Real.sqrt (M : ℝ) / (2 * Real.pi) : ℝ) : ℂ) ^ s *
            Complex.Gamma s * D n / (n : ℂ) ^ s)
          (mellin (cuspRealSlice M D) s) := by
    intro D hD
    rcases hD with ⟨hD0, C_D, B_D, hCD, hboundD⟩
    have hD' : HasPolyGrowth D := ⟨hD0, C_D, B_D, hCD, hboundD⟩
    refine ⟨(B_D : ℝ) + 2, fun s hs => ?_⟩
    have hs_pos' : 0 < s.re := by linarith
    set c : ℝ := 2 * Real.pi / Real.sqrt (M : ℝ)
    have hc_pos : 0 < c := div_pos (by positivity) hs_pos
    set p : ℕ → ℝ := fun n => c * (n : ℝ)
    have hp : ∀ n : ℕ, D n = 0 ∨ 0 < p n := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact Or.inl hD0
      · exact Or.inr (mul_pos hc_pos (by exact_mod_cast hn))
    have hdir : Summable (fun n : ℕ => ‖D n‖ / (p n) ^ s.re) := by
      have hmaj : Summable (fun n : ℕ => (c ^ (-s.re) * C_D) * (n : ℝ) ^ ((B_D : ℝ) - s.re)) :=
        (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hmaj
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [hD0, norm_zero, zero_div, Nat.cast_zero]
        exact mul_nonneg (by positivity) (Real.rpow_nonneg (le_refl (0 : ℝ)) _)
      · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        dsimp [p]
        rw [Real.mul_rpow hc_pos.le hn_pos.le]
        calc ‖D n‖ / (c ^ s.re * (n : ℝ) ^ s.re)
          _ ≤ (C_D * (n : ℝ) ^ B_D) / (c ^ s.re * (n : ℝ) ^ s.re) :=
              div_le_div_of_nonneg_right (hboundD n hn) (by positivity)
          _ = (c ^ (-s.re) * C_D) * ((n : ℝ) ^ (B_D : ℝ) / (n : ℝ) ^ s.re) := by
              rw [Real.rpow_neg hc_pos.le, Real.rpow_natCast]
              ring
          _ = (c ^ (-s.re) * C_D) * (n : ℝ) ^ ((B_D : ℝ) - s.re) := by
              rw [← Real.rpow_sub hn_pos]
    have hm := hasSum_mellin (a := D) (p := p) (F := cuspRealSlice M D) (s := s)
      hp hs_pos' (fun y hy => (cuspRealSlice_hasSum hM hD' hy).congr_fun (fun _ => rfl)) hdir
    refine hm.congr_fun (fun n => ?_)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hD0]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      dsimp [p]
      have hcinv : ((Real.sqrt (M : ℝ) / (2 * Real.pi) : ℝ) : ℂ) ^ s = ((c : ℂ) ^ s)⁻¹ := by
        have hc_inv_eq : Real.sqrt (M : ℝ) / (2 * Real.pi) = c⁻¹ := by dsimp [c]; rw [inv_div]
        rw [hc_inv_eq, Complex.ofReal_inv,
          Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hc_pos.le]; exact Real.pi_pos.ne)]
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hc_pos.le hn_pos.le,
        Complex.ofReal_natCast, hcinv]
      have hc_cpow_ne : (c : ℂ) ^ s ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
        exact Or.inl (Complex.ofReal_ne_zero.mpr hc_pos.ne')
      have hn_cpow_ne : (n : ℂ) ^ s ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
        exact Or.inl (Nat.cast_ne_zero.mpr hn.ne')
      field_simp [hc_cpow_ne, hn_cpow_ne]
  refine ⟨?_, ?_, ?_⟩
  · exact
      { entire := hΛA_eq ▸ hP_strong.differentiable_Λ
        finite_order := h_bvs P hP_strong (hdec_slice hA) (hdec_slice hB)
        hasSum_right := hsum_mellin_right hA }
  · exact
      { entire := hΛB_eq ▸ hP_strong.symm.differentiable_Λ
        finite_order := h_bvs P.symm hP_strong.symm (hdec_slice hB) (hdec_slice hA)
        hasSum_right := hsum_mellin_right hB }
  · intro s
    have hfe := P.functional_equation s
    rw [hΛA_eq, hΛB_eq, smul_eq_mul] at hfe
    simpa [P] using hfe

end TruthMines.SquarefreeSmallConductorConverse
