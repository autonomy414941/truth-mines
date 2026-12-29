-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve.ComplexAnalytic
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

/-!
# Real-q parameters for the scaled complex Tate model

This is the already verified real analytic existence theorem for integral
short Weierstrass coefficients A and B with nonzero discriminant. The
generic nonzero-coefficient proof is followed by the already verified
exceptional cases A = 0 and B = 0. The positive and negative
real q rays, the actual modular transformations, and the real Eisenstein
and discriminant signs give a positive real first period and the genuine
short-coefficient identification. No p-adic or height assumption is
introduced. Both exceptional j-values are handled by the existing proof.
-/

@[expose] public section

noncomputable section

open Filter Topology WeierstrassCurve WeierstrassCurve.Affine Matrix Complex
open scoped Real Topology Matrix

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve

/-! ## Complex Eisenstein Identification and Real-q Period Existence -/

section ComplexEisensteinAndRealPeriodExistence

open UpperHalfPlane hiding I
open ModularForm EisensteinSeries SlashInvariantForm SlashInvariantFormClass
open scoped MatrixGroups ModularGroup ModularForm ArithmeticFunction.sigma

/-- The level-one modular transformation formula from Mathlib's slash
action, used in both the generic and exceptional real-q cases. -/
private theorem levelOne_transform {k : ℤ} (F : ModularForm 𝒮ℒ k)
    (γ : SL(2, ℤ)) (z : ℍ) :
    F (γ • z) = ((γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ)) ^ k * F z :=
  (slash_action_eq'_iff k (⇑F) γ z).mp (congrFun (F.slash_action_eq' _ ⟨γ, rfl⟩) z)

/-- Positive-`q` imaginary ray `τ_pos t = i t` (`t > 0`), with `q = exp(-2 π t) ∈ (0, 1)`. -/
def tauPosRay (t : ℝ) (ht : 0 < t) : ℍ :=
  ⟨I * (t : ℂ), by simp [ht]⟩

/-- Negative-`q` half-integer ray `τ_neg t = 1/2 + i t` (`t > 0`), with `q = -exp(-2 π t) ∈ (-1, 0)`. -/
def tauNegRay (t : ℝ) (ht : 0 < t) : ℍ :=
  ⟨(1 / 2 : ℂ) + I * (t : ℂ), by simp [ht]⟩

theorem cexp_tauPosRay (t : ℝ) (ht : 0 < t) :
    cexp (2 * Real.pi * I * (tauPosRay t ht : ℂ)) = (Real.exp (-2 * Real.pi * t) : ℂ) := by
  have harg : 2 * (Real.pi : ℂ) * I * (tauPosRay t ht : ℂ) = ((-2 * Real.pi * t : ℝ) : ℂ) := by
    change 2 * (Real.pi : ℂ) * I * (I * (t : ℂ)) = ((-2 * Real.pi * t : ℝ) : ℂ)
    calc 2 * (Real.pi : ℂ) * I * (I * (t : ℂ))
        = 2 * (Real.pi : ℂ) * (I ^ 2) * (t : ℂ) := by ring
      _ = ((-2 * Real.pi * t : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
  rw [harg, Complex.ofReal_exp]

theorem cexp_tauNegRay (t : ℝ) (ht : 0 < t) :
    cexp (2 * Real.pi * I * (tauNegRay t ht : ℂ)) = ((-Real.exp (-2 * Real.pi * t) : ℝ) : ℂ) := by
  have hsplit : 2 * (Real.pi : ℂ) * I * (tauNegRay t ht : ℂ) =
      (Real.pi : ℂ) * I + ((-2 * Real.pi * t : ℝ) : ℂ) := by
    change 2 * (Real.pi : ℂ) * I * ((1 / 2 : ℂ) + I * (t : ℂ)) = _
    calc 2 * (Real.pi : ℂ) * I * ((1 / 2 : ℂ) + I * (t : ℂ))
        = (Real.pi : ℂ) * I + 2 * (Real.pi : ℂ) * (I ^ 2) * (t : ℂ) := by ring
      _ = (Real.pi : ℂ) * I + ((-2 * Real.pi * t : ℝ) : ℂ) := by
          rw [Complex.I_sq]; push_cast; ring
  rw [hsplit, Complex.exp_add, Complex.exp_pi_mul_I, Complex.ofReal_neg, Complex.ofReal_exp]
  ring

/-- Reality and sign of `E₄`, `E₆`, and `discriminant` when `cexp (2 π i τ) = (q_r : ℂ)` with
`q_r ∈ (-1, 0) ∪ (0, 1)`. -/
theorem real_E4_E6_discriminant_of_real_q (τ : ℍ) {q_r : ℝ}
    (hq_eq : cexp (2 * Real.pi * I * (τ : ℂ)) = (q_r : ℂ)) (hq_abs : |q_r| < 1)
    (_hq_ne0 : q_r ≠ 0) :
    E₄ τ = ((E₄ τ).re : ℂ) ∧
      E₆ τ = ((E₆ τ).re : ℂ) ∧
      ModularForm.discriminant τ = ((ModularForm.discriminant τ).re : ℂ) ∧
      (ModularForm.discriminant τ).re = ((E₄ τ).re ^ 3 - (E₆ τ).re ^ 2) / 1728 ∧
      (0 < q_r → 0 < (ModularForm.discriminant τ).re) ∧
      (q_r < 0 → (ModularForm.discriminant τ).re < 0) := by
  have hE4_im : (E₄ τ).im = 0 := by
    rw [(E4_eq_tateE4_and_tateShortA τ).1, hq_eq, tateE4]
    simp [im_tateS_ofReal hq_abs 3]
  have hE6_im : (E₆ τ).im = 0 := by
    rw [(E6_eq_tateE6_and_tateShortB τ).1, hq_eq, tateE6]
    simp [im_tateS_ofReal hq_abs 5]
  have hE4_eq : E₄ τ = ((E₄ τ).re : ℂ) := Complex.ext rfl (by simp [hE4_im])
  have hE6_eq : E₆ τ = ((E₆ τ).re : ℂ) := Complex.ext rfl (by simp [hE6_im])
  set e4r : ℝ := (E₄ τ).re
  set e6r : ℝ := (E₆ τ).re
  have hΔ_eq_real : ModularForm.discriminant τ = ((((e4r ^ 3 - e6r ^ 2) / 1728 : ℝ)) : ℂ) := by
    calc ModularForm.discriminant τ
        = (E₄ τ ^ 3 - E₆ τ ^ 2) / 1728 := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq τ
      _ = ((e4r : ℂ) ^ 3 - (e6r : ℂ) ^ 2) / 1728 := by rw [← hE4_eq, ← hE6_eq]
      _ = ((((e4r ^ 3 - e6r ^ 2) / 1728 : ℝ)) : ℂ) := by push_cast; ring
  have hΔ_im : (ModularForm.discriminant τ).im = 0 := by
    rw [hΔ_eq_real, Complex.ofReal_im]
  have hΔ_eq : ModularForm.discriminant τ = ((ModularForm.discriminant τ).re : ℂ) :=
    Complex.ext rfl (by simp [hΔ_im])
  have hΔ_rel : (ModularForm.discriminant τ).re = (e4r ^ 3 - e6r ^ 2) / 1728 :=
    Complex.ofReal_injective (hΔ_eq.symm.trans hΔ_eq_real)
  -- Sign of `discriminant τ` from `discriminant_eq_q_prod`: `∏' n, (1 - q_r^(n+1))^24 > 0`.
  have hprod_real : ∃ P : ℝ, 0 < P ∧ ModularForm.discriminant τ = ((q_r * P : ℝ) : ℂ) := by
    have hmult_r : Multipliable (fun n : ℕ ↦ (1 - q_r ^ (n + 1)) ^ 24) := by
      have hm1 : Multipliable (fun n : ℕ ↦ 1 + (-q_r ^ (n + 1))) := by
        apply multipliable_one_add_of_summable
        simpa using (summable_nat_add_iff 1).mpr
          (summable_geometric_of_lt_one (abs_nonneg q_r) hq_abs)
      simpa only [sub_eq_add_neg] using hm1.pow 24
    set P : ℝ := ∏' n : ℕ, (1 - q_r ^ (n + 1)) ^ 24
    have hP_cast : ((P : ℝ) : ℂ) = ∏' n : ℕ, (1 - eta_q n τ) ^ 24 := by
      have hmap := (hmult_r.hasProd.map Complex.ofRealHom Complex.continuous_ofReal).tprod_eq
      change Complex.ofRealHom P = _
      rw [← hmap]
      refine tprod_congr fun n ↦ ?_
      rw [eta_q_eq_pow, hq_eq]
      simp
    have hΔ_prod : ModularForm.discriminant τ = ((q_r * P : ℝ) : ℂ) := by
      rw [ModularForm.discriminant_eq_q_prod τ]
      have hq1 : Function.Periodic.qParam 1 (τ : ℂ) = (q_r : ℂ) := by
        simpa [Function.Periodic.qParam] using hq_eq
      rw [hq1, ← hP_cast]
      push_cast; rfl
    have hP_nonneg : 0 ≤ P := by
      refine ge_of_tendsto (hmult_r.hasProd.tendsto_prod_nat) ?_
      exact Filter.Eventually.of_forall fun N ↦
        Finset.prod_nonneg fun n _ ↦ by positivity
    have hP_ne0 : P ≠ 0 := by
      intro h0
      apply ModularForm.discriminant_ne_zero τ
      rw [hΔ_prod, h0, mul_zero, Complex.ofReal_zero]
    exact ⟨P, lt_of_le_of_ne hP_nonneg hP_ne0.symm, hΔ_prod⟩
  obtain ⟨P, hP_pos, hΔ_prod⟩ := hprod_real
  have hΔ_re_eq : (ModularForm.discriminant τ).re = q_r * P := by
    have h := congrArg Complex.re hΔ_prod
    simpa using h
  refine ⟨hE4_eq, hE6_eq, hΔ_eq, hΔ_rel, ?_, ?_⟩
  · intro hpos; rw [hΔ_re_eq]; exact mul_pos hpos hP_pos
  · intro hneg; rw [hΔ_re_eq]; exact mul_neg_of_neg_of_pos hneg hP_pos

/-- Elementary intermediate-value + supremum-of-zeros lemma: if `f, g : ℝ → ℝ` are continuous on
`[a, T]` (`a < T`) with `g a = 0`, `0 < g T`, `∀ t ∈ [a, T], g t = 0 → f t = c₀`, and
`c₀ < y < f T`, then there exists `t ∈ (a, T)` with `f t = y` and `0 < g t`. -/
private theorem exists_Ioo_eq_and_pos_of_zero_implies_eq {f g : ℝ → ℝ} {a T c₀ y : ℝ}
    (haT : a < T) (hf : ContinuousOn f (Set.Icc a T)) (hg : ContinuousOn g (Set.Icc a T))
    (hga : g a = 0) (hgT : 0 < g T)
    (hfg : ∀ t ∈ Set.Icc a T, g t = 0 → f t = c₀)
    (hy_lo : c₀ < y) (hy_hi : y < f T) :
    ∃ t ∈ Set.Ioo a T, f t = y ∧ 0 < g t := by
  let Z : Set ℝ := {t ∈ Set.Icc a T | g t ≤ 0}
  have haZ : a ∈ Z := ⟨Set.left_mem_Icc.mpr haT.le, hga.le⟩
  have hZ_ne : Z.Nonempty := ⟨a, haZ⟩
  have hZ_bdd : BddAbove Z := ⟨T, fun t ht ↦ ht.1.2⟩
  set t₀ : ℝ := sSup Z
  have ha_le_t₀ : a ≤ t₀ := le_csSup hZ_bdd haZ
  have ht₀_le_T : t₀ ≤ T := csSup_le hZ_ne fun t ht ↦ ht.1.2
  have ht₀_Icc : t₀ ∈ Set.Icc a T := ⟨ha_le_t₀, ht₀_le_T⟩
  have hgt₀_le : g t₀ ≤ 0 := by
    by_contra hnot
    have hpos : 0 < g t₀ := lt_of_not_ge hnot
    have hcont : ContinuousWithinAt g (Set.Icc a T) t₀ := hg t₀ ht₀_Icc
    have hev := hcont.eventually (Ioi_mem_nhds hpos)
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hev
    have hlb : t₀ - δ / 2 < t₀ := by linarith
    obtain ⟨z, hzZ, hzt₀⟩ := exists_lt_of_lt_csSup hZ_ne hlb
    have hz_le : z ≤ t₀ := le_csSup hZ_bdd hzZ
    have hz_dist : dist z t₀ < δ := by
      have hsub : t₀ - z < δ / 2 := sub_lt_comm.mp hzt₀
      have hhalf : δ / 2 < δ := half_lt_self hδ_pos
      calc dist z t₀ = |z - t₀| := Real.dist_eq z t₀
        _ = -(z - t₀) := abs_of_nonpos (sub_nonpos.mpr hz_le)
        _ = t₀ - z := neg_sub z t₀
        _ < δ := hsub.trans hhalf
    have hgz_pos : 0 < g z := hball hz_dist hzZ.1
    exact not_lt_of_ge hzZ.2 hgz_pos
  have ht₀_lt_T : t₀ < T :=
    lt_of_le_of_ne ht₀_le_T fun heq ↦ not_lt_of_ge hgt₀_le (heq ▸ hgT)
  have hgt₀_eq0 : g t₀ = 0 := by
    refine le_antisymm hgt₀_le ?_
    by_contra hnot
    have hneg : g t₀ < 0 := lt_of_not_ge hnot
    have hcont : ContinuousWithinAt g (Set.Icc a T) t₀ := hg t₀ ht₀_Icc
    have hev := hcont.eventually (Iio_mem_nhds hneg)
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hev
    set t₁ : ℝ := min T (t₀ + δ / 2)
    have ht₀_lt_t₁ : t₀ < t₁ := lt_min ht₀_lt_T (by linarith)
    have ht₁_Icc : t₁ ∈ Set.Icc a T := ⟨ha_le_t₀.trans ht₀_lt_t₁.le, min_le_left _ _⟩
    have ht₁_dist : dist t₁ t₀ < δ := by
      have hle : t₁ ≤ t₀ + δ / 2 := min_le_right _ _
      have hsub : t₁ - t₀ ≤ δ / 2 := sub_le_iff_le_add'.mpr hle
      have hhalf : δ / 2 < δ := half_lt_self hδ_pos
      calc dist t₁ t₀ = |t₁ - t₀| := Real.dist_eq t₁ t₀
        _ = t₁ - t₀ := abs_of_pos (sub_pos.mpr ht₀_lt_t₁)
        _ < δ := lt_of_le_of_lt hsub hhalf
    have hgt₁_lt : g t₁ < 0 := hball ht₁_dist ht₁_Icc
    have ht₁_Z : t₁ ∈ Z := ⟨ht₁_Icc, hgt₁_lt.le⟩
    exact not_le_of_gt ht₀_lt_t₁ (le_csSup hZ_bdd ht₁_Z)
  have hft₀ : f t₀ = c₀ := hfg t₀ ht₀_Icc hgt₀_eq0
  have hf_sub : ContinuousOn f (Set.Icc t₀ T) :=
    hf.mono (Set.Icc_subset_Icc ha_le_t₀ le_rfl)
  have hy_mem : y ∈ Set.Icc (f t₀) (f T) := ⟨by linarith, hy_hi.le⟩
  obtain ⟨t, ht_sub, hft⟩ := intermediate_value_Icc ht₀_lt_T.le hf_sub hy_mem
  have ht_gt_t₀ : t₀ < t :=
    lt_of_le_of_ne ht_sub.1 fun heq ↦ hy_lo.ne (by rw [← hft₀, heq, hft])
  have ht_lt_T : t < T :=
    lt_of_le_of_ne ht_sub.2 fun heq ↦ hy_hi.ne (by rw [← hft, heq])
  have ht_Icc : t ∈ Set.Icc a T := ⟨ha_le_t₀.trans ht_gt_t₀.le, ht_lt_T.le⟩
  have hgt_pos : 0 < g t := by
    by_contra hnot
    have hle : g t ≤ 0 := le_of_not_gt hnot
    have htZ : t ∈ Z := ⟨ht_Icc, hle⟩
    exact not_le_of_gt ht_gt_t₀ (le_csSup hZ_bdd htZ)
  exact ⟨t, ⟨ha_le_t₀.trans_lt ht_gt_t₀, ht_lt_T⟩, hft, hgt_pos⟩

/-- The auxiliary involution-like matrix `M₂ = !![1, -1; 2, -1] ∈ SL(2, ℤ)` preserving the
vertical line `Re(τ) = 1/2` via `1/2 + i t ↦ 1/2 + i / (4 t)`. -/
def halfLineSL2 : SL(2, ℤ) :=
  ⟨!![1, -1; 2, -1], by decide⟩

theorem modular_S_tauPosRay (t : ℝ) (ht : 0 < t) :
    ModularGroup.S • tauPosRay t ht = tauPosRay t⁻¹ (inv_pos.mpr ht) := by
  ext
  rw [UpperHalfPlane.modular_S_smul]
  simp only [tauPosRay, UpperHalfPlane.coe_mk]
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  push_cast
  field_simp [ht0, Complex.I_ne_zero]
  exact Complex.I_sq.symm

theorem halfLineSL2_tauNegRay (t : ℝ) (ht : 0 < t) :
    halfLineSL2 • tauNegRay t ht = tauNegRay ((4 * t)⁻¹) (inv_pos.mpr (by positivity)) := by
  ext
  rw [UpperHalfPlane.specialLinearGroup_apply]
  have ha : (halfLineSL2.1 0 0 : ℝ) = 1 := by simp [halfLineSL2]
  have hb : (halfLineSL2.1 0 1 : ℝ) = -1 := by simp [halfLineSL2]
  have hc : (halfLineSL2.1 1 0 : ℝ) = 2 := by simp [halfLineSL2]
  have hd : (halfLineSL2.1 1 1 : ℝ) = -1 := by simp [halfLineSL2]
  change (((halfLineSL2.1 0 0 : ℝ) : ℂ) * ((1 / 2 : ℂ) + I * (t : ℂ)) +
      ((halfLineSL2.1 0 1 : ℝ) : ℂ)) /
    (((halfLineSL2.1 1 0 : ℝ) : ℂ) * ((1 / 2 : ℂ) + I * (t : ℂ)) +
      ((halfLineSL2.1 1 1 : ℝ) : ℂ)) =
    (1 / 2 : ℂ) + I * (((4 * t)⁻¹ : ℝ) : ℂ)
  rw [ha, hb, hc, hd]
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hden : ((2 : ℝ) : ℂ) * ((1 / 2 : ℂ) + I * (t : ℂ)) + ((-1 : ℝ) : ℂ) =
      2 * I * (t : ℂ) := by push_cast; ring
  rw [hden]
  push_cast
  field_simp [ht0, Complex.I_ne_zero]
  linear_combination -(4 : ℂ) * Complex.I_sq

/-- **Real-`q` Tate Period Existence for Every Integral Short Weierstrass Curve (`j ∉ {0, 1728}`)**:
For any `A, B : ℤ` with `4 A³ + 27 B² ≠ 0`, `A ≠ 0`, and `B ≠ 0`, there exist `τ : ℍ`,
`q_r : ℝ` (`0 < |q_r| < 1`, with `cexp (2 π i τ) = q_r`), and `ω₁ : ℝ` (`0 < ω₁`) such that
for `λ = 2 π i / ω₁`,
`λ ^ 4 * tateShortA (q_r : ℂ) = (A : ℂ)` and `λ ^ 6 * tateShortB (q_r : ℂ) = (B : ℂ)`. -/
theorem exists_real_tate_uniformization_params (A B : ℤ)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) :
    ∃ (τ : ℍ) (q_r ω₁ : ℝ),
      0 < |q_r| ∧ |q_r| < 1 ∧ 0 < ω₁ ∧
      cexp (2 * Real.pi * I * (τ : ℂ)) = (q_r : ℂ) ∧
      ((2 * Real.pi * I / (ω₁ : ℂ)) ^ 4) * tateShortA (q_r : ℂ) = (A : ℂ) ∧
      ((2 * Real.pi * I / (ω₁ : ℂ)) ^ 6) * tateShortB (q_r : ℂ) = (B : ℂ) := by
  set Δ_r : ℝ := 4 * (A : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2
  have hΔ_r_ne0 : Δ_r ≠ 0 := by
    have hcast : (((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ℝ)) ≠ 0 := Int.cast_ne_zero.mpr hΔ
    simpa [Δ_r] using hcast
  have hA_r_ne0 : (A : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hA
  have hB_r_ne0 : (B : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hB
  set J : ℝ := 1728 * (4 * (A : ℝ) ^ 3) / Δ_r
  have hJ_sub : J - 1728 = -1728 * (27 * (B : ℝ) ^ 2) / Δ_r := by
    change 1728 * (4 * (A : ℝ) ^ 3) / (4 * (A : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2) - 1728 =
      -1728 * (27 * (B : ℝ) ^ 2) / (4 * (A : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2)
    have hd : 4 * (A : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2 ≠ 0 := hΔ_r_ne0
    field_simp [hd]; ring
  have hJ_ne1728 : J ≠ 1728 := by
    intro heq
    have h0 : J - 1728 = 0 := sub_eq_zero.mpr heq
    rw [hJ_sub] at h0
    have hnum : (-1728 : ℝ) * (27 * (B : ℝ) ^ 2) ≠ 0 :=
      mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hB_r_ne0))
    exact div_ne_zero hnum hΔ_r_ne0 h0
  suffices hτ_ex : ∃ (τ : ℍ) (q_r : ℝ),
      0 < |q_r| ∧ |q_r| < 1 ∧
      cexp (2 * Real.pi * I * (τ : ℂ)) = (q_r : ℂ) ∧
      (E₄ τ).re ^ 3 / (ModularForm.discriminant τ).re = J ∧
      0 < -(E₆ τ).re * (B : ℝ) by
    obtain ⟨τ, q_r, hq_pos, hq_lt1, hq_cexp, hJ_eq, hE6B_pos⟩ := hτ_ex
    have hq_ne0 : q_r ≠ 0 := abs_pos.mp hq_pos
    obtain ⟨hE4_re, hE6_re, hΔ_re, hΔ_rel_div, _, _⟩ :=
      real_E4_E6_discriminant_of_real_q τ hq_cexp hq_lt1 hq_ne0
    have hΔ_mod_ne0 : (ModularForm.discriminant τ).re ≠ 0 := by
      intro h0
      apply ModularForm.discriminant_ne_zero τ
      rw [hΔ_re, h0, Complex.ofReal_zero]
    have hΔ_rel : 1728 * (ModularForm.discriminant τ).re = (E₄ τ).re ^ 3 - (E₆ τ).re ^ 2 := by
      rw [hΔ_rel_div]; ring
    have hratio_pos : 0 < -(E₆ τ).re / (864 * (B : ℝ)) := by
      have h1 : 0 < (-(E₆ τ).re * (B : ℝ)) / (864 * (B : ℝ) ^ 2) :=
        div_pos hE6B_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hB_r_ne0))
      convert h1 using 1
      field_simp [hB_r_ne0]
    set r₀ : ℝ := (-(E₆ τ).re / (864 * (B : ℝ))) ^ ((1 / 6 : ℝ))
    have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos hratio_pos _
    have hr₀_pow6 : r₀ ^ 6 = -(E₆ τ).re / (864 * (B : ℝ)) := by
      dsimp [r₀]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hratio_pos.le]
      norm_num
    set ω₁ : ℝ := 2 * Real.pi * r₀
    have hω₁_pos : 0 < ω₁ := mul_pos (mul_pos two_pos Real.pi_pos) hr₀_pos
    have hlam_base : 2 * (Real.pi : ℂ) * I / (ω₁ : ℂ) = I / (r₀ : ℂ) := by
      dsimp [ω₁]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hr0c : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
      push_cast
      field_simp [hpi, hr0c]
    refine ⟨τ, q_r, ω₁, hq_pos, hq_lt1, hω₁_pos, hq_cexp, ?_, ?_⟩
    · rw [← hq_cexp, (E4_eq_tateE4_and_tateShortA τ).2, hE4_re]
      have hlam4 : (2 * (Real.pi : ℂ) * I / (ω₁ : ℂ)) ^ 4 = (((r₀ ^ 4)⁻¹ : ℝ) : ℂ) := by
        rw [hlam_base, div_pow, Complex.I_pow_four]; push_cast; ring
      rw [hlam4]
      set A' : ℝ := -(E₄ τ).re / (48 * r₀ ^ 4)
      suffices hA'_eq : A' = (A : ℝ) by
        have hc : (((r₀ ^ 4)⁻¹ : ℝ) : ℂ) * (-((E₄ τ).re : ℂ) / 48) = (A' : ℂ) := by
          dsimp [A']; push_cast; ring
        rw [hc, hA'_eq]; norm_cast
      have hE4_from_A' : (E₄ τ).re = -48 * r₀ ^ 4 * A' := by
        dsimp [A']; field_simp [hr₀_pos.ne']
      have hE6_from_B : (E₆ τ).re = -864 * r₀ ^ 6 * (B : ℝ) := by
        have h := hr₀_pow6
        field_simp [hB_r_ne0] at h
        linarith
      have hΔ_from_A'B : (ModularForm.discriminant τ).re =
          -16 * r₀ ^ 12 * (4 * A' ^ 3 + 27 * (B : ℝ) ^ 2) := by
        rw [hΔ_rel_div, hE4_from_A', hE6_from_B]; ring
      have h4A' : 4 * A' ^ 3 + 27 * (B : ℝ) ^ 2 ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hΔ_from_A'B; exact hΔ_mod_ne0 hΔ_from_A'B
      have hJ_A' : (E₄ τ).re ^ 3 / (ModularForm.discriminant τ).re =
          1728 * (4 * A' ^ 3) / (4 * A' ^ 3 + 27 * (B : ℝ) ^ 2) := by
        rw [hE4_from_A', hΔ_from_A'B]
        have hr12 : r₀ ^ 12 ≠ 0 := pow_ne_zero 12 hr₀_pos.ne'
        have h16r : -16 * r₀ ^ 12 ≠ 0 := mul_ne_zero (by norm_num) hr12
        calc (-48 * r₀ ^ 4 * A') ^ 3 / (-16 * r₀ ^ 12 * (4 * A' ^ 3 + 27 * (B : ℝ) ^ 2))
            = (-16 * r₀ ^ 12 * (1728 * (4 * A' ^ 3))) /
                (-16 * r₀ ^ 12 * (4 * A' ^ 3 + 27 * (B : ℝ) ^ 2)) := by ring
          _ = 1728 * (4 * A' ^ 3) / (4 * A' ^ 3 + 27 * (B : ℝ) ^ 2) :=
              mul_div_mul_left _ _ h16r
      rw [hJ_A'] at hJ_eq
      dsimp [J, Δ_r] at hJ_eq
      have hcross : 1728 * (4 * A' ^ 3) * (4 * (A : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2) =
          1728 * (4 * (A : ℝ) ^ 3) * (4 * A' ^ 3 + 27 * (B : ℝ) ^ 2) :=
        (div_eq_div_iff h4A' hΔ_r_ne0).mp hJ_eq
      have hdiff0 : 1728 * 4 * 27 * (B : ℝ) ^ 2 * (A' ^ 3 - (A : ℝ) ^ 3) = 0 := by linarith
      have hB2_ne : 1728 * 4 * 27 * (B : ℝ) ^ 2 ≠ 0 :=
        mul_ne_zero (by norm_num) (pow_ne_zero 2 hB_r_ne0)
      have hcube_eq : A' ^ 3 = (A : ℝ) ^ 3 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hdiff0).resolve_left hB2_ne)
      exact (Odd.strictMono_pow (by decide : Odd 3)).injective hcube_eq
    · rw [← hq_cexp, (E6_eq_tateE6_and_tateShortB τ).2, hE6_re]
      have hlam6 : (2 * (Real.pi : ℂ) * I / (ω₁ : ℂ)) ^ 6 = ((-(r₀ ^ 6)⁻¹ : ℝ) : ℂ) := by
        rw [hlam_base, div_pow]
        have hI6 : I ^ 6 = -1 := by
          calc I ^ 6 = I ^ 4 * I ^ 2 := by ring
            _ = -1 := by rw [Complex.I_pow_four, Complex.I_sq]; ring
        rw [hI6]; push_cast; ring
      rw [hlam6]
      have hB_calc : (-(r₀ ^ 6)⁻¹ : ℝ) * ((E₆ τ).re / 864) = (B : ℝ) := by
        rw [hr₀_pow6]
        have hE6_ne0 : (E₆ τ).re ≠ 0 := fun h0 ↦ by simp [h0] at hE6B_pos
        field_simp [hB_r_ne0, hE6_ne0]
      have hc : ((-(r₀ ^ 6)⁻¹ : ℝ) : ℂ) * (((E₆ τ).re : ℂ) / 864) =
          (((-(r₀ ^ 6)⁻¹ : ℝ) * ((E₆ τ).re / 864) : ℝ) : ℂ) := by push_cast; ring
      rw [hc, hB_calc]; norm_cast
  have hslash_Δ : ∀ (γ : SL(2, ℤ)) (z : ℍ),
      ModularForm.discriminant (γ • z) =
        ((γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ)) ^ (12 : ℤ) * ModularForm.discriminant z := by
    intro γ z
    exact (slash_action_eq'_iff 12 (⇑CuspForm.discriminant) γ z).mp
      (congrFun (CuspForm.discriminant.slash_action_eq' _ ⟨γ, rfl⟩) z)
  rcases lt_or_gt_of_ne hJ_ne1728 with hJ_lt | hJ_gt
  · -- Case 2: `J < 1728`, using `tauNegRay` (`q_r = -exp(-2 π t) ∈ (-1, 0)`).
    let qNeg : ℝ → ℝ := fun t ↦ -Real.exp (-2 * Real.pi * t)
    have hqNeg_abs : ∀ {t : ℝ}, 0 < t → 0 < |qNeg t| ∧ |qNeg t| < 1 ∧ qNeg t < 0 := by
      intro t ht
      have hexp_pos : 0 < Real.exp (-2 * Real.pi * t) := Real.exp_pos _
      have hexp_lt1 : Real.exp (-2 * Real.pi * t) < 1 :=
        Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
      dsimp [qNeg]
      rw [abs_neg, abs_of_pos hexp_pos]
      exact ⟨hexp_pos, hexp_lt1, neg_lt_zero.mpr hexp_pos⟩
    let rayNeg : ℝ → ℍ := fun t ↦ tauNegRay (max t (1 / 4)) (by positivity)
    have hrayNeg_eq : ∀ {t : ℝ} (ht : 1 / 4 ≤ t), rayNeg t = tauNegRay t (by linarith) := by
      intro t ht; dsimp [rayNeg]; congr 1; exact max_eq_left ht
    let E4Neg : ℝ → ℝ := fun t ↦ (E₄ (rayNeg t)).re
    let E6Neg : ℝ → ℝ := fun t ↦ (E₆ (rayNeg t)).re
    let ΔNeg : ℝ → ℝ := fun t ↦ (ModularForm.discriminant (rayNeg t)).re
    let jNeg : ℝ → ℝ := fun t ↦ (E4Neg t) ^ 3 / (ΔNeg t)
    have hM2_tau : ∀ {t : ℝ} (ht : 0 < t),
        (E₆ (tauNegRay ((4 * t)⁻¹) (inv_pos.mpr (by positivity)))).re =
            -64 * t ^ 6 * (E₆ (tauNegRay t ht)).re ∧
          (E₄ (tauNegRay ((4 * t)⁻¹) (inv_pos.mpr (by positivity)))).re ^ 3 /
              (ModularForm.discriminant
                (tauNegRay ((4 * t)⁻¹) (inv_pos.mpr (by positivity)))).re =
            (E₄ (tauNegRay t ht)).re ^ 3 / (ModularForm.discriminant (tauNegRay t ht)).re := by
      intro t ht
      have hsmul := halfLineSL2_tauNegRay t ht
      have hc0 : (halfLineSL2 1 0 : ℂ) = 2 := by simp [halfLineSL2]
      have hd0 : (halfLineSL2 1 1 : ℂ) = -1 := by simp [halfLineSL2]
      have hlin : ((halfLineSL2 1 0 : ℂ) * (tauNegRay t ht : ℂ) + (halfLineSL2 1 1 : ℂ)) =
          2 * I * (t : ℂ) := by
        rw [hc0, hd0]
        change (2 : ℂ) * ((1 / 2 : ℂ) + I * (t : ℂ)) + (-1 : ℂ) = 2 * I * (t : ℂ)
        ring
      have he4 := levelOne_transform E₄ halfLineSL2 (tauNegRay t ht)
      have he6 := levelOne_transform E₆ halfLineSL2 (tauNegRay t ht)
      have hd := hslash_Δ halfLineSL2 (tauNegRay t ht)
      rw [hsmul, hlin] at he4 he6 hd
      have hp4 : (2 * I * (t : ℂ)) ^ (4 : ℤ) = ((16 * t ^ 4 : ℝ) : ℂ) := by
        rw [zpow_ofNat]; push_cast
        have hI4 : I ^ 4 = 1 := Complex.I_pow_four
        linear_combination (16 : ℂ) * (t : ℂ) ^ 4 * hI4
      have hp6 : (2 * I * (t : ℂ)) ^ (6 : ℤ) = ((-64 * t ^ 6 : ℝ) : ℂ) := by
        rw [zpow_ofNat]; push_cast
        have hI6 : I ^ 6 = -1 := by
          calc I ^ 6 = I ^ 4 * I ^ 2 := by ring
            _ = -1 := by rw [Complex.I_pow_four, Complex.I_sq]; ring
        linear_combination (64 : ℂ) * (t : ℂ) ^ 6 * hI6
      have hp12 : (2 * I * (t : ℂ)) ^ (12 : ℤ) = ((4096 * t ^ 12 : ℝ) : ℂ) := by
        rw [zpow_ofNat]; push_cast
        have hI12 : I ^ 12 = 1 := by
          calc I ^ 12 = (I ^ 4) ^ 3 := by ring
            _ = 1 := by rw [Complex.I_pow_four]; ring
        linear_combination (4096 : ℂ) * (t : ℂ) ^ 12 * hI12
      rw [hp4] at he4; rw [hp6] at he6; rw [hp12] at hd
      obtain ⟨h1, h2, h3, _, _, hΔ_neg⟩ := real_E4_E6_discriminant_of_real_q (tauNegRay t ht)
        (cexp_tauNegRay t ht) (hqNeg_abs ht).2.1 (hqNeg_abs ht).2.2.ne
      rw [h1] at he4; rw [h2] at he6; rw [h3] at hd
      have hre4 : (E₄ (tauNegRay ((4 * t)⁻¹) (inv_pos.mpr (by positivity)))).re =
          16 * t ^ 4 * (E₄ (tauNegRay t ht)).re := by
        rw [he4]; norm_cast
      have hre6 : (E₆ (tauNegRay ((4 * t)⁻¹) (inv_pos.mpr (by positivity)))).re =
          -64 * t ^ 6 * (E₆ (tauNegRay t ht)).re := by
        rw [he6]; norm_cast
      have hrd : (ModularForm.discriminant
          (tauNegRay ((4 * t)⁻¹) (inv_pos.mpr (by positivity)))).re =
          4096 * t ^ 12 * (ModularForm.discriminant (tauNegRay t ht)).re := by
        rw [hd]; norm_cast
      refine ⟨hre6, ?_⟩
      rw [hre4, hrd]
      have hΔt_ne : (ModularForm.discriminant (tauNegRay t ht)).re ≠ 0 :=
        (hΔ_neg (hqNeg_abs ht).2.2).ne
      have ht12_ne : (4096 : ℝ) * t ^ 12 ≠ 0 := by positivity
      field_simp [hΔt_ne, ht12_ne]; ring
    have hE6_half : E6Neg (1 / 2) = 0 := by
      dsimp [E6Neg]
      rw [hrayNeg_eq (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)]
      have h := (hM2_tau (by norm_num : (0 : ℝ) < 1 / 2)).1
      have hsame : tauNegRay ((4 * (1 / 2 : ℝ))⁻¹) (by positivity) =
          tauNegRay (1 / 2) (by norm_num) := by
        ext; change (1 / 2 : ℂ) + I * ((((4 * (1 / 2 : ℝ))⁻¹) : ℝ) : ℂ) =
          (1 / 2 : ℂ) + I * (((1 / 2 : ℝ) : ℝ) : ℂ)
        norm_num
      rw [hsame] at h; norm_num at h; linarith
    have hatIm : Tendsto rayNeg atTop atImInfty := by
      rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]
      refine Filter.tendsto_atTop_mono (fun t ↦ ?_) Filter.tendsto_id
      change t ≤ (rayNeg t).im
      simp [rayNeg, tauNegRay]
    have hE4_lim : Tendsto E4Neg atTop (𝓝 1) :=
      (Complex.continuous_re.tendsto 1).comp
        (EisensteinSeries.tendsto_E_atImInfty (k := 4) (by norm_num) ⟨2, rfl⟩ |>.comp hatIm)
    have hE6_lim : Tendsto E6Neg atTop (𝓝 1) :=
      (Complex.continuous_re.tendsto 1).comp
        (EisensteinSeries.tendsto_E_atImInfty (k := 6) (by norm_num) ⟨3, rfl⟩ |>.comp hatIm)
    have hΔ_lim : Tendsto ΔNeg atTop (𝓝 0) :=
      (Complex.continuous_re.tendsto 0).comp
        (ModularForm.discriminant_isZeroAtImInfty.comp hatIm)
    have hev_T : ∀ᶠ t : ℝ in atTop, 1 < t ∧ 0 < E6Neg t ∧ jNeg t < J := by
      have h1 : ∀ᶠ t : ℝ in atTop, (1 / 2 : ℝ) < E4Neg t :=
        hE4_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
      have h2 : ∀ᶠ t : ℝ in atTop, (0 : ℝ) < E6Neg t :=
        hE6_lim.eventually (Ioi_mem_nhds zero_lt_one)
      set ε : ℝ := (1 / 16 : ℝ) / (|J| + 1)
      have hε_pos : 0 < ε := by positivity
      have h3 : ∀ᶠ t : ℝ in atTop, |ΔNeg t| < ε := by
        have hdist := hΔ_lim.eventually (Metric.ball_mem_nhds (0 : ℝ) hε_pos)
        filter_upwards [hdist] with t ht
        simpa [Real.dist_eq] using ht
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ), h1, h2, h3] with t ht1 he4 he6 hδ
      have ht_pos : 0 < t := zero_lt_one.trans ht1
      have hray_t : rayNeg t = tauNegRay t ht_pos := hrayNeg_eq (by linarith)
      have hΔ_neg : ΔNeg t < 0 := by
        dsimp [ΔNeg]; rw [hray_t]
        exact (real_E4_E6_discriminant_of_real_q (tauNegRay t ht_pos) (cexp_tauNegRay t ht_pos)
          (hqNeg_abs ht_pos).2.1 (hqNeg_abs ht_pos).2.2.ne).2.2.2.2.2 (hqNeg_abs ht_pos).2.2
      have habs_Δ : -ΔNeg t < ε := by rwa [abs_of_neg hΔ_neg] at hδ
      have hj_lt : jNeg t < -(|J| + 1) := by
        dsimp [jNeg]
        have he4_3 : (1 / 8 : ℝ) < (E4Neg t) ^ 3 :=
          calc (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 := by norm_num
            _ < (E4Neg t) ^ 3 := pow_lt_pow_left₀ he4 (by norm_num) (by decide : 3 ≠ 0)
        have hneg_Δ_pos : 0 < -ΔNeg t := neg_pos.mpr hΔ_neg
        have hbound : (|J| + 1) * (-ΔNeg t) < (E4Neg t) ^ 3 := by
          have hmul : (|J| + 1) * (-ΔNeg t) < (|J| + 1) * ε :=
            mul_lt_mul_of_pos_left habs_Δ (by positivity)
          have hε_val : (|J| + 1) * ε = 1 / 16 := by
            dsimp [ε]; field_simp [show |J| + 1 ≠ 0 by positivity]
          linarith
        have hdiv : |J| + 1 < (E4Neg t) ^ 3 / (-ΔNeg t) := (lt_div_iff₀ hneg_Δ_pos).mpr hbound
        have hsign : (E4Neg t) ^ 3 / ΔNeg t = -((E4Neg t) ^ 3 / (-ΔNeg t)) := by
          rw [div_neg, neg_neg]
        linarith
      exact ⟨ht1, he6, lt_of_lt_of_le hj_lt (by linarith [neg_abs_le J])⟩
    obtain ⟨T, hT1, hE6_T, hj_T⟩ := hev_T.exists
    have haT : (1 / 2 : ℝ) < T := by linarith
    have hcont_ray : ContinuousOn (fun t : ℝ ↦ (1 / 2 : ℂ) + I * (t : ℂ)) (Set.Icc (1 / 2) T) := by
      fun_prop
    have him_ray : ∀ t ∈ Set.Icc (1 / 2 : ℝ) T,
        ((1 / 2 : ℂ) + I * (t : ℂ)) ∈ upperHalfPlaneSet := by
      intro t ht; change 0 < ((1 / 2 : ℂ) + I * (t : ℂ)).im; simp; linarith [ht.1]
    have hE4_cont : ContinuousOn E4Neg (Set.Icc (1 / 2) T) := by
      have hmd : DifferentiableOn ℂ (E₄ ∘ ofComplex) upperHalfPlaneSet := by
        rw [← UpperHalfPlane.mdifferentiable_iff]; exact E₄.holo'
      have hc : ContinuousOn (fun t : ℝ ↦ ((E₄ ∘ ofComplex) ((1 / 2 : ℂ) + I * (t : ℂ))).re)
          (Set.Icc (1 / 2) T) :=
        Complex.continuous_re.comp_continuousOn (hmd.continuousOn.comp hcont_ray him_ray)
      refine hc.congr fun t ht ↦ ?_
      dsimp [E4Neg, Function.comp]
      rw [hrayNeg_eq (by linarith [ht.1] : (1 / 4 : ℝ) ≤ t),
        ofComplex_apply_of_im_pos (him_ray t ht)]
      rfl
    have hE6_cont : ContinuousOn E6Neg (Set.Icc (1 / 2) T) := by
      have hmd : DifferentiableOn ℂ (E₆ ∘ ofComplex) upperHalfPlaneSet := by
        rw [← UpperHalfPlane.mdifferentiable_iff]; exact E₆.holo'
      have hc : ContinuousOn (fun t : ℝ ↦ ((E₆ ∘ ofComplex) ((1 / 2 : ℂ) + I * (t : ℂ))).re)
          (Set.Icc (1 / 2) T) :=
        Complex.continuous_re.comp_continuousOn (hmd.continuousOn.comp hcont_ray him_ray)
      refine hc.congr fun t ht ↦ ?_
      dsimp [E6Neg, Function.comp]
      rw [hrayNeg_eq (by linarith [ht.1] : (1 / 4 : ℝ) ≤ t),
        ofComplex_apply_of_im_pos (him_ray t ht)]
      rfl
    have hΔ_cont : ContinuousOn ΔNeg (Set.Icc (1 / 2) T) := by
      have hmd : DifferentiableOn ℂ (CuspForm.discriminant ∘ ofComplex) upperHalfPlaneSet := by
        rw [← UpperHalfPlane.mdifferentiable_iff]; exact CuspForm.discriminant.holo'
      have hc : ContinuousOn
          (fun t : ℝ ↦ ((CuspForm.discriminant ∘ ofComplex) ((1 / 2 : ℂ) + I * (t : ℂ))).re)
          (Set.Icc (1 / 2) T) :=
        Complex.continuous_re.comp_continuousOn (hmd.continuousOn.comp hcont_ray him_ray)
      refine hc.congr fun t ht ↦ ?_
      dsimp [ΔNeg, Function.comp]
      rw [hrayNeg_eq (by linarith [ht.1] : (1 / 4 : ℝ) ≤ t),
        ofComplex_apply_of_im_pos (him_ray t ht)]
      rfl
    have hΔ_ne_on : ∀ t ∈ Set.Icc (1 / 2 : ℝ) T, ΔNeg t ≠ 0 := by
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      dsimp [ΔNeg]; rw [hrayNeg_eq (by linarith [ht.1])]
      exact ((real_E4_E6_discriminant_of_real_q (tauNegRay t ht_pos) (cexp_tauNegRay t ht_pos)
        (hqNeg_abs ht_pos).2.1 (hqNeg_abs ht_pos).2.2.ne).2.2.2.2.2 (hqNeg_abs ht_pos).2.2).ne
    have hj_cont : ContinuousOn jNeg (Set.Icc (1 / 2) T) :=
      (hE4_cont.pow 3).div hΔ_cont hΔ_ne_on
    have hzero_imp : ∀ t ∈ Set.Icc (1 / 2 : ℝ) T, E6Neg t = 0 → -jNeg t = -1728 := by
      intro t ht hg0
      have ht_pos : 0 < t := by linarith [ht.1]
      have hray_t : rayNeg t = tauNegRay t ht_pos := hrayNeg_eq (by linarith [ht.1])
      obtain ⟨_, _, _, hr_div, _, _⟩ := real_E4_E6_discriminant_of_real_q (tauNegRay t ht_pos)
        (cexp_tauNegRay t ht_pos) (hqNeg_abs ht_pos).2.1 (hqNeg_abs ht_pos).2.2.ne
      have hr : ΔNeg t = ((E4Neg t) ^ 3 - (E6Neg t) ^ 2) / 1728 := by
        dsimp [ΔNeg, E4Neg, E6Neg]; rwa [hray_t]
      have hΔn := hΔ_ne_on t ht
      have he4_eq : (E4Neg t) ^ 3 = 1728 * ΔNeg t := by rw [hr, hg0]; ring
      dsimp [jNeg]; rw [he4_eq, mul_div_cancel_right₀ _ hΔn]
    obtain ⟨t, ht_Ioo, hjt_neg, hE6t_pos⟩ :=
      exists_Ioo_eq_and_pos_of_zero_implies_eq haT hj_cont.neg hE6_cont hE6_half hE6_T hzero_imp
        (neg_lt_neg hJ_lt) (neg_lt_neg hj_T)
    have ht_pos : 0 < t := by linarith [ht_Ioo.1]
    have hray_t : rayNeg t = tauNegRay t ht_pos := hrayNeg_eq (by linarith [ht_Ioo.1])
    have hjt : (E₄ (tauNegRay t ht_pos)).re ^ 3 /
        (ModularForm.discriminant (tauNegRay t ht_pos)).re = J := by
      have h1 : jNeg t = J := neg_inj.mp hjt_neg
      dsimp [jNeg, E4Neg, ΔNeg] at h1; rwa [hray_t] at h1
    have hE6_raw : 0 < (E₆ (tauNegRay t ht_pos)).re := by
      dsimp [E6Neg] at hE6t_pos; rwa [hray_t] at hE6t_pos
    rcases lt_or_gt_of_ne hB_r_ne0 with hB_neg | hB_pos
    · exact ⟨tauNegRay t ht_pos, qNeg t, (hqNeg_abs ht_pos).1, (hqNeg_abs ht_pos).2.1,
        cexp_tauNegRay t ht_pos, hjt, by nlinarith⟩
    · set t' : ℝ := (4 * t)⁻¹
      have ht'_pos : 0 < t' := inv_pos.mpr (by positivity)
      obtain ⟨hE6_t', hj_t'⟩ := hM2_tau ht_pos
      refine ⟨tauNegRay t' ht'_pos, qNeg t', (hqNeg_abs ht'_pos).1, (hqNeg_abs ht'_pos).2.1,
        cexp_tauNegRay t' ht'_pos, hj_t'.trans hjt, ?_⟩
      rw [hE6_t']
      have ht6 : 0 < 64 * t ^ 6 := by positivity
      exact mul_pos (by nlinarith) hB_pos
  · -- Case 1: `1728 < J`, using `tauPosRay` (`q_r = exp(-2 π t) ∈ (0, 1)`).
    let qPos : ℝ → ℝ := fun t ↦ Real.exp (-2 * Real.pi * t)
    have hqPos_abs : ∀ {t : ℝ}, 0 < t → 0 < |qPos t| ∧ |qPos t| < 1 ∧ 0 < qPos t := by
      intro t ht
      have hexp_pos : 0 < Real.exp (-2 * Real.pi * t) := Real.exp_pos _
      have hexp_lt1 : Real.exp (-2 * Real.pi * t) < 1 :=
        Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
      dsimp [qPos]
      rw [abs_of_pos hexp_pos]
      exact ⟨hexp_pos, hexp_lt1, hexp_pos⟩
    let rayPos : ℝ → ℍ := fun t ↦ tauPosRay (max t (1 / 2)) (by positivity)
    have hrayPos_eq : ∀ {t : ℝ} (ht : 1 / 2 ≤ t), rayPos t = tauPosRay t (by linarith) := by
      intro t ht; dsimp [rayPos]; congr 1; exact max_eq_left ht
    let E4Pos : ℝ → ℝ := fun t ↦ (E₄ (rayPos t)).re
    let E6Pos : ℝ → ℝ := fun t ↦ (E₆ (rayPos t)).re
    let ΔPos : ℝ → ℝ := fun t ↦ (ModularForm.discriminant (rayPos t)).re
    let jPos : ℝ → ℝ := fun t ↦ (E4Pos t) ^ 3 / (ΔPos t)
    have hS_tau : ∀ {t : ℝ} (ht : 0 < t),
        (E₆ (tauPosRay t⁻¹ (inv_pos.mpr ht))).re = -t ^ 6 * (E₆ (tauPosRay t ht)).re ∧
          (E₄ (tauPosRay t⁻¹ (inv_pos.mpr ht))).re ^ 3 /
              (ModularForm.discriminant (tauPosRay t⁻¹ (inv_pos.mpr ht))).re =
            (E₄ (tauPosRay t ht)).re ^ 3 / (ModularForm.discriminant (tauPosRay t ht)).re := by
      intro t ht
      have hsmul := modular_S_tauPosRay t ht
      have hlin : ((ModularGroup.S 1 0 : ℂ) * (tauPosRay t ht : ℂ) + (ModularGroup.S 1 1 : ℂ)) =
          I * (t : ℂ) := by
        simp [ModularGroup.S, tauPosRay]
      have he4 := levelOne_transform E₄ ModularGroup.S (tauPosRay t ht)
      have he6 := levelOne_transform E₆ ModularGroup.S (tauPosRay t ht)
      have hd := hslash_Δ ModularGroup.S (tauPosRay t ht)
      rw [hsmul, hlin] at he4 he6 hd
      have hp4 : (I * (t : ℂ)) ^ (4 : ℤ) = ((t ^ 4 : ℝ) : ℂ) := by
        rw [zpow_ofNat]; push_cast
        have hI4 : I ^ 4 = 1 := Complex.I_pow_four
        linear_combination (t : ℂ) ^ 4 * hI4
      have hp6 : (I * (t : ℂ)) ^ (6 : ℤ) = ((-t ^ 6 : ℝ) : ℂ) := by
        rw [zpow_ofNat]; push_cast
        have hI6 : I ^ 6 = -1 := by
          calc I ^ 6 = I ^ 4 * I ^ 2 := by ring
            _ = -1 := by rw [Complex.I_pow_four, Complex.I_sq]; ring
        linear_combination (t : ℂ) ^ 6 * hI6
      have hp12 : (I * (t : ℂ)) ^ (12 : ℤ) = ((t ^ 12 : ℝ) : ℂ) := by
        rw [zpow_ofNat]; push_cast
        have hI12 : I ^ 12 = 1 := by
          calc I ^ 12 = (I ^ 4) ^ 3 := by ring
            _ = 1 := by rw [Complex.I_pow_four]; ring
        linear_combination (t : ℂ) ^ 12 * hI12
      rw [hp4] at he4; rw [hp6] at he6; rw [hp12] at hd
      obtain ⟨h1, h2, h3, _, hΔ_pos, _⟩ := real_E4_E6_discriminant_of_real_q (tauPosRay t ht)
        (cexp_tauPosRay t ht) (hqPos_abs ht).2.1 (hqPos_abs ht).2.2.ne'
      rw [h1] at he4; rw [h2] at he6; rw [h3] at hd
      have hre4 : (E₄ (tauPosRay t⁻¹ (inv_pos.mpr ht))).re = t ^ 4 * (E₄ (tauPosRay t ht)).re := by
        rw [he4]; norm_cast
      have hre6 : (E₆ (tauPosRay t⁻¹ (inv_pos.mpr ht))).re =
          -t ^ 6 * (E₆ (tauPosRay t ht)).re := by
        rw [he6]; norm_cast
      have hrd : (ModularForm.discriminant (tauPosRay t⁻¹ (inv_pos.mpr ht))).re =
          t ^ 12 * (ModularForm.discriminant (tauPosRay t ht)).re := by
        rw [hd]; norm_cast
      refine ⟨hre6, ?_⟩
      rw [hre4, hrd]
      have hΔt_ne : (ModularForm.discriminant (tauPosRay t ht)).re ≠ 0 :=
        (hΔ_pos (hqPos_abs ht).2.2).ne'
      have ht12_ne : t ^ 12 ≠ 0 := pow_ne_zero 12 ht.ne'
      field_simp [hΔt_ne, ht12_ne]
    have hE6_one : E6Pos 1 = 0 := by
      dsimp [E6Pos]; rw [hrayPos_eq (by norm_num : (1 / 2 : ℝ) ≤ 1)]
      have h := (hS_tau zero_lt_one).1
      have hsame : tauPosRay (1 : ℝ)⁻¹ (inv_pos.mpr zero_lt_one) = tauPosRay 1 zero_lt_one := by
        ext; change I * (((1 : ℝ)⁻¹ : ℝ) : ℂ) = I * ((1 : ℝ) : ℂ); norm_num
      rw [hsame] at h; norm_num at h; linarith
    have hatIm : Tendsto rayPos atTop atImInfty := by
      rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]
      refine Filter.tendsto_atTop_mono (fun t ↦ ?_) Filter.tendsto_id
      change t ≤ (rayPos t).im
      simp [rayPos, tauPosRay]
    have hE4_lim : Tendsto E4Pos atTop (𝓝 1) :=
      (Complex.continuous_re.tendsto 1).comp
        (EisensteinSeries.tendsto_E_atImInfty (k := 4) (by norm_num) ⟨2, rfl⟩ |>.comp hatIm)
    have hE6_lim : Tendsto E6Pos atTop (𝓝 1) :=
      (Complex.continuous_re.tendsto 1).comp
        (EisensteinSeries.tendsto_E_atImInfty (k := 6) (by norm_num) ⟨3, rfl⟩ |>.comp hatIm)
    have hΔ_lim : Tendsto ΔPos atTop (𝓝 0) :=
      (Complex.continuous_re.tendsto 0).comp
        (ModularForm.discriminant_isZeroAtImInfty.comp hatIm)
    have hev_T : ∀ᶠ t : ℝ in atTop, 1 < t ∧ 0 < E6Pos t ∧ J < jPos t := by
      have h1 : ∀ᶠ t : ℝ in atTop, (1 / 2 : ℝ) < E4Pos t :=
        hE4_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
      have h2 : ∀ᶠ t : ℝ in atTop, (0 : ℝ) < E6Pos t :=
        hE6_lim.eventually (Ioi_mem_nhds zero_lt_one)
      set ε : ℝ := (1 / 16 : ℝ) / (|J| + 1)
      have hε_pos : 0 < ε := by positivity
      have h3 : ∀ᶠ t : ℝ in atTop, |ΔPos t| < ε := by
        have hdist := hΔ_lim.eventually (Metric.ball_mem_nhds (0 : ℝ) hε_pos)
        filter_upwards [hdist] with t ht
        simpa [Real.dist_eq] using ht
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ), h1, h2, h3] with t ht1 he4 he6 hδ
      have ht_pos : 0 < t := zero_lt_one.trans ht1
      have hray_t : rayPos t = tauPosRay t ht_pos := hrayPos_eq (by linarith)
      have hΔ_pos : 0 < ΔPos t := by
        dsimp [ΔPos]; rw [hray_t]
        exact (real_E4_E6_discriminant_of_real_q (tauPosRay t ht_pos) (cexp_tauPosRay t ht_pos)
          (hqPos_abs ht_pos).2.1 (hqPos_abs ht_pos).2.2.ne').2.2.2.2.1 (hqPos_abs ht_pos).2.2
      have habs_Δ : ΔPos t < ε := by rwa [abs_of_pos hΔ_pos] at hδ
      have hj_gt : |J| + 1 < jPos t := by
        dsimp [jPos]
        have he4_3 : (1 / 8 : ℝ) < (E4Pos t) ^ 3 :=
          calc (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 := by norm_num
            _ < (E4Pos t) ^ 3 := pow_lt_pow_left₀ he4 (by norm_num) (by decide : 3 ≠ 0)
        have hbound : (|J| + 1) * (ΔPos t) < (E4Pos t) ^ 3 := by
          have hmul : (|J| + 1) * (ΔPos t) < (|J| + 1) * ε :=
            mul_lt_mul_of_pos_left habs_Δ (by positivity)
          have hε_val : (|J| + 1) * ε = 1 / 16 := by
            dsimp [ε]; field_simp [show |J| + 1 ≠ 0 by positivity]
          linarith
        exact (lt_div_iff₀ hΔ_pos).mpr hbound
      exact ⟨ht1, he6, lt_of_le_of_lt (by linarith [le_abs_self J]) hj_gt⟩
    obtain ⟨T, hT1, hE6_T, hj_T⟩ := hev_T.exists
    have hcont_ray : ContinuousOn (fun t : ℝ ↦ I * (t : ℂ)) (Set.Icc 1 T) := by fun_prop
    have him_ray : ∀ t ∈ Set.Icc (1 : ℝ) T, (I * (t : ℂ)) ∈ upperHalfPlaneSet := by
      intro t ht; change 0 < (I * (t : ℂ)).im; simp; linarith [ht.1]
    have hE4_cont : ContinuousOn E4Pos (Set.Icc 1 T) := by
      have hmd : DifferentiableOn ℂ (E₄ ∘ ofComplex) upperHalfPlaneSet := by
        rw [← UpperHalfPlane.mdifferentiable_iff]; exact E₄.holo'
      have hc : ContinuousOn (fun t : ℝ ↦ ((E₄ ∘ ofComplex) (I * (t : ℂ))).re) (Set.Icc 1 T) :=
        Complex.continuous_re.comp_continuousOn (hmd.continuousOn.comp hcont_ray him_ray)
      refine hc.congr fun t ht ↦ ?_
      dsimp [E4Pos, Function.comp]
      rw [hrayPos_eq (by linarith [ht.1] : (1 / 2 : ℝ) ≤ t),
        ofComplex_apply_of_im_pos (him_ray t ht)]
      rfl
    have hE6_cont : ContinuousOn E6Pos (Set.Icc 1 T) := by
      have hmd : DifferentiableOn ℂ (E₆ ∘ ofComplex) upperHalfPlaneSet := by
        rw [← UpperHalfPlane.mdifferentiable_iff]; exact E₆.holo'
      have hc : ContinuousOn (fun t : ℝ ↦ ((E₆ ∘ ofComplex) (I * (t : ℂ))).re) (Set.Icc 1 T) :=
        Complex.continuous_re.comp_continuousOn (hmd.continuousOn.comp hcont_ray him_ray)
      refine hc.congr fun t ht ↦ ?_
      dsimp [E6Pos, Function.comp]
      rw [hrayPos_eq (by linarith [ht.1] : (1 / 2 : ℝ) ≤ t),
        ofComplex_apply_of_im_pos (him_ray t ht)]
      rfl
    have hΔ_cont : ContinuousOn ΔPos (Set.Icc 1 T) := by
      have hmd : DifferentiableOn ℂ (CuspForm.discriminant ∘ ofComplex) upperHalfPlaneSet := by
        rw [← UpperHalfPlane.mdifferentiable_iff]; exact CuspForm.discriminant.holo'
      have hc : ContinuousOn (fun t : ℝ ↦ ((CuspForm.discriminant ∘ ofComplex) (I * (t : ℂ))).re)
          (Set.Icc 1 T) :=
        Complex.continuous_re.comp_continuousOn (hmd.continuousOn.comp hcont_ray him_ray)
      refine hc.congr fun t ht ↦ ?_
      dsimp [ΔPos, Function.comp]
      rw [hrayPos_eq (by linarith [ht.1] : (1 / 2 : ℝ) ≤ t),
        ofComplex_apply_of_im_pos (him_ray t ht)]
      rfl
    have hΔ_ne_on : ∀ t ∈ Set.Icc (1 : ℝ) T, ΔPos t ≠ 0 := by
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      dsimp [ΔPos]; rw [hrayPos_eq (by linarith [ht.1])]
      exact ((real_E4_E6_discriminant_of_real_q (tauPosRay t ht_pos) (cexp_tauPosRay t ht_pos)
        (hqPos_abs ht_pos).2.1 (hqPos_abs ht_pos).2.2.ne').2.2.2.2.1 (hqPos_abs ht_pos).2.2).ne'
    have hj_cont : ContinuousOn jPos (Set.Icc 1 T) :=
      (hE4_cont.pow 3).div hΔ_cont hΔ_ne_on
    have hzero_imp : ∀ t ∈ Set.Icc (1 : ℝ) T, E6Pos t = 0 → jPos t = 1728 := by
      intro t ht hg0
      have ht_pos : 0 < t := by linarith [ht.1]
      have hray_t : rayPos t = tauPosRay t ht_pos := hrayPos_eq (by linarith [ht.1])
      obtain ⟨_, _, _, hr_div, _, _⟩ := real_E4_E6_discriminant_of_real_q (tauPosRay t ht_pos)
        (cexp_tauPosRay t ht_pos) (hqPos_abs ht_pos).2.1 (hqPos_abs ht_pos).2.2.ne'
      have hr : ΔPos t = ((E4Pos t) ^ 3 - (E6Pos t) ^ 2) / 1728 := by
        dsimp [ΔPos, E4Pos, E6Pos]; rwa [hray_t]
      have hΔn := hΔ_ne_on t ht
      have he4_eq : (E4Pos t) ^ 3 = 1728 * ΔPos t := by rw [hr, hg0]; ring
      dsimp [jPos]; rw [he4_eq, mul_div_cancel_right₀ _ hΔn]
    obtain ⟨t, ht_Ioo, hjt_pos, hE6t_pos⟩ :=
      exists_Ioo_eq_and_pos_of_zero_implies_eq hT1 hj_cont hE6_cont hE6_one hE6_T hzero_imp
        hJ_gt hj_T
    have ht_pos : 0 < t := by linarith [ht_Ioo.1]
    have hray_t : rayPos t = tauPosRay t ht_pos := hrayPos_eq (by linarith [ht_Ioo.1])
    have hjt : (E₄ (tauPosRay t ht_pos)).re ^ 3 /
        (ModularForm.discriminant (tauPosRay t ht_pos)).re = J := by
      dsimp [jPos, E4Pos, ΔPos] at hjt_pos; rwa [hray_t] at hjt_pos
    have hE6_raw : 0 < (E₆ (tauPosRay t ht_pos)).re := by
      dsimp [E6Pos] at hE6t_pos; rwa [hray_t] at hE6t_pos
    rcases lt_or_gt_of_ne hB_r_ne0 with hB_neg | hB_pos
    · exact ⟨tauPosRay t ht_pos, qPos t, (hqPos_abs ht_pos).1, (hqPos_abs ht_pos).2.1,
        cexp_tauPosRay t ht_pos, hjt, by nlinarith⟩
    · set t' : ℝ := t⁻¹
      have ht'_pos : 0 < t' := inv_pos.mpr ht_pos
      obtain ⟨hE6_t', hj_t'⟩ := hS_tau ht_pos
      refine ⟨tauPosRay t' ht'_pos, qPos t', (hqPos_abs ht'_pos).1, (hqPos_abs ht'_pos).2.1,
        cexp_tauPosRay t' ht'_pos, hj_t'.trans hjt, ?_⟩
      rw [hE6_t']
      have ht6 : 0 < t ^ 6 := pow_pos ht_pos 6
      exact mul_pos (by nlinarith) hB_pos

/-! ## Section 2: Complete Real-`q` Tate Period Existence for All `A, B ∈ ℤ` (`4 A³ + 27 B² ≠ 0`) -/

/-- Order-`3` element `M₃ = !![0, -1; 1, -1] ∈ SL(2, ℤ)` fixing `1/2 + i √3 / 2`. -/
def orderThreeSL2 : SL(2, ℤ) :=
  ⟨!![0, -1; 1, -1], by decide⟩

theorem orderThreeSL2_fix_rho :
    orderThreeSL2 • tauNegRay (Real.sqrt 3 / 2) (by positivity) =
      tauNegRay (Real.sqrt 3 / 2) (by positivity) := by
  set tPos : ℝ := Real.sqrt 3 / 2
  ext
  rw [UpperHalfPlane.specialLinearGroup_apply]
  have ha : (orderThreeSL2.1 0 0 : ℝ) = 0 := by simp [orderThreeSL2]
  have hb : (orderThreeSL2.1 0 1 : ℝ) = -1 := by simp [orderThreeSL2]
  have hc : (orderThreeSL2.1 1 0 : ℝ) = 1 := by simp [orderThreeSL2]
  have hd : (orderThreeSL2.1 1 1 : ℝ) = -1 := by simp [orderThreeSL2]
  change (((orderThreeSL2.1 0 0 : ℝ) : ℂ) * ((1 / 2 : ℂ) + I * (tPos : ℂ)) +
      ((orderThreeSL2.1 0 1 : ℝ) : ℂ)) /
    (((orderThreeSL2.1 1 0 : ℝ) : ℂ) * ((1 / 2 : ℂ) + I * (tPos : ℂ)) +
      ((orderThreeSL2.1 1 1 : ℝ) : ℂ)) =
    (1 / 2 : ℂ) + I * (tPos : ℂ)
  rw [ha, hb, hc, hd]
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    exact_mod_cast hr
  have ht_sq : (tPos : ℂ) ^ 2 = (3 / 4 : ℂ) := by
    dsimp [tPos]
    push_cast
    rw [div_pow, hsq3]
    norm_num
  have htPos_pos : 0 < tPos := by dsimp [tPos]; positivity
  have hden : ((1 : ℝ) : ℂ) * ((1 / 2 : ℂ) + I * (tPos : ℂ)) + ((-1 : ℝ) : ℂ) ≠ 0 := by
    have hsimp : ((1 : ℝ) : ℂ) * ((1 / 2 : ℂ) + I * (tPos : ℂ)) + ((-1 : ℝ) : ℂ) =
        (-1 / 2 : ℂ) + I * (tPos : ℂ) := by push_cast; ring
    rw [hsimp]
    intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im] at him
    norm_num at him
    linarith
  rw [div_eq_iff hden]
  push_cast
  calc 0 * ((1 / 2 : ℂ) + I * (tPos : ℂ)) + -1
      = (-1 / 4 : ℂ) - (3 / 4 : ℂ) := by norm_num
    _ = (-1 / 4 : ℂ) - (tPos : ℂ) ^ 2 := by rw [ht_sq]
    _ = (-1 / 4 : ℂ) + (I ^ 2) * (tPos : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
    _ = ((1 / 2 : ℂ) + I * (tPos : ℂ)) * (1 * ((1 / 2 : ℂ) + I * (tPos : ℂ)) + -1) := by ring

/-- **Unrestricted Real-`q` Tate Period Existence (`j ∈ ℚ` arbitrary, including `j = 0, 1728`)**:
For **every** `A, B : ℤ` with `4 A³ + 27 B² ≠ 0` (including `A = 0` and `B = 0`), there exist
`τ : ℍ`, `q_r : ℝ` (`0 < |q_r| < 1`, `cexp (2 π i τ) = q_r`), and `ω₁ : ℝ` (`0 < ω₁`) such that
for `λ = 2 π i / ω₁`,
`λ ^ 4 * tateShortA (q_r : ℂ) = (A : ℂ)` and `λ ^ 6 * tateShortB (q_r : ℂ) = (B : ℂ)`. -/
theorem exists_real_tate_uniformization_params_all (A B : ℤ)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∃ (τ : ℍ) (q_r ω₁ : ℝ),
      0 < |q_r| ∧ |q_r| < 1 ∧ 0 < ω₁ ∧
      cexp (2 * Real.pi * I * (τ : ℂ)) = (q_r : ℂ) ∧
      ((2 * Real.pi * I / (ω₁ : ℂ)) ^ 4) * tateShortA (q_r : ℂ) = (A : ℂ) ∧
      ((2 * Real.pi * I / (ω₁ : ℂ)) ^ 6) * tateShortB (q_r : ℂ) = (B : ℂ) := by
  by_cases hA : A = 0
  · -- `A = 0` (`j = 0`, `B ≠ 0`): use `τPos = 1/2 + i √3/2` and `τNeg = 1/2 + i/(2√3)` on `tauNegRay`.
    have hB : B ≠ 0 := by
      intro hB0; apply hΔ; rw [hA, hB0]; norm_num
    have hB_r : (B : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hB
    let tPos : ℝ := Real.sqrt 3 / 2
    have htPos : 0 < tPos := by dsimp [tPos]; positivity
    let τPos : ℍ := tauNegRay tPos htPos
    let tNeg : ℝ := (4 * tPos)⁻¹
    have htNeg : 0 < tNeg := inv_pos.mpr (by positivity)
    let τNeg : ℍ := tauNegRay tNeg htNeg
    have hE4_pos0 : E₄ τPos = 0 := by
      have he := levelOne_transform E₄ orderThreeSL2 τPos
      rw [show orderThreeSL2 • τPos = τPos from orderThreeSL2_fix_rho] at he
      have hc : (orderThreeSL2 1 0 : ℂ) = 1 := by simp [orderThreeSL2]
      have hd : (orderThreeSL2 1 1 : ℂ) = -1 := by simp [orderThreeSL2]
      rw [hc, hd] at he
      set w : ℂ := 1 * (τPos : ℂ) + (-1 : ℂ)
      have hw_val : w = (-1 / 2 : ℂ) + I * (tPos : ℂ) := by
        dsimp [w, τPos, tauNegRay]; ring
      have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
        have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        exact_mod_cast hr
      have ht_sq : (tPos : ℂ) ^ 2 = (3 / 4 : ℂ) := by
        dsimp [tPos]; push_cast; rw [div_pow, hsq3]; norm_num
      have hw3 : w ^ 3 = 1 := by
        rw [hw_val]
        calc ((-1 / 2 : ℂ) + I * (tPos : ℂ)) ^ 3
            = -1 / 8 + (3 / 4 : ℂ) * I * (tPos : ℂ) -
                (3 / 2 : ℂ) * (I ^ 2) * (tPos : ℂ) ^ 2 +
                (I ^ 2) * I * ((tPos : ℂ) ^ 2 * (tPos : ℂ)) := by ring
          _ = 1 := by rw [Complex.I_sq, ht_sq]; ring
      have hw4 : w ^ (4 : ℤ) = w := by
        rw [zpow_ofNat]
        calc w ^ 4 = w ^ 3 * w := by ring
          _ = w := by rw [hw3, one_mul]
      rw [hw4] at he
      have hw_ne1 : w - 1 ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        rw [hw_val] at hre
        simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.one_re] at hre
        norm_num at hre
      have hmul0 : (w - 1) * E₄ τPos = 0 := by linear_combination -he
      exact (mul_eq_zero.mp hmul0).resolve_left hw_ne1
    have hM2 := halfLineSL2_tauNegRay tPos htPos
    have hE4_neg0 : E₄ τNeg = 0 := by
      have he := levelOne_transform E₄ halfLineSL2 τPos
      rw [hM2, hE4_pos0, mul_zero] at he
      exact he
    have hE6_neg_rel : (E₆ τNeg).re = -64 * tPos ^ 6 * (E₆ τPos).re := by
      have he := levelOne_transform E₆ halfLineSL2 τPos
      rw [hM2] at he
      have hc : (halfLineSL2 1 0 : ℂ) = 2 := by simp [halfLineSL2]
      have hd : (halfLineSL2 1 1 : ℂ) = -1 := by simp [halfLineSL2]
      have hlin : (halfLineSL2 1 0 : ℂ) * (τPos : ℂ) + (halfLineSL2 1 1 : ℂ) = 2 * I * (tPos : ℂ) := by
        rw [hc, hd]; change (2 : ℂ) * ((1 / 2 : ℂ) + I * (tPos : ℂ)) + (-1 : ℂ) = 2 * I * (tPos : ℂ); ring
      rw [hlin] at he
      have hp6 : (2 * I * (tPos : ℂ)) ^ (6 : ℤ) = ((-64 * tPos ^ 6 : ℝ) : ℂ) := by
        rw [zpow_ofNat]; push_cast
        have hI6 : I ^ 6 = -1 := by
          calc I ^ 6 = I ^ 4 * I ^ 2 := by ring
            _ = -1 := by rw [Complex.I_pow_four, Complex.I_sq]; ring
        linear_combination (64 : ℂ) * (tPos : ℂ) ^ 6 * hI6
      rw [hp6] at he
      have hq_abs : ∀ {t : ℝ}, 0 < t → |-Real.exp (-2 * Real.pi * t)| < 1 ∧
          -Real.exp (-2 * Real.pi * t) ≠ 0 := by
        intro t ht
        rw [abs_neg, abs_of_pos (Real.exp_pos _)]
        exact ⟨Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]),
          neg_ne_zero.mpr (Real.exp_ne_zero _)⟩
      obtain ⟨_, hE6_re, _, _, _, _⟩ := real_E4_E6_discriminant_of_real_q τPos
        (cexp_tauNegRay tPos htPos) (hq_abs htPos).1 (hq_abs htPos).2
      rw [hE6_re] at he
      have he_cast : E₆ τNeg = (((-64 * tPos ^ 6 * (E₆ τPos).re : ℝ)) : ℂ) := by
        rw [he]; norm_cast
      exact Complex.ofReal_injective ((real_E4_E6_discriminant_of_real_q τNeg
        (cexp_tauNegRay tNeg htNeg) (hq_abs htNeg).1 (hq_abs htNeg).2).2.1.symm.trans he_cast)
    have hq_neg_props : ∀ {t : ℝ} (ht : 0 < t),
        0 < |-Real.exp (-2 * Real.pi * t)| ∧ |-Real.exp (-2 * Real.pi * t)| < 1 ∧
        -Real.exp (-2 * Real.pi * t) < 0 := by
      intro t ht
      rw [abs_neg, abs_of_pos (Real.exp_pos _)]
      exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]),
        neg_lt_zero.mpr (Real.exp_pos _)⟩
    have hE6_pos_ne0 : (E₆ τPos).re ≠ 0 := by
      obtain ⟨_, _, hΔ_re, hΔ_rel, _, _⟩ := real_E4_E6_discriminant_of_real_q τPos
        (cexp_tauNegRay tPos htPos) (hq_neg_props htPos).2.1 (hq_neg_props htPos).2.2.ne
      intro h0
      have hE4_re0 : (E₄ τPos).re = 0 := by rw [hE4_pos0]; simp
      rw [hE4_re0, h0] at hΔ_rel
      norm_num at hΔ_rel
      apply ModularForm.discriminant_ne_zero τPos
      rw [hΔ_re, hΔ_rel, Complex.ofReal_zero]
    have hex_τ : ∃ (τ : ℍ) (q_r : ℝ),
        0 < |q_r| ∧ |q_r| < 1 ∧ cexp (2 * Real.pi * I * (τ : ℂ)) = (q_r : ℂ) ∧
        E₄ τ = 0 ∧ 0 < -(E₆ τ).re * (B : ℝ) := by
      rcases lt_or_gt_of_ne (mul_ne_zero (neg_ne_zero.mpr hE6_pos_ne0) hB_r) with hneg | hpos
      · refine ⟨τNeg, -Real.exp (-2 * Real.pi * tNeg), (hq_neg_props htNeg).1, (hq_neg_props htNeg).2.1,
          cexp_tauNegRay tNeg htNeg, hE4_neg0, ?_⟩
        rw [hE6_neg_rel]
        have ht6 : 0 < 64 * tPos ^ 6 := by positivity
        nlinarith
      · exact ⟨τPos, -Real.exp (-2 * Real.pi * tPos), (hq_neg_props htPos).1, (hq_neg_props htPos).2.1,
          cexp_tauNegRay tPos htPos, hE4_pos0, hpos⟩
    obtain ⟨τ, q_r, hq0, hq1, hq_eq, hE4_0, hE6B_pos⟩ := hex_τ
    obtain ⟨_, hE6_re, _, _, _, _⟩ :=
      real_E4_E6_discriminant_of_real_q τ hq_eq hq1 (abs_pos.mp hq0)
    have hratio_pos : 0 < -(E₆ τ).re / (864 * (B : ℝ)) := by
      have h1 : 0 < (-(E₆ τ).re * (B : ℝ)) / (864 * (B : ℝ) ^ 2) :=
        div_pos hE6B_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hB_r))
      convert h1 using 1; field_simp [hB_r]
    set r₀ : ℝ := (-(E₆ τ).re / (864 * (B : ℝ))) ^ ((1 / 6 : ℝ))
    have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos hratio_pos _
    have hr₀_pow6 : r₀ ^ 6 = -(E₆ τ).re / (864 * (B : ℝ)) := by
      dsimp [r₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul hratio_pos.le]; norm_num
    set ω₁ : ℝ := 2 * Real.pi * r₀
    have hω₁_pos : 0 < ω₁ := mul_pos (mul_pos two_pos Real.pi_pos) hr₀_pos
    have hlam_base : 2 * (Real.pi : ℂ) * I / (ω₁ : ℂ) = I / (r₀ : ℂ) := by
      dsimp [ω₁]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hr0c : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
      push_cast; field_simp [hpi, hr0c]
    refine ⟨τ, q_r, ω₁, hq0, hq1, hω₁_pos, hq_eq, ?_, ?_⟩
    · rw [← hq_eq, (E4_eq_tateE4_and_tateShortA τ).2, hE4_0, hA]; simp
    · rw [← hq_eq, (E6_eq_tateE6_and_tateShortB τ).2, hE6_re]
      have hlam6 : (2 * (Real.pi : ℂ) * I / (ω₁ : ℂ)) ^ 6 = ((-(r₀ ^ 6)⁻¹ : ℝ) : ℂ) := by
        rw [hlam_base, div_pow]
        have hI6 : I ^ 6 = -1 := by
          calc I ^ 6 = I ^ 4 * I ^ 2 := by ring
            _ = -1 := by rw [Complex.I_pow_four, Complex.I_sq]; ring
        rw [hI6]; push_cast; ring
      rw [hlam6]
      have hE6_ne0 : (E₆ τ).re ≠ 0 := fun h0 ↦ by simp [h0] at hE6B_pos
      have hB_calc : (-(r₀ ^ 6)⁻¹ : ℝ) * ((E₆ τ).re / 864) = (B : ℝ) := by
        rw [hr₀_pow6]; field_simp [hB_r, hE6_ne0]
      have hc : ((-(r₀ ^ 6)⁻¹ : ℝ) : ℂ) * (((E₆ τ).re : ℂ) / 864) =
          (((-(r₀ ^ 6)⁻¹ : ℝ) * ((E₆ τ).re / 864) : ℝ) : ℂ) := by push_cast; ring
      rw [hc, hB_calc]; norm_cast
  · by_cases hB : B = 0
    · -- `B = 0` (`j = 1728`, `A ≠ 0`): use `tauPosRay 1` (`A < 0`) or `tauNegRay (1/2)` (`A > 0`).
      have hA_r : (A : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hA
      have hI6 : I ^ (6 : ℤ) = -1 := by
        rw [zpow_ofNat]
        calc I ^ 6 = I ^ 4 * I ^ 2 := by ring
          _ = -1 := by rw [Complex.I_pow_four, Complex.I_sq]; ring
      have hex_τ : ∃ (τ : ℍ) (q_r : ℝ),
          0 < |q_r| ∧ |q_r| < 1 ∧ cexp (2 * Real.pi * I * (τ : ℂ)) = (q_r : ℂ) ∧
          E₆ τ = 0 ∧ 0 < -(E₄ τ).re * (A : ℝ) := by
        rcases lt_or_gt_of_ne hA_r with hA_lt | hA_gt
        · let τ₁ : ℍ := tauPosRay 1 zero_lt_one
          let q₁ : ℝ := Real.exp (-2 * Real.pi * 1)
          have hq₁_pos : 0 < q₁ := Real.exp_pos _
          have hq₁_lt1 : |q₁| < 1 := by
            rw [abs_of_pos hq₁_pos]
            exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
          have hE6_1 : E₆ τ₁ = 0 := by
            have he := levelOne_transform E₆ ModularGroup.S τ₁
            have hS1 : ModularGroup.S • τ₁ = τ₁ := by
              have hs := modular_S_tauPosRay 1 zero_lt_one
              have hinv : tauPosRay (1 : ℝ)⁻¹ (inv_pos.mpr zero_lt_one) = τ₁ := by
                ext; simp [τ₁, tauPosRay]
              exact hs.trans hinv
            rw [hS1] at he
            have hlin : (ModularGroup.S 1 0 : ℂ) * (τ₁ : ℂ) + (ModularGroup.S 1 1 : ℂ) = I := by
              simp [ModularGroup.S, τ₁, tauPosRay]
            rw [hlin, hI6] at he
            linear_combination (1 / 2 : ℂ) * he
          obtain ⟨_, _, _, hΔ_rel, hΔ_pos, _⟩ := real_E4_E6_discriminant_of_real_q τ₁
            (cexp_tauPosRay 1 zero_lt_one) hq₁_lt1 hq₁_pos.ne'
          have hE6_re0 : (E₆ τ₁).re = 0 := by rw [hE6_1]; simp
          have hΔ1_pos : 0 < (ModularForm.discriminant τ₁).re := hΔ_pos hq₁_pos
          rw [hE6_re0] at hΔ_rel
          have hcube_pos : 0 < (E₄ τ₁).re ^ 3 := by linarith
          have hE4_pos : 0 < (E₄ τ₁).re := by
            by_contra hnot
            have hle : (E₄ τ₁).re ≤ 0 := not_lt.mp hnot
            have : (E₄ τ₁).re ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) hle
            linarith
          exact ⟨τ₁, q₁, by rwa [abs_of_pos hq₁_pos], hq₁_lt1, cexp_tauPosRay 1 zero_lt_one,
            hE6_1, by nlinarith⟩
        · let τ₂ : ℍ := tauNegRay (1 / 2) (by norm_num)
          let q₂ : ℝ := -Real.exp (-2 * Real.pi * (1 / 2))
          have hq₂_neg : q₂ < 0 := neg_lt_zero.mpr (Real.exp_pos _)
          have hq₂_abs0 : 0 < |q₂| := abs_pos.mpr hq₂_neg.ne
          have hq₂_lt1 : |q₂| < 1 := by
            dsimp [q₂]; rw [abs_neg, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
          have hE6_2 : E₆ τ₂ = 0 := by
            have he := levelOne_transform E₆ halfLineSL2 τ₂
            have hM2 : halfLineSL2 • τ₂ = τ₂ := by
              have hm := halfLineSL2_tauNegRay (1 / 2) (by norm_num)
              have hsame : tauNegRay ((4 * (1 / 2 : ℝ))⁻¹) (by positivity) = τ₂ := by
                ext; change (1 / 2 : ℂ) + I * ((((4 * (1 / 2 : ℝ))⁻¹) : ℝ) : ℂ) =
                  (1 / 2 : ℂ) + I * (((1 / 2 : ℝ) : ℝ) : ℂ)
                norm_num
              exact hm.trans hsame
            rw [hM2] at he
            have hc : (halfLineSL2 1 0 : ℂ) = 2 := by simp [halfLineSL2]
            have hd : (halfLineSL2 1 1 : ℂ) = -1 := by simp [halfLineSL2]
            have hτ₂_coe : (τ₂ : ℂ) = (1 / 2 : ℂ) + I * (((1 / 2 : ℝ) : ℝ) : ℂ) := rfl
            have hlin : (halfLineSL2 1 0 : ℂ) * (τ₂ : ℂ) + (halfLineSL2 1 1 : ℂ) = I := by
              rw [hc, hd, hτ₂_coe]; push_cast; ring
            rw [hlin, hI6] at he
            linear_combination (1 / 2 : ℂ) * he
          obtain ⟨_, _, _, hΔ_rel, _, hΔ_neg⟩ := real_E4_E6_discriminant_of_real_q τ₂
            (cexp_tauNegRay (1 / 2) (by norm_num)) hq₂_lt1 hq₂_neg.ne
          have hE6_re0 : (E₆ τ₂).re = 0 := by rw [hE6_2]; simp
          have hΔ2_neg : (ModularForm.discriminant τ₂).re < 0 := hΔ_neg hq₂_neg
          rw [hE6_re0] at hΔ_rel
          have hcube_neg : (E₄ τ₂).re ^ 3 < 0 := by linarith
          have hE4_neg : (E₄ τ₂).re < 0 := by
            by_contra hnot
            have hge : 0 ≤ (E₄ τ₂).re := not_lt.mp hnot
            have : 0 ≤ (E₄ τ₂).re ^ 3 := pow_nonneg hge 3
            linarith
          exact ⟨τ₂, q₂, hq₂_abs0, hq₂_lt1, cexp_tauNegRay (1 / 2) (by norm_num),
            hE6_2, by nlinarith⟩
      obtain ⟨τ, q_r, hq0, hq1, hq_eq, hE6_0, hE4A_pos⟩ := hex_τ
      obtain ⟨hE4_re, _, _, _, _, _⟩ :=
        real_E4_E6_discriminant_of_real_q τ hq_eq hq1 (abs_pos.mp hq0)
      have hratio_pos : 0 < -(E₄ τ).re / (48 * (A : ℝ)) := by
        have h1 : 0 < (-(E₄ τ).re * (A : ℝ)) / (48 * (A : ℝ) ^ 2) :=
          div_pos hE4A_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hA_r))
        convert h1 using 1; field_simp [hA_r]
      set r₀ : ℝ := (-(E₄ τ).re / (48 * (A : ℝ))) ^ ((1 / 4 : ℝ))
      have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos hratio_pos _
      have hr₀_pow4 : r₀ ^ 4 = -(E₄ τ).re / (48 * (A : ℝ)) := by
        dsimp [r₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul hratio_pos.le]; norm_num
      set ω₁ : ℝ := 2 * Real.pi * r₀
      have hω₁_pos : 0 < ω₁ := mul_pos (mul_pos two_pos Real.pi_pos) hr₀_pos
      have hlam_base : 2 * (Real.pi : ℂ) * I / (ω₁ : ℂ) = I / (r₀ : ℂ) := by
        dsimp [ω₁]
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hr0c : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
        push_cast; field_simp [hpi, hr0c]
      refine ⟨τ, q_r, ω₁, hq0, hq1, hω₁_pos, hq_eq, ?_, ?_⟩
      · rw [← hq_eq, (E4_eq_tateE4_and_tateShortA τ).2, hE4_re]
        have hlam4 : (2 * (Real.pi : ℂ) * I / (ω₁ : ℂ)) ^ 4 = (((r₀ ^ 4)⁻¹ : ℝ) : ℂ) := by
          rw [hlam_base, div_pow, Complex.I_pow_four]; push_cast; ring
        rw [hlam4]
        have hE4_ne0 : (E₄ τ).re ≠ 0 := fun h0 ↦ by simp [h0] at hE4A_pos
        have hA_calc : (r₀ ^ 4)⁻¹ * (-(E₄ τ).re / 48) = (A : ℝ) := by
          rw [hr₀_pow4]; field_simp [hA_r, hE4_ne0]
        have hc : (((r₀ ^ 4)⁻¹ : ℝ) : ℂ) * (-((E₄ τ).re : ℂ) / 48) =
            ((((r₀ ^ 4)⁻¹ : ℝ) * (-(E₄ τ).re / 48) : ℝ) : ℂ) := by push_cast; ring
        rw [hc, hA_calc]; norm_cast
      · rw [← hq_eq, (E6_eq_tateE6_and_tateShortB τ).2, hE6_0, hB]; simp
    · exact exists_real_tate_uniformization_params A B hΔ hA hB

end ComplexEisensteinAndRealPeriodExistence

end TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve

end
