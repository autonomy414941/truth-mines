/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.MirabolicEisenstein.Theta
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson.Translated
public import TruthMines.Core.NumberTheory.Automorphic.Global.ConstantTerm
public import TruthMines.Core.NumberTheory.Arith.Thesis.Zeta
public import TruthMines.Core.NumberTheory.Arith.Thesis.Standard
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Group.LIntegral

/-! # Integrability and positive volume of idelic shells

Recovered from the number-field mirabolic Eisenstein development. The adelic
determinant modulus and scalar center below are the canonical Core and Mathlib ones. -/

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
private lemma standard_zeta_not_analyticAt_one (K : Type*) [Field K] [NumberField K] :
    ¬ AnalyticAt ℂ (Thesis.Z ((1 : CFT.Hecke K).standard) 1) 1 := by
  let : Thesis.LTheory := TruthMines.Core.NumberTheory.Arith.Thesis.assemblyStepLTheory
  let f₀ : Thesis.Tests K := (1 : CFT.Hecke K).standard
  have hf₀ : Thesis.Test f₀ := CFT.Hecke.test_standard (1 : CFT.Hecke K)
  have heq_gt : ∀ {s : ℂ}, 1 < s.re →
      (1 : CFT.Hecke K).invArch s * Thesis.Z f₀ 1 s = (1 : CFT.Hecke K).L ∅ s := by
    intro s hs
    have hs0 : 0 < s.re := lt_trans zero_lt_one hs
    exact (1 : CFT.Hecke K).standard_product hs0
      ((1 : CFT.Hecke K).L_empty_hasProd hs)
      (Thesis.Test.Z_hasProd (1 : CFT.Hecke K) hf₀ hs)
  have hev₂ : (fun s => (1 : CFT.Hecke K).invArch s * Thesis.Z f₀ 1 s) =ᶠ[𝓝[≠] (2 : ℂ)]
      (1 : CFT.Hecke K).L ∅ := by
    have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by norm_num
    exact eventually_nhdsWithin_of_eventually_nhds
      (Filter.Eventually.mono (hopen.mem_nhds hmem) fun s hs => heq_gt hs)
  have hinv_nf : MeromorphicNFOn (1 : CFT.Hecke K).invArch Set.univ :=
    fun s _ => ((1 : CFT.Hecke K).analyticAt_invArch s).meromorphicNFAt
  have hM_lhs : MeromorphicOn
      (fun s => (1 : CFT.Hecke K).invArch s * Thesis.Z f₀ 1 s) Set.univ :=
    hinv_nf.meromorphicOn.mul
      (Thesis.Tate.completed_nf (Thesis.thetaStar f₀) 1).meromorphicOn
  have hM_rhs : MeromorphicOn ((1 : CFT.Hecke K).L ∅) Set.univ :=
    (1 : CFT.Hecke K).L_meromorphicOn ∅
  have hev₁ : (fun s => (1 : CFT.Hecke K).invArch s * Thesis.Z f₀ 1 s) =ᶠ[𝓝[≠] (1 : ℂ)]
      (1 : CFT.Hecke K).L ∅ :=
    Thesis.mero_eq_on isPreconnected_univ hM_lhs hM_rhs
      (Set.mem_univ (2 : ℂ)) hev₂ (Set.mem_univ (1 : ℂ))
  intro hZ_an
  have hprod_an : AnalyticAt ℂ (fun s => (1 : CFT.Hecke K).invArch s * Thesis.Z f₀ 1 s) 1 :=
    ((1 : CFT.Hecke K).analyticAt_invArch 1).mul hZ_an
  have hord_eq : meromorphicOrderAt ((1 : CFT.Hecke K).L ∅) 1 =
      meromorphicOrderAt (fun s => (1 : CFT.Hecke K).invArch s * Thesis.Z f₀ 1 s) 1 :=
    meromorphicOrderAt_congr hev₁.symm
  have hord_L : meromorphicOrderAt ((1 : CFT.Hecke K).L ∅) 1 = (-1 : ℤ) := by
    simpa using CFT.Hecke.L_order_one (1 : CFT.Hecke K) ∅
  rw [hord_L, hprod_an.meromorphicOrderAt_eq] at hord_eq
  cases h : analyticOrderAt (fun s => (1 : CFT.Hecke K).invArch s * Thesis.Z f₀ 1 s) 1 with
  | top =>
    rw [h] at hord_eq
    exact WithTop.coe_ne_top hord_eq
  | coe m =>
    rw [h] at hord_eq
    change ((-1 : ℤ) : WithTop ℤ) = ((m : ℤ) : WithTop ℤ) at hord_eq
    have hm : (-1 : ℤ) = (m : ℤ) := WithTop.coe_inj.mp hord_eq
    omega

/-- The idelic slice measure `Idele.classSlice K` on `𝔸_K^×` is nonvanishing for every
number field `K`. -/
theorem idele_classSlice_ne_zero (K : Type*) [Field K] [NumberField K] :
    Idele.classSlice K ≠ 0 := by
  intro h0
  let f₀ : Thesis.Tests K := (1 : CFT.Hecke K).standard
  have hf₀ : Thesis.Test f₀ := CFT.Hecke.test_standard (1 : CFT.Hecke K)
  have hev₂ : Thesis.Z f₀ 1 =ᶠ[𝓝[≠] (2 : ℂ)] (0 : ℂ → ℂ) := by
    have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by norm_num
    refine eventually_nhdsWithin_of_eventually_nhds
      (Filter.Eventually.mono (hopen.mem_nhds hmem) fun s hs => ?_)
    change Thesis.Tate.completed (Thesis.thetaStar f₀) 1 s = 0
    rw [hf₀.zetaPair.completed_eq 1 hs]
    unfold Thesis.Tate.zeta
    rw [h0, integral_zero_measure]
  have hzero_nf : MeromorphicNFOn (0 : ℂ → ℂ) Set.univ :=
    fun s _ => analyticAt_const.meromorphicNFAt
  have hZ_zero : Thesis.Z f₀ 1 = 0 :=
    Thesis.meroNF_ext (Thesis.Tate.completed_nf _ _) hzero_nf hev₂
  apply standard_zeta_not_analyticAt_one K
  rw [hZ_zero]
  exact analyticAt_const

private lemma standard_hat_zero_ne_zero (K : Type*) [Field K] [NumberField K] :
    Thesis.tensor (Thesis.hat ((1 : CFT.Hecke K).standard)) 0 ≠ 0 := by
  intro hv0
  let f₀ : Thesis.Tests K := (1 : CFT.Hecke K).standard
  have hf₀ : Thesis.Test f₀ := CFT.Hecke.test_standard (1 : CFT.Hecke K)
  obtain ⟨a, ha_mod, _⟩ := Thesis.Tate.exists_exp (1 : CFT.Hecke K) 1
  have ha_ne : Idele.moduleCharacter a ≠ 1 := by
    rw [ha_mod]
    exact (Real.one_lt_exp_iff.mpr zero_lt_one).ne'
  have hpair0 : Thesis.Tate.Pair (Thesis.thetaStar f₀) (Thesis.thetaStar (Thesis.hat f₀))
      (Thesis.tensor f₀ 0) 0 := by
    have hp := hf₀.thetaStar_pair
    rwa [hv0] at hp
  have hpair1 : Thesis.Tate.Pair
      (Thesis.Tate.diff (Thesis.thetaStar f₀) a 1)
      (Thesis.Tate.diff (Thesis.thetaStar (Thesis.hat f₀)) a⁻¹
        (1 / (Idele.moduleCharacter a : ℂ))) 0 0 := by
    have hp := hpair0.diff a 1
    simpa using hp
  let F₁ : Idele K → ℂ := Thesis.Tate.diff (Thesis.thetaStar f₀) a 1
  have hF₁_an : ∀ s : ℂ, AnalyticAt ℂ (Thesis.Tate.zeta F₁ 1) s :=
    Thesis.Tate.Pair.center_analytic 1 hpair1 (hf₀.regular.diff a 1)
      (hf₀.hat.regular.diff a⁻¹ _)
  let g_quot : ℂ → ℂ := fun s => Thesis.Tate.zeta F₁ 1 s / Thesis.Tate.delta 1 a s
  have hdel_ne1 : Thesis.Tate.delta (1 : CFT.Hecke K) a 1 ≠ 0 :=
    Thesis.Tate.delta_ne 1 ha_ne (by norm_num : (1 : ℂ).re ≠ 0)
  have hg_an1 : AnalyticAt ℂ g_quot 1 :=
    (hF₁_an 1).div (Thesis.Tate.delta_analytic 1 a 1) hdel_ne1
  have hF₁_nf : MeromorphicNFOn (Thesis.Tate.zeta F₁ 1) Set.univ :=
    fun s _ => (hF₁_an s).meromorphicNFAt
  have hdel_nf : MeromorphicNFOn (Thesis.Tate.delta (1 : CFT.Hecke K) a) Set.univ :=
    fun s _ => (Thesis.Tate.delta_analytic 1 a s).meromorphicNFAt
  have hg_mero : MeromorphicOn g_quot Set.univ :=
    hF₁_nf.meromorphicOn.div hdel_nf.meromorphicOn
  have hev₂ : Thesis.Z f₀ 1 =ᶠ[𝓝[≠] (2 : ℂ)] g_quot := by
    have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by norm_num
    refine eventually_nhdsWithin_of_eventually_nhds
      (Filter.Eventually.mono (hopen.mem_nhds hmem) fun s hs => ?_)
    have hdel_s : Thesis.Tate.delta (1 : CFT.Hecke K) a s ≠ 0 :=
      Thesis.Tate.delta_ne 1 ha_ne (lt_trans zero_lt_one hs).ne'
    have hdiff_s : Thesis.Tate.zeta F₁ 1 s =
        Thesis.Tate.delta 1 a s * Thesis.Tate.zeta (Thesis.thetaStar f₀) 1 s := by
      have hd := hf₀.regular.zeta_diff 1 a 1 hs
      simpa [F₁, Thesis.Tate.delta] using hd
    change Thesis.Tate.completed (Thesis.thetaStar f₀) 1 s =
      Thesis.Tate.zeta F₁ 1 s / Thesis.Tate.delta 1 a s
    rw [hf₀.zetaPair.completed_eq 1 hs, hdiff_s, mul_div_cancel_left₀ _ hdel_s]
  have hev₁ : Thesis.Z f₀ 1 =ᶠ[𝓝[≠] (1 : ℂ)] g_quot :=
    Thesis.mero_eq_on isPreconnected_univ
      (Thesis.Tate.completed_nf _ _).meromorphicOn
      hg_mero (Set.mem_univ (2 : ℂ)) hev₂ (Set.mem_univ (1 : ℂ))
  exact standard_zeta_not_analyticAt_one K
    (Thesis.mero_analytic (Thesis.Tate.completed_nf _ _ (Set.mem_univ 1)) hg_an1 hev₁)

/-- Small-idele power integrability on `Idele.classSlice K`:
for every `R > 0` and `ε > 0`, `1_{|t| ≤ R} |t|_{𝔸_K}^ε` is integrable with respect to
`Idele.classSlice K`. -/
theorem integrableOn_idele_le_rpow {K : Type*} [Field K] [NumberField K]
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    Integrable (Set.indicator {t : Idele K | Idele.moduleCharacter t ≤ R}
      (fun t => (Idele.moduleCharacter t) ^ ε)) (Idele.classSlice K) := by
  let f₀ : Thesis.Tests K := (1 : CFT.Hecke K).standard
  have hf₀ : Thesis.Test f₀ := CFT.Hecke.test_standard (1 : CFT.Hecke K)
  let u₀ : ℂ := Thesis.tensor f₀ 0
  let v₀ : ℂ := Thesis.tensor (Thesis.hat f₀) 0
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr (standard_hat_zero_ne_zero K)
  obtain ⟨C₄, hC₄_nn, hbd₄⟩ := Thesis.Test.height_bound hf₀.hat 4
  obtain ⟨K₀, hK₀_nn, hdecay⟩ := tsum_adele_decay_idele_le K
  have htheta_hat_bd : ∀ w : Idele K, 1 ≤ Idele.moduleCharacter w →
      ‖Thesis.thetaStar (Thesis.hat f₀) w‖ ≤ (C₄ * K₀) * (Idele.moduleCharacter w)⁻¹ := by
    intro w hw
    obtain ⟨hsum_d, htsum_d⟩ := hdecay w hw
    have hterm : ∀ x : Kˣ,
        ‖Thesis.tensor (Thesis.hat f₀) (Idele.toAdele (w * Idele.diag x))‖ ≤
          (C₄ * (Idele.moduleCharacter w)⁻¹) *
            (Idele.toAdele w * algebraMap K (Adele K) (x : K)).decay := by
      intro x
      let z : Adele K := Idele.toAdele (w * Idele.diag x)
      have hz_eq : z = Idele.toAdele w * algebraMap K (Adele K) (x : K) := by
        simp [z, map_mul, Idele.toAdele_diag]
      have hwh : Idele.moduleCharacter w ≤ z.height := by
        have h1 := moduleCharacter_le_height_toAdele (w * Idele.diag x)
        rwa [map_mul, Idele.moduleCharacter_diag, mul_one] at h1
      have hpow : Idele.moduleCharacter w * z.height ^ 3 ≤ z.height ^ 4 := by
        have h4 : z.height ^ 4 = z.height * z.height ^ 3 := by ring
        rw [h4]
        exact mul_le_mul_of_nonneg_right hwh (pow_nonneg (Adele.height_pos z).le 3)
      have hmain := le_trans (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)) (hbd₄ z)
      have hw_pos : 0 < Idele.moduleCharacter w := Idele.moduleCharacter_pos w
      have hh_pos : 0 < z.height ^ 3 := pow_pos (Adele.height_pos z) 3
      rw [← hz_eq]
      change ‖Thesis.tensor (Thesis.hat f₀) z‖ ≤
        (C₄ * (Idele.moduleCharacter w)⁻¹) * (z.height ^ 3)⁻¹
      exact (le_mul_inv_iff₀ hh_pos).mpr ((le_mul_inv_iff₀ hw_pos).mpr (by linarith [hmain]))
    let emb : Kˣ ↪ K := ⟨Units.val, fun _ _ => Units.ext⟩
    have hfin_u : ∀ F : Finset Kˣ,
        (∑ x ∈ F, (Idele.toAdele w * algebraMap K (Adele K) (x : K)).decay) ≤ K₀ := by
      intro F
      have heq_u : (∑ x ∈ F, (Idele.toAdele w * algebraMap K (Adele K) (x : K)).decay) =
          ∑ β ∈ F.map emb, (Idele.toAdele w * algebraMap K (Adele K) β).decay := by
        rw [Finset.sum_map]
        rfl
      rw [heq_u]
      exact le_trans (hsum_d.sum_le_tsum (F.map emb) fun _ _ => Adele.decay_nonneg _) htsum_d
    have hsum_u : Summable (fun x : Kˣ =>
        (Idele.toAdele w * algebraMap K (Adele K) (x : K)).decay) :=
      summable_of_sum_le (fun _ => Adele.decay_nonneg _) hfin_u
    have htsum_u : (∑' x : Kˣ, (Idele.toAdele w * algebraMap K (Adele K) (x : K)).decay) ≤ K₀ :=
      hsum_u.tsum_le_of_sum_le hfin_u
    have hC_nn : 0 ≤ C₄ * (Idele.moduleCharacter w)⁻¹ :=
      mul_nonneg hC₄_nn (inv_nonneg.mpr (Idele.moduleCharacter_pos w).le)
    have hsum_norm : Summable (fun x : Kˣ =>
        ‖Thesis.tensor (Thesis.hat f₀) (Idele.toAdele (w * Idele.diag x))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hsum_u.mul_left _)
    change ‖∑' x : Kˣ, Thesis.tensor (Thesis.hat f₀) (Idele.toAdele (w * Idele.diag x))‖ ≤ _
    calc ‖∑' x : Kˣ, Thesis.tensor (Thesis.hat f₀) (Idele.toAdele (w * Idele.diag x))‖
        ≤ ∑' x : Kˣ, ‖Thesis.tensor (Thesis.hat f₀) (Idele.toAdele (w * Idele.diag x))‖ :=
          norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' x : Kˣ, (C₄ * (Idele.moduleCharacter w)⁻¹) *
            (Idele.toAdele w * algebraMap K (Adele K) (x : K)).decay :=
          hsum_norm.tsum_le_tsum hterm (hsum_u.mul_left _)
      _ = (C₄ * (Idele.moduleCharacter w)⁻¹) *
            ∑' x : Kˣ, (Idele.toAdele w * algebraMap K (Adele K) (x : K)).decay :=
          tsum_mul_left
      _ ≤ (C₄ * (Idele.moduleCharacter w)⁻¹) * K₀ :=
          mul_le_mul_of_nonneg_left htsum_u hC_nn
      _ = (C₄ * K₀) * (Idele.moduleCharacter w)⁻¹ := by ring
  let D_den : ℝ := 4 * (C₄ * K₀ + ‖u₀‖ + 1)
  have hD_pos : 0 < D_den := by
    have : 0 ≤ C₄ * K₀ := mul_nonneg hC₄_nn hK₀_nn
    have : 0 ≤ ‖u₀‖ := norm_nonneg u₀
    positivity
  let δ₀ : ℝ := min 1 (‖v₀‖ / D_den)
  have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (div_pos hv₀_pos hD_pos)
  have htheta_lower : ∀ u : Idele K, Idele.moduleCharacter u ≤ δ₀ →
      (‖v₀‖ / 2) * (Idele.moduleCharacter u)⁻¹ ≤ ‖Thesis.thetaStar f₀ u‖ := by
    intro u hu
    have hu_pos : 0 < Idele.moduleCharacter u := Idele.moduleCharacter_pos u
    have hu_le1 : Idele.moduleCharacter u ≤ 1 := le_trans hu (min_le_left _ _)
    have hu_le_div : Idele.moduleCharacter u ≤ ‖v₀‖ / D_den := le_trans hu (min_le_right _ _)
    have hu_mul_D : Idele.moduleCharacter u * D_den ≤ ‖v₀‖ :=
      (le_div_iff₀ hD_pos).mp hu_le_div
    have hinv_ge1 : 1 ≤ Idele.moduleCharacter u⁻¹ := by
      rw [map_inv]
      exact one_le_inv₀ hu_pos |>.mpr hu_le1
    have hhat_u : ‖Thesis.thetaStar (Thesis.hat f₀) u⁻¹‖ ≤ C₄ * K₀ * Idele.moduleCharacter u := by
      have h1 := htheta_hat_bd u⁻¹ hinv_ge1
      rwa [map_inv, inv_inv] at h1
    have hpair_u : Thesis.thetaStar f₀ u + u₀ =
        ((Idele.moduleCharacter u : ℝ) : ℂ)⁻¹ *
          (Thesis.thetaStar (Thesis.hat f₀) u⁻¹ + v₀) :=
      hf₀.thetaStar_pair u
    have hnorm_rhs :
        (Idele.moduleCharacter u)⁻¹ * (‖v₀‖ - ‖Thesis.thetaStar (Thesis.hat f₀) u⁻¹‖) ≤
          ‖Thesis.thetaStar f₀ u + u₀‖ := by
      rw [hpair_u, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hu_pos.le]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hu_pos.le)
      have htri := norm_sub_norm_le v₀ (-Thesis.thetaStar (Thesis.hat f₀) u⁻¹)
      rw [sub_neg_eq_add, norm_neg, add_comm] at htri
      exact htri
    have htri2 : ‖Thesis.thetaStar f₀ u + u₀‖ - ‖u₀‖ ≤ ‖Thesis.thetaStar f₀ u‖ := by
      have h := norm_add_le (Thesis.thetaStar f₀ u) u₀
      linarith
    have hCK_le : C₄ * K₀ * Idele.moduleCharacter u ≤ ‖v₀‖ / 4 := by
      have h1 : 4 * (C₄ * K₀ * Idele.moduleCharacter u) ≤ Idele.moduleCharacter u * D_den := by
        dsimp only [D_den]
        have : 0 ≤ ‖u₀‖ := norm_nonneg u₀
        nlinarith [hu_pos.le]
      linarith [h1, hu_mul_D]
    have hu0_le : ‖u₀‖ ≤ (Idele.moduleCharacter u)⁻¹ * (‖v₀‖ / 4) := by
      rw [inv_mul_eq_div, le_div_iff₀ hu_pos]
      have h1 : 4 * (‖u₀‖ * Idele.moduleCharacter u) ≤ Idele.moduleCharacter u * D_den := by
        dsimp only [D_den]
        have : 0 ≤ C₄ * K₀ := mul_nonneg hC₄_nn hK₀_nn
        nlinarith [hu_pos.le]
      linarith [h1, hu_mul_D]
    have hstep1 : (Idele.moduleCharacter u)⁻¹ * (3 * ‖v₀‖ / 4) ≤
        ‖Thesis.thetaStar f₀ u + u₀‖ := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hu_pos.le)) hnorm_rhs
      linarith [hhat_u, hCK_le]
    linarith [htri2, hstep1, hu0_le]
  let ratio : ℝ := δ₀ / R
  have hratio_pos : 0 < ratio := div_pos hδ₀_pos hR
  obtain ⟨a, ha_mod_exp, _⟩ := Thesis.Tate.exists_exp (1 : CFT.Hecke K) (Real.log ratio)
  have ha_mod : Idele.moduleCharacter a = ratio := by
    rw [ha_mod_exp, Real.exp_log hratio_pos]
  let s₀ : ℂ := ((1 + ε : ℝ) : ℂ)
  have hs₀_re : 1 < s₀.re := by
    simp [s₀]
    linarith
  have hint_raw : Integrable (Thesis.Tate.twist (Thesis.thetaStar f₀) 1 s₀)
      (Idele.classSlice K) := hf₀.regular.int 1 hs₀_re
  have hint_shift : Integrable
      (fun t => Thesis.Tate.twist (Thesis.thetaStar f₀) 1 s₀ (a * t))
      (Idele.classSlice K) :=
    (Idele.Periodic.shift (hf₀.regular.periodic_twist 1 s₀) a).1.mpr hint_raw
  let c_pos : ℝ := (‖v₀‖ / 2) * ratio ^ ε
  have hc_pos : 0 < c_pos := mul_pos (half_pos hv₀_pos) (Real.rpow_pos_of_pos hratio_pos ε)
  have hdom : Integrable
      (fun t => c_pos⁻¹ * ‖Thesis.Tate.twist (Thesis.thetaStar f₀) 1 s₀ (a * t)‖)
      (Idele.classSlice K) :=
    hint_shift.norm.const_mul c_pos⁻¹
  have hmeas_set : MeasurableSet {t : Idele K | Idele.moduleCharacter t ≤ R} :=
    measurableSet_Iic.preimage Idele.continuous_moduleCharacter.measurable
  have hmeas_fn : AEStronglyMeasurable
      (Set.indicator {t : Idele K | Idele.moduleCharacter t ≤ R}
        (fun t => (Idele.moduleCharacter t) ^ ε)) (Idele.classSlice K) :=
    ((Idele.continuous_moduleCharacter.rpow_const fun _ => Or.inr hε.le).aestronglyMeasurable).indicator
      hmeas_set
  refine hdom.mono' hmeas_fn (.of_forall fun t => ?_)
  by_cases ht : t ∈ {t : Idele K | Idele.moduleCharacter t ≤ R}
  · rw [Set.indicator_of_mem ht]
    have ht_pos : 0 < Idele.moduleCharacter t := Idele.moduleCharacter_pos t
    have hat_le : Idele.moduleCharacter (a * t) ≤ δ₀ := by
      rw [map_mul, ha_mod]
      dsimp only [ratio]
      calc (δ₀ / R) * Idele.moduleCharacter t ≤ (δ₀ / R) * R :=
          mul_le_mul_of_nonneg_left ht hratio_pos.le
        _ = δ₀ := div_mul_cancel₀ δ₀ hR.ne'
    have hlow := htheta_lower (a * t) hat_le
    have hnorm_tw : ‖Thesis.Tate.twist (Thesis.thetaStar f₀) 1 s₀ (a * t)‖ =
        ‖Thesis.thetaStar f₀ (a * t)‖ * (Idele.moduleCharacter (a * t)) ^ (1 + ε) := by
      unfold Thesis.Tate.twist
      rw [norm_mul, CFT.Hecke.norm_zetaTwist]
      simp [s₀]
    have hat_pos : 0 < Idele.moduleCharacter (a * t) := Idele.moduleCharacter_pos (a * t)
    have hrpow_id : (Idele.moduleCharacter (a * t))⁻¹ *
        (Idele.moduleCharacter (a * t)) ^ (1 + ε) =
          ratio ^ ε * (Idele.moduleCharacter t) ^ ε := by
      rw [Real.rpow_add hat_pos 1 ε, Real.rpow_one, ← mul_assoc,
        inv_mul_cancel₀ hat_pos.ne', one_mul, map_mul, ha_mod,
        Real.mul_rpow hratio_pos.le ht_pos.le]
    have hc_mul : c_pos * (Idele.moduleCharacter t) ^ ε ≤
        ‖Thesis.Tate.twist (Thesis.thetaStar f₀) 1 s₀ (a * t)‖ := by
      rw [hnorm_tw]
      calc c_pos * (Idele.moduleCharacter t) ^ ε
          = (‖v₀‖ / 2) * ((Idele.moduleCharacter (a * t))⁻¹ *
              (Idele.moduleCharacter (a * t)) ^ (1 + ε)) := by
            rw [hrpow_id]
            dsimp only [c_pos]
            ring
        _ = ((‖v₀‖ / 2) * (Idele.moduleCharacter (a * t))⁻¹) *
              (Idele.moduleCharacter (a * t)) ^ (1 + ε) := (mul_assoc _ _ _).symm
        _ ≤ ‖Thesis.thetaStar f₀ (a * t)‖ * (Idele.moduleCharacter (a * t)) ^ (1 + ε) :=
            mul_le_mul_of_nonneg_right hlow (Real.rpow_nonneg hat_pos.le _)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le ε)]
    exact (le_inv_mul_iff₀ hc_pos).mpr hc_mul
  · rw [Set.indicator_of_notMem ht, norm_zero]
    exact mul_nonneg (inv_nonneg.mpr hc_pos.le) (norm_nonneg _)

/-- Large-idele power integrability on `Idele.classSlice K`:
for every `r > 0` and `ε > 0`, `1_{|t| ≥ r} |t|_{𝔸_K}^{-ε}` is integrable with respect to
`Idele.classSlice K`. -/
theorem integrableOn_idele_ge_neg_rpow {K : Type*} [Field K] [NumberField K]
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    Integrable (Set.indicator {t : Idele K | r ≤ Idele.moduleCharacter t}
      (fun t => (Idele.moduleCharacter t) ^ (-ε))) (Idele.classSlice K) := by
  let S_sm : Set (Idele K) := {u : Idele K | Idele.moduleCharacter u ≤ r⁻¹}
  let S_lg : Set (Idele K) := {t : Idele K | r ≤ Idele.moduleCharacter t}
  let f_small : Idele K → ℝ := S_sm.indicator (fun u => (Idele.moduleCharacter u) ^ ε)
  have hf_int : Integrable (fun u => (f_small u : ℂ)) (Idele.classSlice K) :=
    (integrableOn_idele_le_rpow (K := K) (inv_pos.mpr hr) hε).ofReal
  have hf_per : Idele.Periodic (fun u => (f_small u : ℂ)) := by
    intro u x
    dsimp only [f_small]
    have hmc : Idele.moduleCharacter (u * Idele.diag x) = Idele.moduleCharacter u := by
      rw [map_mul, Idele.moduleCharacter_diag, mul_one]
    by_cases hu : u ∈ S_sm
    · have hux : u * Idele.diag x ∈ S_sm := by simpa [S_sm, hmc] using hu
      rw [Set.indicator_of_mem hux, Set.indicator_of_mem hu, hmc]
    · have hux : u * Idele.diag x ∉ S_sm := by simpa [S_sm, hmc] using hu
      rw [Set.indicator_of_notMem hux, Set.indicator_of_notMem hu]
  have hf_inv : Integrable (fun t => (f_small t⁻¹ : ℂ)) (Idele.classSlice K) :=
    (Idele.Periodic.invert hf_per).1.mpr hf_int
  have heq : S_lg.indicator (fun t => (Idele.moduleCharacter t) ^ (-ε)) =
      fun t => ‖(f_small t⁻¹ : ℂ)‖ := by
    funext t
    have ht_pos : 0 < Idele.moduleCharacter t := Idele.moduleCharacter_pos t
    have hiff : t ∈ S_lg ↔ t⁻¹ ∈ S_sm := by
      change r ≤ Idele.moduleCharacter t ↔ Idele.moduleCharacter t⁻¹ ≤ r⁻¹
      rw [map_inv]
      exact (inv_le_inv₀ ht_pos hr).symm
    dsimp only [f_small]
    by_cases ht : t ∈ S_lg
    · have ht' : t⁻¹ ∈ S_sm := hiff.mp ht
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht', Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (Idele.moduleCharacter_pos t⁻¹).le ε),
        map_inv, Real.inv_rpow ht_pos.le, ← Real.rpow_neg ht_pos.le]
    · have ht' : t⁻¹ ∉ S_sm := mt hiff.mpr ht
      rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht', Complex.ofReal_zero, norm_zero]
  change Integrable (S_lg.indicator (fun t => (Idele.moduleCharacter t) ^ (-ε))) (Idele.classSlice K)
  rw [heq]
  exact hf_inv.norm

/-- Fundamental idelic shell `S_a = {t ∈ 𝔸_K^× | 1 ≤ |t|_{𝔸_K} < |a|_{𝔸_K}}`. -/
def ideleShell {K : Type*} [Field K] [NumberField K] (a : Idele K) : Set (Idele K) :=
  {t : Idele K | 1 ≤ Idele.moduleCharacter t ∧ Idele.moduleCharacter t < Idele.moduleCharacter a}

theorem measurableSet_ideleShell {K : Type*} [Field K] [NumberField K] (a : Idele K) :
    MeasurableSet (ideleShell a) :=
  (measurableSet_Ici.preimage Idele.continuous_moduleCharacter.measurable).inter
    (measurableSet_Iio.preimage Idele.continuous_moduleCharacter.measurable)

/-- For every idele `a` with `1 < |a|_{𝔸_K}`, the fundamental shell `ideleShell a` has strictly
positive and finite measure under `Idele.classSlice K`. -/
theorem ideleShell_measure_pos_and_lt_top {K : Type*} [Field K] [NumberField K]
    {a : Idele K} (ha : 1 < Idele.moduleCharacter a) :
    0 < (Idele.classSlice K) (ideleShell a) ∧ (Idele.classSlice K) (ideleShell a) < ⊤ ∧
      0 < (Idele.classSlice K).real (ideleShell a) := by
  have ha_pos : 0 < Idele.moduleCharacter a := lt_trans zero_lt_one ha
  have hshell_lt_top_of_upper : ∀ (R : ℝ), 0 < R →
      ∀ {S : Set (Idele K)}, MeasurableSet S →
        (∀ t ∈ S, 1 ≤ Idele.moduleCharacter t ∧ Idele.moduleCharacter t ≤ R) →
        (Idele.classSlice K) S < ⊤ := by
    intro R hR S hS hS_bd
    let S_R : Set (Idele K) := {u : Idele K | Idele.moduleCharacter u ≤ R}
    have hdom := integrableOn_idele_le_rpow (K := K) hR zero_lt_one
    have hind : Integrable (S.indicator (fun _ : Idele K => (1 : ℝ))) (Idele.classSlice K) := by
      refine hdom.mono' (aestronglyMeasurable_const.indicator hS) (.of_forall fun t => ?_)
      by_cases ht : t ∈ S
      · have ht_R : t ∈ S_R := (hS_bd t ht).2
        rw [Set.indicator_of_mem ht]
        change ‖(1 : ℝ)‖ ≤ S_R.indicator (fun u => (Idele.moduleCharacter u) ^ (1 : ℝ)) t
        rw [Set.indicator_of_mem ht_R, Real.rpow_one, Real.norm_eq_abs, abs_one]
        exact (hS_bd t ht).1
      · rw [Set.indicator_of_notMem ht, norm_zero]
        change (0 : ℝ) ≤ S_R.indicator (fun u => (Idele.moduleCharacter u) ^ (1 : ℝ)) t
        by_cases h2 : t ∈ S_R
        · rw [Set.indicator_of_mem h2]
          exact Real.rpow_nonneg (Idele.moduleCharacter_pos t).le 1
        · rw [Set.indicator_of_notMem h2]
    have hlint := hind.lintegral_lt_top
    have hle_m : (Idele.classSlice K) S ≤
        ∫⁻ t, ENNReal.ofReal (S.indicator (fun _ : Idele K => (1 : ℝ)) t) ∂Idele.classSlice K := by
      rw [← lintegral_indicator_one hS]
      refine lintegral_mono fun t => ?_
      by_cases ht : t ∈ S <;> simp [ht]
    exact lt_of_le_of_lt hle_m hlint
  have hlt_top : (Idele.classSlice K) (ideleShell a) < ⊤ :=
    hshell_lt_top_of_upper (Idele.moduleCharacter a) ha_pos (measurableSet_ideleShell a)
      fun t ht => ⟨ht.1, ht.2.le⟩
  have hpos : 0 < (Idele.classSlice K) (ideleShell a) := by
    by_contra hnot
    have hzero : (Idele.classSlice K) (ideleShell a) = 0 :=
      le_antisymm (not_lt.mp hnot) zero_le
    let f_ind : Idele K → ℂ := Set.indicator (ideleShell a) (fun _ => (1 : ℂ))
    have hf_per : Idele.Periodic f_ind := by
      intro t x
      have hmc : Idele.moduleCharacter (t * Idele.diag x) = Idele.moduleCharacter t := by
        rw [map_mul, Idele.moduleCharacter_diag, mul_one]
      have hmem_iff : t * Idele.diag x ∈ ideleShell a ↔ t ∈ ideleShell a := by
        simp [ideleShell, hmc]
      dsimp only [f_ind]
      by_cases ht : t ∈ ideleShell a
      · rw [Set.indicator_of_mem (hmem_iff.mpr ht), Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem (mt hmem_iff.mp ht), Set.indicator_of_notMem ht]
    have hint0 : ∫ t, f_ind t ∂Idele.classSlice K = 0 := by
      dsimp only [f_ind]
      rw [integral_indicator (measurableSet_ideleShell a), setIntegral_const,
        measureReal_def, hzero, ENNReal.toReal_zero, zero_smul]
    have hshift_zero : ∀ k : ℤ,
        (Idele.classSlice K) ((fun t => a ^ (-k) * t) ⁻¹' ideleShell a) = 0 := by
      intro k
      let S_k : Set (Idele K) := (fun t => a ^ (-k) * t) ⁻¹' ideleShell a
      have hSk_meas : MeasurableSet S_k :=
        (measurableSet_ideleShell a).preimage (by
          have : Continuous (fun t : Idele K => a ^ (-k) * t) :=
            (Homeomorph.mulLeft (a ^ (-k))).continuous
          exact this.measurable)
      have hfeq : (fun t => f_ind (a ^ (-k) * t)) = Set.indicator S_k (fun _ => (1 : ℂ)) := by
        funext t
        dsimp only [f_ind]
        by_cases ht : t ∈ S_k
        · have hta : a ^ (-k) * t ∈ ideleShell a := ht
          rw [Set.indicator_of_mem hta, Set.indicator_of_mem ht]
        · have hta : a ^ (-k) * t ∉ ideleShell a := ht
          rw [Set.indicator_of_notMem hta, Set.indicator_of_notMem ht]
      have hf_int0 : Integrable f_ind (Idele.classSlice K) := by
        dsimp only [f_ind]
        rw [integrable_indicator_iff (measurableSet_ideleShell a)]
        exact integrableOn_const hlt_top.ne
      obtain ⟨hSk_int, hSk_val⟩ := Idele.Periodic.shift hf_per (a ^ (-k))
      have hSk_int' := hSk_int.mpr hf_int0
      rw [hfeq] at hSk_int' hSk_val
      have hSk_fin : (Idele.classSlice K) S_k < ⊤ := by
        have hlint := hSk_int'.norm.lintegral_lt_top
        have hle_m : (Idele.classSlice K) S_k ≤
            ∫⁻ t, ENNReal.ofReal ‖S_k.indicator (fun _ : Idele K => (1 : ℂ)) t‖
              ∂Idele.classSlice K := by
          rw [← lintegral_indicator_one hSk_meas]
          refine lintegral_mono fun t => ?_
          by_cases ht : t ∈ S_k <;> simp [ht]
        exact lt_of_le_of_lt hle_m hlint
      rw [hint0, integral_indicator hSk_meas, setIntegral_const,
        Complex.real_smul, mul_one] at hSk_val
      have hreal0 : (Idele.classSlice K).real S_k = 0 := Complex.ofReal_eq_zero.mp hSk_val
      by_contra hne0
      exact absurd hreal0 (ENNReal.toReal_pos hne0 hSk_fin.ne).ne'
    have hcover : (⋃ k : ℤ, (fun t => a ^ (-k) * t) ⁻¹' ideleShell a) = Set.univ := by
      ext t
      simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
      have hlog_a : 0 < Real.log (Idele.moduleCharacter a) := Real.log_pos ha
      have ht_pos : 0 < Idele.moduleCharacter t := Idele.moduleCharacter_pos t
      let k : ℤ := ⌊Real.log (Idele.moduleCharacter t) / Real.log (Idele.moduleCharacter a)⌋
      refine ⟨k, ?_⟩
      have hk_le : (k : ℝ) * Real.log (Idele.moduleCharacter a) ≤
          Real.log (Idele.moduleCharacter t) :=
        (le_div_iff₀ hlog_a).mp (Int.floor_le _)
      have hk_lt : Real.log (Idele.moduleCharacter t) <
          ((k : ℝ) + 1) * Real.log (Idele.moduleCharacter a) :=
        (div_lt_iff₀ hlog_a).mp (Int.lt_floor_add_one _)
      have hmc_shift : Idele.moduleCharacter (a ^ (-k) * t) =
          (Idele.moduleCharacter a) ^ (-k) * Idele.moduleCharacter t := by
        rw [map_mul, map_zpow]
      have hlog_shift : Real.log (Idele.moduleCharacter (a ^ (-k) * t)) =
          -(k : ℝ) * Real.log (Idele.moduleCharacter a) + Real.log (Idele.moduleCharacter t) := by
        rw [hmc_shift, Real.log_mul (zpow_pos ha_pos (-k)).ne' ht_pos.ne',
          Real.log_zpow, Int.cast_neg]
      refine ⟨?_, ?_⟩
      · rw [← Real.log_le_log_iff zero_lt_one (Idele.moduleCharacter_pos (a ^ (-k) * t)),
          Real.log_one, hlog_shift]
        linarith
      · rw [← Real.log_lt_log_iff (Idele.moduleCharacter_pos (a ^ (-k) * t)) ha_pos, hlog_shift]
        linarith
    have huniv0 : (Idele.classSlice K) Set.univ = 0 := by
      rw [← hcover]
      exact measure_iUnion_null hshift_zero
    exact idele_classSlice_ne_zero K (Measure.measure_univ_eq_zero.mp huniv0)
  exact ⟨hpos, hlt_top, ENNReal.toReal_pos hpos.ne' hlt_top.ne⟩


end TruthMines.Core.NumberTheory.Automorphic.Global
