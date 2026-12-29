/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BeyondEndoscopySymPower.ArchimedeanBounds

/-! # Unit-split trace continuations and pole assembly

The hypotheses of the unit-split analytic continuation come from the
intrinsic Satake inverse and the full-modulus character sums. This file
connects the genuine Dirichlet series to their exact continuation and
then to the normalized Mellin limits.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Results.BeyondEndoscopySymPower

open Complex Filter MeasureTheory Set
open scoped BigOperators Topology ComplexConjugate
noncomputable section

private theorem unitElliptic_divisorIntegral {κ : ℕ} (hκ : 2 ≤ κ) (n : ℕ)
    (hn : 1 ≤ n) :
    ellipticDominantZeroMode κ n =
      (1/(2*(Real.pi : ℂ))) * ∫ t : ℝ, E_unit κ (I*(t : ℂ)) *
        ∑ e ∈ n.divisors, ((n : ℂ) ^ (I*(t : ℂ))) *
          ((e : ℂ) ^ (-2*I*(t : ℂ))) := by
  simpa [splitEllipticDominantZeroMode_const_one] using
    splitEllipticDominantZeroMode_const_eq_vertical_integral hκ (A := 1)
      (by norm_num) n hn

private theorem exists_unitEllipticContinuation (k κ : ℕ) (hk : 1 ≤ k) (hκ : 2 ≤ κ) :
    ∃ F : ℂ → ℂ,
      MeromorphicOn F {s : ℂ | -1 < s.re} ∧
      ∀ s : ℂ, 1 < s.re →
        Summable (fun m : ℕ => ellipticDominantDirichletCoeff k κ (m+1) *
          (((m+1 : ℕ) : ℂ) ^ (-s))) ∧
        Integrable (fun t : ℝ => E_unit κ (I*(t : ℂ)) * symZetaVerticalProd k s t) ∧
        F s = ellipticDominantSeries k κ s ∧
        F s = (1/(2*(Real.pi : ℂ))) *
          ∫ t : ℝ, E_unit κ (I*(t : ℂ)) * symZetaVerticalProd k s t := by
  have hcomp (m : ℝ) (hm : 1 ≤ m) :
      MeromorphicOn (fun s : ℂ => E_unit κ ((s-1)/(m : ℂ)))
        {s : ℂ | -1 < s.re ∧ s.re < (3 : ℝ)/2} :=
    meromorphicOn_E_unit_affine κ hm _
  have hdec : ∃ (C B : ℝ), 0 < C ∧ 0 ≤ B ∧
      ∀ w : ℂ, 0 ≤ w.re → w.re ≤ (5 : ℝ)/2 →
        ‖E_unit κ w‖ ≤ C * ((1 + |w.im|) ^ B) * Real.exp (-(Real.pi/2)*|w.im|) := by
    simpa using exists_E_const_vertical_exp_decay hκ 0
  obtain ⟨F,hF,h⟩ := exists_elliptic_meromorphicContinuation k hk
    (analyticOnNhd_E_unit hκ) hcomp hdec (unitElliptic_divisorIntegral hκ)
  refine ⟨F,hF,fun s hs => ?_⟩
  exact h s hs

private theorem exists_unitHUContinuation (k κ : ℕ) (hk : 1 ≤ k) (hκ : 2 ≤ κ) :
    ∃ (F : ℂ → ℂ) (σ₀ : ℝ), σ₀ < 1 ∧
      MeromorphicOn F {s : ℂ | σ₀ < s.re} ∧
      ∀ s : ℂ, 1 < s.re →
        Summable (fun m : ℕ => (hyperbolicDirichletCoeff k κ (m+1) +
          unipotentDirichletCoeff k (m+1)) * (((m+1 : ℕ) : ℂ) ^ (-s))) ∧
        Integrable (fun t : ℝ => H_hyp κ (I*(t : ℂ)) * symZetaVerticalProd k s t) ∧
        F s = ∑' m : ℕ, (hyperbolicDirichletCoeff k κ (m+1) +
          unipotentDirichletCoeff k (m+1)) * (((m+1 : ℕ) : ℂ) ^ (-s)) ∧
        F s = (1/(2*(Real.pi : ℂ))) *
          ∫ t : ℝ, H_hyp κ (I*(t : ℂ)) * symZetaVerticalProd k s t := by
  obtain ⟨F,σ,hσ,hF,h⟩ := exists_hyperbolic_meromorphicContinuation k κ hk hκ
    (fun n hn => hyperbolic_add_unipotent_eq_vertical_integral hκ n hn)
  refine ⟨F,σ,hσ,hF,fun s hs => ?_⟩
  simpa only [hyperbolic_add_unipotent_dirichletCoeff_eq_shell] using h s hs

private theorem separate_hyperbolic_series (k κ : ℕ) (s : ℂ)
    {F G : ℂ}
    (hF : Summable (fun m : ℕ => (hyperbolicDirichletCoeff k κ (m+1) +
      unipotentDirichletCoeff k (m+1)) * (((m+1 : ℕ) : ℂ) ^ (-s))))
    (hG : Summable (fun m : ℕ => unipotentDirichletCoeff k (m+1) *
      (((m+1 : ℕ) : ℂ) ^ (-s))))
    (heF : F = ∑' m : ℕ, (hyperbolicDirichletCoeff k κ (m+1) +
      unipotentDirichletCoeff k (m+1)) * (((m+1 : ℕ) : ℂ) ^ (-s)))
    (heG : G = unipotentSeries k s) :
    Summable (fun m : ℕ => hyperbolicDirichletCoeff k κ (m+1) *
      (((m+1 : ℕ) : ℂ) ^ (-s))) ∧
      F-G = hyperbolicSeries k κ s := by
  have heq : (fun m : ℕ => (hyperbolicDirichletCoeff k κ (m+1) +
      unipotentDirichletCoeff k (m+1)) * (((m+1 : ℕ) : ℂ) ^ (-s)) -
      unipotentDirichletCoeff k (m+1) * (((m+1 : ℕ) : ℂ) ^ (-s))) =
    fun m : ℕ => hyperbolicDirichletCoeff k κ (m+1) *
      (((m+1 : ℕ) : ℂ) ^ (-s)) := by funext m; ring
  refine ⟨by simpa only [heq] using hF.sub hG,?_⟩
  rw [heF,heG,unipotentSeries,hyperbolicSeries,← hF.tsum_sub hG,heq]

private theorem unitEvenKernel_eq_symmetrized (κ : ℕ) (t : ℝ) :
    (unitEvenKernel κ t : ℂ) =
      ((E_unit κ (I*(t : ℂ)) + H_hyp κ (I*(t : ℂ))) +
       (E_unit κ (I*((-t : ℝ) : ℂ)) + H_hyp κ (I*((-t : ℝ) : ℂ)))) / 2 := by
  have hc : I*((-t : ℝ) : ℂ) = conj (I*(t : ℂ)) := by
    simp [Complex.conj_I, map_mul]
  rw [H_hyp_imaginary, H_hyp_imaginary, hc, E_unit_conj]
  unfold unitEvenKernel
  apply Complex.ext <;> simp [Complex.div_re, Complex.div_im, Complex.normSq_apply, pow_two] <;> ring

private theorem analytic_patch_of_vanishing_simple {F : ℂ → ℂ}
    (hF : MeromorphicAt F 1)
    (hlim : Tendsto (fun z : ℂ => (z-1)*F z) (𝓝[≠] 1) (𝓝 0)) :
    ∃ c : ℂ, AnalyticAt ℂ (Function.update F 1 c) 1 := by
  have hA : MeromorphicAt (fun z : ℂ => z-1) 1 := by fun_prop
  have h := (tendsto_zero_iff_meromorphicOrderAt_pos (hA.mul hF)).mp hlim
  rw [meromorphicOrderAt_mul hA hF, meromorphicOrderAt_id_sub_const] at h
  have ho : 0 ≤ meromorphicOrderAt F 1 := by
    by_cases ht : meromorphicOrderAt F 1 = ⊤
    · rw [ht]
      exact le_top
    · rw [← WithTop.coe_untop₀_of_ne_top ht] at h ⊢
      have h' : (0 : ℤ) < 1+(meromorphicOrderAt F 1).untop₀ := by exact_mod_cast h
      exact_mod_cast (show 0 ≤ (meromorphicOrderAt F 1).untop₀ by omega)
  obtain ⟨c,hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hF ho
  refine ⟨c,(meromorphicAt_update_point F 1 c 1 hF).analyticAt ?_⟩
  rw [continuousAt_iff_punctured_nhds,Function.update_self]
  apply hc.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (Function.update_of_ne hz c F).symm

private theorem E_unit_line_continuous {κ : ℕ} (hκ : 2 ≤ κ) :
    Continuous (fun t : ℝ => E_unit κ (I*(t : ℂ))) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  exact (analyticOnNhd_E_unit hκ _ (mem_mellinZeroFreeOpen_of_nonneg_re
    (show 0 ≤ (I*(t : ℂ)).re by simp))).continuousAt.comp (g := E_unit κ) (f := fun t : ℝ => I*(t : ℂ))
      (by fun_prop : ContinuousAt (fun t : ℝ => I*(t : ℂ)) t)

private theorem H_hyp_line_continuous {κ : ℕ} (hκ : 2 ≤ κ) :
    Continuous (fun t : ℝ => H_hyp κ (I*(t : ℂ))) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  exact (analyticOnNhd_H_hyp_strip hκ _ (by constructor <;> simp <;> norm_num :
    I*(t : ℂ) ∈ {w : ℂ | -1 < w.re ∧ w.re < (5 : ℝ)/4})).continuousAt.comp (g := H_hyp κ) (f := fun t : ℝ => I*(t : ℂ))
      (by fun_prop : ContinuousAt (fun t : ℝ => I*(t : ℂ)) t)

private theorem H_hyp_line_bound {κ : ℕ} (hκ : 2 ≤ κ) (t : ℝ) :
    ‖H_hyp κ (I*(t : ℂ))‖ ≤ 4*((κ : ℝ)+1)/(1+t^2) := by
  simpa using norm_H_hyp_strip_le hκ (w := I*(t : ℂ)) (by simp) (by simp)

private theorem id_scaled_limit {F : ℂ → ℂ} (hF : ContinuousAt F 1)
    {m : ℕ} (hm : 0 < m) :
    Tendsto (fun ε : ℝ => (ε : ℂ)^m * F (1+(ε : ℂ))) (𝓝[>] 0) (𝓝 0) := by
  have hp : Tendsto (fun ε : ℝ => (ε : ℂ)^m) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_pow hm.ne'] using
      ((show Continuous (fun ε : ℝ => (ε : ℂ)^m) by fun_prop).continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds
  have hf : Tendsto (fun ε : ℝ => F (1+(ε : ℂ))) (𝓝[>] 0) (𝓝 (F 1)) :=
    hF.tendsto.comp (tendsto_one_add_ofReal_nhdsNE.mono_right nhdsWithin_le_nhds)
  simpa using hp.mul hf

/-- Assemble all of the unit-split series once the actual degree-two
residue integral is known to be negative. This is an internal assembly
lemma: its hypothesis is not part of the public target. -/
theorem unitPoleDichotomy_of_square_residue_neg
    (hsquare : ∀ κ : ℕ, 2 ≤ κ →
      (∫ t : ℝ, unitEvenKernel κ t *
        ‖riemannZeta (1+I*((2*t : ℝ) : ℂ))‖^2) < 0) :
    Claim.symPower_beyondEndoscopy_pole_dichotomy := by
  intro k κ hk hκ
  refine ⟨summable_ellipticDominantSummand κ,?_⟩
  obtain ⟨E,hEmero,hEdata⟩ := exists_unitEllipticContinuation k κ hk hκ
  obtain ⟨H,σ,hσ,hHmero,hHdata⟩ := exists_unitHUContinuation k κ hk hκ
  obtain ⟨U,hUmero,hUodd,hUeven,hUdata⟩ := exists_unipotentContinuation k hk
  let J := identitySeries k κ
  obtain ⟨hJanalytic,hJsum⟩ := analyticOnNhd_identitySeries k κ hk
  have hJ1 : AnalyticAt ℂ J 1 := hJanalytic 1 (by norm_num)
  have hE1 := hEmero 1 (by norm_num)
  have hH1 := hHmero 1 (by simpa using hσ)
  let a : ℝ := (κ : ℝ)-1/2
  have ha : 0<a := by
    have h : (2 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
    dsimp [a]; linarith
  let L : ℝ := a⁻¹ * leadingPoleIntegral k
  have hL : 0<L := mul_pos (inv_pos.mpr ha) (leadingPoleIntegral_pos hk)
  obtain ⟨CE,hCE,hEbound⟩ := exists_E_unit_imaginary_decay hκ
  have hElim := tendsto_verticalMellin_leading hk (E_unit_line_continuous hκ) hCE hEbound
  have hHlim := tendsto_verticalMellin_leading hk (H_hyp_line_continuous hκ)
    (C := 4*((κ : ℝ)+1)) (by positivity) (H_hyp_line_bound hκ)
  have hEzero : E_unit κ (I*((0 : ℝ) : ℂ)) = ((a⁻¹ : ℝ) : ℂ) := by
    rw [ofReal_zero,mul_zero,E_unit_zero hκ]
    exact (Complex.ofReal_inv a).symm
  have hHzero : H_hyp κ (I*((0 : ℝ) : ℂ)) = -(a⁻¹ : ℂ) := by
    rw [H_hyp_imaginary]
    have ht (a : ℝ) (ha : 0<a) : a/(a^2+(0:ℝ)^2) = a⁻¹ := by field_simp; ring
    rw [ht a ha, Complex.ofReal_inv]
  rw [hEzero] at hElim
  rw [hHzero] at hHlim
  have hElim' : Tendsto (fun ε : ℝ => (ε : ℂ)^k * E (1+(ε : ℂ)))
      (𝓝[>] 0) (𝓝 (L : ℂ)) := by
    have htarget : ((a⁻¹ : ℝ) : ℂ) * (leadingPoleIntegral k : ℂ) = (L : ℂ) := by
      dsimp [L]; push_cast; rfl
    rw [htarget] at hElim
    apply hElim.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [(hEdata (1+(ε : ℂ)) (by simp; exact hε)).2.2.2]
  have hHlim' : Tendsto (fun ε : ℝ => (ε : ℂ)^k * H (1+(ε : ℂ)))
      (𝓝[>] 0) (𝓝 (-(L : ℂ))) := by
    have htarget : -(a⁻¹ : ℂ) * (leadingPoleIntegral k : ℂ) = -(L : ℂ) := by
      dsimp [L]; push_cast; ring
    rw [htarget] at hHlim
    apply hHlim.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [(hHdata (1+(ε : ℂ)) (by simp; exact hε)).2.2.2]
  obtain ⟨hEord,hEfull⟩ := meromorphicOrderAt_and_tendsto_of_real_right_limit hE1
    (ofReal_ne_zero.mpr hL.ne') hElim'
  obtain ⟨hHord,hHfull⟩ := meromorphicOrderAt_and_tendsto_of_real_right_limit hH1
    (neg_ne_zero.mpr (ofReal_ne_zero.mpr hL.ne')) hHlim'
  let T : ℂ → ℂ := fun s => E s + H s + J s
  have hTmero : MeromorphicAt T 1 := (hE1.add hH1).add hJ1.meromorphicAt
  have hT_integral (s : ℂ) (hs : 1 < s.re) :
      E s + H s = (1/(2*(Real.pi : ℂ))) *
        ∫ t : ℝ, (unitEvenKernel κ t : ℂ) * symZetaVerticalProd k s t := by
    obtain ⟨_,he_int,_,he⟩ := hEdata s hs
    obtain ⟨_,hh_int,_,hh⟩ := hHdata s hs
    have hfun : (fun t : ℝ => E_unit κ (I*(t : ℂ))*symZetaVerticalProd k s t +
        H_hyp κ (I*(t : ℂ))*symZetaVerticalProd k s t) =
      fun t : ℝ => (E_unit κ (I*(t : ℂ))+H_hyp κ (I*(t : ℂ))) *
        symZetaVerticalProd k s t := by funext t; ring
    have hint : Integrable (fun t : ℝ => (E_unit κ (I*(t : ℂ))+
        H_hyp κ (I*(t : ℂ))) * symZetaVerticalProd k s t) := by
      rw [← hfun]
      exact he_int.add hh_int
    rw [he,hh,← mul_add,← integral_add he_int hh_int,hfun,
      integral_even_part_symZetaVerticalProd k s _ hint]
    congr 1
    apply integral_congr_ae
    refine Eventually.of_forall (fun t => ?_)
    dsimp only
    rw [unitEvenKernel_eq_symmetrized]
  have h1patch : k=1 → ∃ v : ℂ, AnalyticAt ℂ (Function.update T 1 v) 1 := by
    intro hk1
    apply analytic_patch_of_vanishing_simple hTmero
    have hJlim : Tendsto (fun z : ℂ => (z-1)*J z) (𝓝[≠] 1) (𝓝 0) := by
      have hzero : Tendsto (fun z : ℂ => z-1) (𝓝[≠] 1) (𝓝 0) := by
        simpa using ((show Continuous (fun z : ℂ => z-1) by fun_prop).continuousAt
          (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
      simpa using hzero.mul (hJ1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have hlead := (hEfull.add hHfull).add hJlim
    simp only [hk1,pow_one,add_neg_cancel,zero_add] at hlead
    convert hlead using 1
    funext z
    dsimp [T]
    ring
  let v : ℂ := if hk1 : k=1 then Classical.choose (h1patch hk1) else T 1
  let F_ell := Function.update E 1 (v-H 1-J 1)
  let F_hyp : ℂ → ℂ := fun z => H z-U z
  have hsplit (s : ℂ) : F_hyp s + U s = H s := by dsimp [F_hyp]; ring
  have hpatch_eq : (fun z => F_ell z + F_hyp z + U z + J z) =
      Function.update T 1 v := by
    funext z
    by_cases hz : z=1
    · subst z
      simp [F_ell,T,hsplit]
      ring
    · rw [show F_ell z = E z by dsimp [F_ell]; rw [Function.update_of_ne hz],
        Function.update_of_ne hz]
      dsimp [F_hyp,T]
      ring
  have hpatch_event : Function.update T 1 v =ᶠ[𝓝[≠] (1 : ℂ)] T := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact Function.update_of_ne hz v T
  have hFell_event : F_ell =ᶠ[𝓝[≠] (1 : ℂ)] E := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact Function.update_of_ne hz _ _
  refine ⟨F_ell,F_hyp,U,J,max σ (1/2),max_lt hσ (by norm_num),?_,
    hJanalytic,hUmero,hUodd,hUeven,?_, meromorphicOn_update_point 1 _ hEmero,?_,?_,?_,?_,?_,?_⟩
  · intro s hs
    obtain ⟨hesum,_,he,_⟩ := hEdata s hs
    obtain ⟨hhsum,_,hh,_⟩ := hHdata s hs
    obtain ⟨husum,hu⟩ := hUdata s hs
    obtain ⟨hhsum',hh'⟩ := separate_hyperbolic_series k κ s hhsum husum hh hu
    exact ⟨hesum,hhsum',husum,hJsum s (by linarith),by
      change Function.update E 1 _ s = _
      rw [update_one_apply_of_one_lt_re E _ s hs,he],
      hh',hu,rfl⟩
  · intro s hs
    exact (hHmero s ((le_max_left σ (1/2)).trans_lt hs)).sub
      (hUmero s ((le_max_right σ (1/2)).trans_lt hs))
  · rwa [meromorphicOrderAt_congr hFell_event]
  · simpa only [hsplit] using hHord
  · refine ⟨L,hL,?_,?_⟩
    · apply hEfull.congr'
      filter_upwards [hFell_event] with z hz
      rw [hz]
    · simpa only [hsplit] using hHfull
  · intro hk1
    rw [hpatch_eq]
    simpa [v,hk1] using Classical.choose_spec (h1patch hk1)
  · intro hk2
    subst k
    obtain ⟨Cnear,hCnear,hnear⟩ := exists_unitEvenKernel_global_bound hκ
    obtain ⟨Cfar,hCfar,hfar⟩ := exists_unitEvenKernel_far_bound hκ
    let C := max Cnear Cfar
    have hC : 0<C := hCnear.trans_le (le_max_left _ _)
    have hnear' (t : ℝ) : |unitEvenKernel κ t| ≤ C*t^2 := by
      have h := hnear t
      calc |unitEvenKernel κ t| ≤ Cnear*t^2/(1+t^4) := h
        _ ≤ Cnear*t^2 := div_le_self (by positivity) (by nlinarith [sq_nonneg (t^2)])
        _ ≤ C*t^2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have hfar' (t : ℝ) : |unitEvenKernel κ t| ≤ C/(1+t^2) :=
      (hfar t).trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
    obtain ⟨_,hlim⟩ := tendsto_verticalMellin_subleading_two
      (continuous_unitEvenKernel hκ) hC hnear' hfar'
    let R : ℝ := (1/(2*Real.pi)) * ∫ t : ℝ, unitEvenKernel κ t *
      ‖riemannZeta (1+I*((2*t : ℝ) : ℂ))‖^2
    have hR : R<0 := mul_neg_of_pos_of_neg (by positivity) (hsquare κ hκ)
    have hlimT : Tendsto (fun ε : ℝ => (ε : ℂ)^1*T (1+(ε : ℂ)))
        (𝓝[>] 0) (𝓝 (R : ℂ)) := by
      have h := hlim.add (id_scaled_limit hJ1.continuousAt (by norm_num : 0<1))
      simp only [pow_one,add_zero] at h
      apply h.congr'
      filter_upwards [self_mem_nhdsWithin] with ε hε
      simp only [T,pow_one]
      rw [hT_integral _ (by simp; exact hε)]
      ring
    obtain ⟨ho,hl⟩ := meromorphicOrderAt_and_tendsto_of_real_right_limit hTmero
      (ofReal_ne_zero.mpr hR.ne) hlimT
    rw [hpatch_eq]
    refine ⟨by simpa [meromorphicOrderAt_congr hpatch_event] using ho,⟨R,hR,?_⟩⟩
    apply (show Tendsto (fun z : ℂ => (z-1)*T z) (𝓝[≠] 1) (𝓝 (R : ℂ)) by simpa using hl).congr'
    filter_upwards [hpatch_event] with z hz
    rw [← hz, ← congrFun hpatch_eq z]
  · intro hk3
    obtain ⟨c,hc,hcurv⟩ := unitEvenKernel_quadratic hκ
    obtain ⟨C,hC,hglobal⟩ := exists_unitEvenKernel_global_bound hκ
    have hlim := tendsto_verticalMellin_subleading_ge_three hk3 (continuous_unitEvenKernel hκ)
      hcurv hC hglobal
    let R := c*subleadingPoleIntegral k
    have hR : R<0 := mul_neg_of_pos_of_neg hc (subleadingPoleIntegral_neg hk3)
    have hlimT : Tendsto (fun ε : ℝ => (ε : ℂ)^(k-2)*T (1+(ε : ℂ)))
        (𝓝[>] 0) (𝓝 (R : ℂ)) := by
      have h := hlim.add (id_scaled_limit hJ1.continuousAt (show 0<k-2 by omega))
      simp only [add_zero] at h
      apply h.congr'
      filter_upwards [self_mem_nhdsWithin] with ε hε
      dsimp [T]
      rw [hT_integral _ (by simp; exact hε)]
      ring
    obtain ⟨ho,hl⟩ := meromorphicOrderAt_and_tendsto_of_real_right_limit hTmero
      (ofReal_ne_zero.mpr hR.ne) hlimT
    rw [hpatch_eq]
    refine ⟨by simpa [meromorphicOrderAt_congr hpatch_event] using ho,⟨R,hR,?_⟩⟩
    apply hl.congr'
    filter_upwards [hpatch_event] with z hz
    rw [← hz, ← congrFun hpatch_eq z]

end

end TruthMines.Results.BeyondEndoscopySymPower
