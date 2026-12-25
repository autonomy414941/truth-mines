/-
Portions adapted from openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
ZeroDensity/FiniteAnalyticZeroFactors.lean and FiniteZeroQuotientDisk.lean.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.LogDerivativeDisk
public import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.AbsMax

/-!
# Local partial fractions by finite analytic zero removal

Remove genuine zeros with their full analytic order on a smaller disc.
The quotient is holomorphic on the larger disc too. Separation of the two boundaries,
the maximum principle and the elementary logarithmic derivative estimate give a bound
uniform in the positions of the zeros, including arbitrarily close or multiple zeros.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex Filter Metric Set
open scoped Topology BigOperators Classical

private noncomputable def finiteZeroPolynomial (f : ℂ → ℂ)
    (S : Finset ℂ) (s : ℂ) : ℂ :=
  ∏ z ∈ S, (s - z) ^ analyticOrderNatAt f z

private theorem finiteZeroPolynomial_analytic (f : ℂ → ℂ)
    (S : Finset ℂ) (s : ℂ) : AnalyticAt ℂ (finiteZeroPolynomial f S) s := by
  exact S.analyticAt_fun_prod fun z _ => (analyticAt_id.sub analyticAt_const).pow _

private theorem finiteZeroPolynomial_ne_zero (f : ℂ → ℂ)
    (S : Finset ℂ) (s : ℂ) (hs : s ∉ S) : finiteZeroPolynomial f S s ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro z hz
  exact pow_ne_zero _ (sub_ne_zero.mpr (fun he => hs (he ▸ hz)))

private theorem finiteZeroPolynomial_insert (f : ℂ → ℂ)
    (S : Finset ℂ) (z s : ℂ) (hz : z ∈ S) :
    finiteZeroPolynomial f S s =
      (s - z) ^ analyticOrderNatAt f z * finiteZeroPolynomial f (S.erase z) s := by
  exact (Finset.mul_prod_erase S _ hz).symm

/-- The quotient by any finite collection of complete zero factors extends
analytically to the whole plane. It is nonzero at each removed zero. -/
private theorem remove_finite_analytic_zeros (f : ℂ → ℂ)
    (hf : ∀ z, AnalyticAt ℂ f z) (horder : ∀ z, analyticOrderAt f z ≠ ⊤) (S : Finset ℂ) :
    ∃ g : ℂ → ℂ, (∀ s, AnalyticAt ℂ g s) ∧
      (∀ s, f s = finiteZeroPolynomial f S s * g s) ∧
      (∀ s ∈ S, g s ≠ 0) := by
  choose R hR hRne heR using fun z =>
    (hf z).analyticOrderAt_ne_top.mp (horder z)
  let g : ℂ → ℂ := fun z => if z ∈ S then
    R z z / finiteZeroPolynomial f (S.erase z) z
    else f z / finiteZeroPolynomial f S z
  have hlocal (z : ℂ) (hz : z ∈ S) :
      g =ᶠ[𝓝 z] fun s => R z s / finiteZeroPolynomial f (S.erase z) s := by
    have hav : ∀ᶠ s in 𝓝 z, s ∉ S.erase z :=
      (S.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [hav, heR z] with s hs he
    by_cases hsz : s = z
    · subst s
      simp only [g, ite_eq_left hz]
    · have hsS : s ∉ S := fun h => hs (Finset.mem_erase.mpr ⟨hsz, h⟩)
      simp only [g, ite_eq_right hsS]
      rw [finiteZeroPolynomial_insert f S z s hz, he]
      simp only [smul_eq_mul]
      exact mul_div_mul_left _ _ (pow_ne_zero _ (sub_ne_zero.mpr hsz))
  have ha : ∀ s, AnalyticAt ℂ g s := by
    intro s
    by_cases hs : s ∈ S
    · exact ((hR s).div (finiteZeroPolynomial_analytic f (S.erase s) s)
        (finiteZeroPolynomial_ne_zero f (S.erase s) s (by simp))).congr
          (hlocal s hs).symm
    · apply ((hf s).div (finiteZeroPolynomial_analytic f S s)
        (finiteZeroPolynomial_ne_zero f S s hs)).congr
      have hav : ∀ᶠ z in 𝓝 s, z ∉ S := S.finite_toSet.isClosed.isOpen_compl.mem_nhds hs
      filter_upwards [hav] with z hz
      simp only [g, ite_eq_right hz, Pi.div_apply]
  refine ⟨g, ha, ?_, ?_⟩
  · intro s
    by_cases hs : s ∈ S
    · rw [(hlocal s hs).self_of_nhds, finiteZeroPolynomial_insert f S s s hs]
      have he := (heR s).self_of_nhds
      simp only [smul_eq_mul] at he
      rw [he]
      field_simp [finiteZeroPolynomial_ne_zero f (S.erase s) s (by simp)]
    · simp only [g, ite_eq_right hs]
      exact (mul_div_cancel₀ _ (finiteZeroPolynomial_ne_zero f S s hs)).symm
  · intro s hs
    simp only [g, ite_eq_left hs]
    exact div_ne_zero (hRne s) (finiteZeroPolynomial_ne_zero f (S.erase s) s (by simp))

private theorem finiteZeroPolynomial_norm_le (f : ℂ → ℂ) (S : Finset ℂ)
    (z : ℂ) (r : ℝ) (_hr : 0 ≤ r) (hS : ∀ w ∈ S, ‖z - w‖ ≤ r) :
    ‖finiteZeroPolynomial f S z‖ ≤ r ^ (∑ w ∈ S, analyticOrderNatAt f w) := by
  simp only [finiteZeroPolynomial, norm_prod, norm_pow]
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
    (fun w hw => pow_le_pow_left₀ (norm_nonneg _) (hS w hw) _)

private theorem finiteZeroPolynomial_norm_ge (f : ℂ → ℂ) (S : Finset ℂ)
    (z : ℂ) (r : ℝ) (hr : 0 ≤ r) (hS : ∀ w ∈ S, r ≤ ‖z - w‖) :
    r ^ (∑ w ∈ S, analyticOrderNatAt f w) ≤ ‖finiteZeroPolynomial f S z‖ := by
  simp only [finiteZeroPolynomial, norm_prod, norm_pow]
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => pow_nonneg hr _)
    (fun w hw => pow_le_pow_left₀ hr (hS w hw) _)


/-- Removal of the actual zeros as a bounded analytic logarithmic-derivative remainder.
The larger ball is available for differentiation of the partial-fraction expansion. -/
theorem exists_logDeriv_disk_remainder {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {c : ℂ} {B : ℝ} (hB : 0 < B) (hc : f c ≠ 0) (S : Finset ℂ)
    (hS : ∀ w, w ∈ S ↔ w ∈ closedBall c (7/4) ∧ f w = 0)
    (houter : ∀ w ∈ sphere c (15/8), ‖f w‖ ≤ Real.exp B * ‖f c‖) :
    ∃ R : ℂ → ℂ, AnalyticOnNhd ℂ R (ball c (7/4)) ∧
      (∀ z, ‖z-c‖ ≤ 3/2 →
        ‖R z‖ ≤ 224 * (B + (∑ w ∈ S, (analyticOrderNatAt f w : ℝ)) * Real.log 14)) ∧
      (∀ z ∈ ball c (7/4), f z ≠ 0 →
        logDeriv f z = R z + ∑ w ∈ S, (analyticOrderNatAt f w : ℂ)/(z-w)) := by
  let n := ∑ w ∈ S, analyticOrderNatAt f w
  let P := finiteZeroPolynomial f S
  have ha : ∀ u, AnalyticAt ℂ f u := hf.analyticAt
  have hfin (w : ℂ) : analyticOrderAt f w ≠ ⊤ :=
    (show AnalyticOnNhd ℂ f univ from fun u _ => ha u).analyticOrderAt_ne_top_of_isPreconnected
      isPreconnected_univ (mem_univ c) (mem_univ w)
      ((ha c).analyticOrderAt_eq_zero.mpr hc ▸ ENat.zero_ne_top)
  obtain ⟨g,hga,hfac,hgS⟩ := remove_finite_analytic_zeros f ha hfin S
  have hnz (u : ℂ) (hu : u ∈ ball c (7/4)) : g u ≠ 0 := by
    by_cases h : u ∈ S
    · exact hgS u h
    · intro hzero
      exact h ((hS u).2 ⟨ball_subset_closedBall hu, by rw [hfac, hzero, mul_zero]⟩)
  have hgc : g c ≠ 0 := hnz c (mem_ball_self (by norm_num))
  have hP : ‖P c‖ ≤ (7/4 : ℝ)^n := by
    apply finiteZeroPolynomial_norm_le f S c _ (by norm_num)
    intro w hw; simpa [← dist_eq_norm, dist_comm] using (hS w).1 hw |>.1
  have hquot : ∀ u ∈ closedBall c (15/8), ‖g u‖ ≤ (Real.exp B * ‖f c‖)/(1/8:ℝ)^n := by
    have hb (u : ℂ) (hu : u ∈ sphere c (15/8)) :
        ‖g u‖ ≤ (Real.exp B * ‖f c‖)/(1/8:ℝ)^n := by
      have hsep : (1/8:ℝ)^n ≤ ‖P u‖ := by
        apply finiteZeroPolynomial_norm_ge f S u _ (by norm_num)
        intro w hw
        have hw' := mem_closedBall_iff_norm.mp ((hS w).1 hw).1
        have hu' := mem_sphere_iff_norm.mp hu
        linarith [norm_sub_le_norm_sub_add_norm_sub u w c]
      have hm := houter u hu
      rw [hfac u,norm_mul] at hm
      apply (le_div_iff₀ (by positivity)).2
      exact (mul_le_mul_of_nonneg_left hsep (norm_nonneg _)).trans (by simpa [P,mul_comm] using hm)
    intro u hu
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball c (15/8))
      isBounded_ball (f := g)
    · exact DiffContOnCl.mk_ball (fun w _ => (hga w).differentiableAt.differentiableWithinAt)
        (fun w _ => (hga w).continuousAt.continuousWithinAt)
    · rwa [frontier_ball c (by norm_num : (15/8:ℝ) ≠ 0)]
    · rwa [closure_ball c (by norm_num : (15/8:ℝ) ≠ 0)]
  have hfc : ‖f c‖ ≤ (7/4:ℝ)^n * ‖g c‖ := by
    rw [hfac c,norm_mul]; exact mul_le_mul_of_nonneg_right hP (norm_nonneg _)
  refine ⟨logDeriv g, ?_, ?_, ?_⟩
  · intro z hz
    exact (hga z).deriv.div (hga z) (hnz z hz)
  · intro z hzr
    have hlog14 : 0 ≤ Real.log 14 := Real.log_nonneg (by norm_num)
    have hbound := norm_logDeriv_le_of_norm_le (f := g) (z := z) (c := c)
      (R := 7/4) (δ := 1/4) (M := B + (n:ℝ)*Real.log 14)
      (by positivity) (by norm_num) (fun w _ => (hga w).differentiableAt.differentiableWithinAt) hnz
      (fun w hw => by
        have h := hquot w (closedBall_subset_closedBall (by norm_num : (7/4:ℝ)≤15/8) (ball_subset_closedBall hw))
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : 0<(14:ℝ))]
        calc _ ≤ _ := h
          _ ≤ (Real.exp B * ((7/4:ℝ)^n * ‖g c‖)) / (1/8:ℝ)^n := by gcongr
          _ = _ := by
            have heq : (14:ℝ)^n * (1/8:ℝ)^n = (7/4:ℝ)^n := by rw [←mul_pow]; norm_num
            apply (div_eq_iff (by positivity)).2
            rw [←heq]; ring)
      (by linarith)
    push_cast [n] at hbound
    exact hbound.trans_eq (by ring)
  · intro z hzball hz
    have hzS : z ∉ S := fun h => hz ((hS z).1 h).2
    have hgz := hnz z hzball
    have hPz := finiteZeroPolynomial_ne_zero f S z hzS
    have hld : logDeriv f z = logDeriv P z + logDeriv g z := by
      have hfg : f = P * g := funext hfac
      rw [hfg, logDeriv_mul z hPz hgz (finiteZeroPolynomial_analytic f S z).differentiableAt
        (hga z).differentiableAt]
    have hterms : logDeriv P z = ∑ w ∈ S, (analyticOrderNatAt f w : ℂ)/(z-w) := by
      change logDeriv (fun u : ℂ => ∏ w ∈ S, (u-w)^(analyticOrderNatAt f w)) z = _
      rw [logDeriv_fun_prod (f := fun (w u : ℂ) => (u-w)^(analyticOrderNatAt f w))
        (fun w hw => pow_ne_zero _ (sub_ne_zero.mpr (by intro eq; apply hzS; simpa [eq] using hw)))
        (fun w _ => by fun_prop)]
      apply Finset.sum_congr rfl; intro w _
      rw [logDeriv_fun_pow (by fun_prop : DifferentiableAt ℂ (fun u : ℂ => u-w) z)]
      simp [logDeriv_apply, div_eq_mul_inv]
    rw [hld,hterms,add_comm]

/-- Disc version of the local partial-fraction lemma, with the actual multiplicities. The radii
are dimensionless constants chosen to leave a fixed margin about the half critical strip. -/
theorem norm_logDeriv_sub_disk_poles {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {c z : ℂ} {B : ℝ} (hB : 0 < B) (hc : f c ≠ 0) (hz : f z ≠ 0)
    (hzr : ‖z-c‖ ≤ 3/2) (S : Finset ℂ)
    (hS : ∀ w, w ∈ S ↔ w ∈ closedBall c (7/4) ∧ f w = 0)
    (houter : ∀ w ∈ sphere c (15/8), ‖f w‖ ≤ Real.exp B * ‖f c‖) :
    ‖logDeriv f z - ∑ w ∈ S, (analyticOrderNatAt f w : ℂ) / (z-w)‖ ≤
      224 * (B + (∑ w ∈ S, (analyticOrderNatAt f w : ℝ)) * Real.log 14) := by
  obtain ⟨R,_,hR,heq⟩ := exists_logDeriv_disk_remainder hf hB hc S hS houter
  rw [heq z (mem_ball_iff_norm.mpr (by linarith)) hz, add_sub_cancel_right]
  exact hR z hzr

end TruthMines.Core.NumberTheory.Analytic
