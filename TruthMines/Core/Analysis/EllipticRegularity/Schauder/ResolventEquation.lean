/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.ResolventHolder
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The equation solved by the Euclidean heat resolvent

Taking the native Hessian trace under the resolvent integral gives the
spatial Laplacian. The time fundamental theorem, with the actual
approximate-identity limit at zero and exponential decay at infinity,
then proves the resolvent equation.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory Set InnerProductSpace
open scoped NNReal Topology Laplacian

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Hessian trace as the true continuous linear contraction with the
canonical metric, expressed in a standard orthonormal basis. -/
def laplaceTraceCLM : (E [×(2:ℕ)]→L[ℝ] F) →L[ℝ] F :=
  ∑ i : Fin (Module.finrank ℝ E), ContinuousMultilinearMap.apply ℝ
    (fun _ : Fin 2 => E) F ![(stdOrthonormalBasis ℝ E) i, (stdOrthonormalBasis ℝ E) i]

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
theorem laplacian_eq_traceCLM (f : E → F) (x : E) :
    (Δ f) x = laplaceTraceCLM (iteratedFDeriv ℝ 2 f x) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (stdOrthonormalBasis ℝ E)]
  simp only [laplaceTraceCLM, sum_apply, ContinuousMultilinearMap.apply_apply]

private theorem heatConvolve_tendsto_zero_time {f : E → F} (hf : Continuous f)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ y, ‖f y‖ ≤ M)
    {H α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hH : HolderWith H α f) (x : E) :
    Tendsto (fun t => heatConvolve t f x) (𝓝[Ioi 0] 0) (𝓝 (f x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hα : 0 < (α:ℝ)/2 := by
    have ha : (0:ℝ)<α := by exact_mod_cast hα₀
    linarith
  have hlim : Tendsto (fun t : ℝ => t^((α:ℝ)/2)) (𝓝[Ioi 0] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 ((α:ℝ)/2) (Or.inr hα.le)).tendsto
    simpa only [Real.zero_rpow hα.ne'] using h.mono_left nhdsWithin_le_nhds
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa using hlim.const_mul ((H:ℝ)*heatMoment E 0 α))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact norm_heatConvolve_sub_le ht hf hM hb hα₁ hH x

omit [CompleteSpace F] in
private theorem weightedHeat_tendsto_atTop {lam : ℝ} (hlam : 0 < lam) {f : E → F}
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ y, ‖f y‖ ≤ M) (x : E) :
    Tendsto (fun t : ℝ => Real.exp (-lam*t) • heatConvolve t f x) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim := Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam))
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa using hlim.mul_const M)
  filter_upwards [Ioi_mem_atTop (0:ℝ)] with t ht
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [neg_mul]
  exact mul_le_mul_of_nonneg_left (norm_heatConvolve_le ht hM hb x) (Real.exp_pos _).le

theorem heatResolvent_integrable {lam : ℝ} (hlam : 0 < lam) {f : E → F}
    (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ y, ‖f y‖ ≤ M) (x : E) :
    IntegrableOn (fun t : ℝ => Real.exp (-lam*t) • heatConvolve t f x) (Ioi 0) := by
  have hc : ContinuousOn (fun t : ℝ => heatConvolve t f x) (Ioi 0) :=
    fun t ht => (heatConvolve_hasDerivAt_time ht hf hM hb x).continuousAt.continuousWithinAt
  apply ((timeMoment_integrable hlam (q := 0) (by norm_num)).mul_const M).mono'
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul hc).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change ‖Real.exp (-lam*t) • heatConvolve t f x‖ ≤ Real.exp (-lam*t)*t^(0:ℝ)*M
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_zero, mul_one]
  exact mul_le_mul_of_nonneg_left (norm_heatConvolve_le ht hM hb x) (Real.exp_pos _).le

private theorem heatResolvent_laplacian_integrable {lam : ℝ} (hlam : 0 < lam) {f : E → F}
    (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ y, ‖f y‖ ≤ M)
    {H α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hH : HolderWith H α f) (x : E) :
    IntegrableOn (fun t : ℝ => Real.exp (-lam*t) • (Δ (heatConvolve t f)) x) (Ioi 0) := by
  have hi := (laplaceTraceCLM (E := E) (F := F)).integrable_comp
    (resolventJet_integrable hlam hf hM hb hα₀ hα₁ hH 2 le_rfl x)
  apply Integrable.congr hi
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change laplaceTraceCLM (Real.exp (-lam*t) • heatJet t 2 f x) = Real.exp (-lam*t) • (Δ (heatConvolve t f)) x
  rw [map_smul, laplacian_eq_traceCLM, iteratedFDeriv_heatConvolve ht hf hM hb]

theorem laplacian_heatResolvent {lam : ℝ} (hlam : 0 < lam) {f : E → F}
    (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ y, ‖f y‖ ≤ M)
    {H α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hH : HolderWith H α f) (x : E) :
    (Δ (heatResolvent lam f)) x =
      ∫ t : ℝ in Ioi 0, Real.exp (-lam*t) • (Δ (heatConvolve t f)) x := by
  rw [laplacian_eq_traceCLM, iteratedFDeriv_heatResolvent hlam hf hM hb hα₀ hα₁ hH 2 le_rfl]
  unfold resolventJet
  rw [← laplaceTraceCLM.integral_comp_comm
    (resolventJet_integrable hlam hf hM hb hα₀ hα₁ hH 2 le_rfl x)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change laplaceTraceCLM (Real.exp (-lam*t) • heatJet t 2 f x) = Real.exp (-lam*t) • (Δ (heatConvolve t f)) x
  rw [map_smul, laplacian_eq_traceCLM, iteratedFDeriv_heatConvolve ht hf hM hb]

/-- The actual right-inverse equation (lam−Δ)Rlam f=f, on positive classical
Hölder exponents. -/
theorem heatResolvent_eq {lam : ℝ} (hlam : 0 < lam) {f : E → F}
    (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ y, ‖f y‖ ≤ M)
    {H α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hH : HolderWith H α f) (x : E) :
    lam • heatResolvent lam f x - (Δ (heatResolvent lam f)) x = f x := by
  let P : ℝ → F := fun t => if 0<t then Real.exp (-lam*t) • heatConvolve t f x else f x
  let Q : ℝ → F := fun t =>
    Real.exp (-lam*t) • ((Δ (heatConvolve t f)) x-lam • heatConvolve t f x)
  have hP0 : P 0 = f x := by simp [P]
  have hc : ContinuousWithinAt P (Ici 0) 0 := by
    have hh : Tendsto (fun t : ℝ => Real.exp (-lam*t) • heatConvolve t f x) (𝓝[Ioi 0] 0)
        (𝓝 (f x)) := by
      have hc0 : ContinuousAt (fun t : ℝ => Real.exp (-lam*t)) 0 := by fun_prop
      have hc1 : Tendsto (fun t : ℝ => Real.exp (-lam*t)) (𝓝[Ioi 0] 0) (𝓝 1) := by
        simpa only [mul_zero, Real.exp_zero] using hc0.tendsto.mono_left nhdsWithin_le_nhds
      simpa only [one_smul] using hc1.smul (heatConvolve_tendsto_zero_time hf hM hb hα₀ hα₁ hH x)
    have h' : ContinuousWithinAt P (Ioi 0) 0 := by
      rw [ContinuousWithinAt, hP0]
      exact hh.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; simp only [P, ite_eq_left (show 0 < t from ht)])
    convert h'.insert using 1
    ext z
    simp [le_iff_eq_or_lt]
  have hd : ∀ t ∈ Ioi 0, HasDerivAt P (Q t) t := by
    intro t ht
    have hE : HasDerivAt (fun s : ℝ => Real.exp (-lam*s)) (-lam*Real.exp (-lam*t)) t := by
      have hlin : HasDerivAt (fun s : ℝ => -lam*s) (-lam) t := by
        simpa using (hasDerivAt_id t).const_mul (-lam)
      convert hlin.exp using 1; ring
    have h := hE.smul (heatConvolve_hasDerivAt_time ht hf hM hb x)
    have h' : HasDerivAt (fun t => Real.exp (-lam*t) • heatConvolve t f x) (Q t) t := by
      convert h using 1
      simp only [Q, smul_sub, mul_smul, neg_smul]
      module
    apply h'.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with s hs
    simp only [P, ite_eq_left (show 0 < s from hs)]
  have hI := heatResolvent_integrable hlam hf hM hb x
  have hJ := heatResolvent_laplacian_integrable hlam hf hM hb hα₀ hα₁ hH x
  have hQ : IntegrableOn Q (Ioi 0) := by
    have h' := hJ.sub (Integrable.smul lam hI)
    apply Integrable.congr h'
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change Real.exp (-lam*t) • (Δ (heatConvolve t f)) x - lam • (Real.exp (-lam*t) • heatConvolve t f x) =
      Real.exp (-lam*t) • ((Δ (heatConvolve t f)) x - lam • heatConvolve t f x)
    rw [smul_sub, smul_comm lam (Real.exp (-lam*t))]
  have htop : Tendsto P atTop (𝓝 0) := by
    apply (weightedHeat_tendsto_atTop hlam hM hb x).congr'
    filter_upwards [Ioi_mem_atTop (0:ℝ)] with t ht
    simp only [P, ite_eq_left (show 0 < t from ht)]
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hc hd hQ htop
  rw [hP0, zero_sub] at h
  have hei : (∫ t : ℝ in Ioi 0, Q t) =
    (Δ (heatResolvent lam f)) x - lam • heatResolvent lam f x := by
    rw [laplacian_heatResolvent hlam hf hM hb hα₀ hα₁ hH]
    unfold heatResolvent
    calc
      _ = ∫ t : ℝ in Ioi 0, Real.exp (-lam*t) • (Δ (heatConvolve t f)) x - lam • (Real.exp (-lam*t) • heatConvolve t f x) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        dsimp [Q]
        rw [smul_sub, smul_comm lam (Real.exp (-lam*t))]
      _ = _ := by
        have hk : IntegrableOn (fun t : ℝ => lam • (Real.exp (-lam*t) • heatConvolve t f x)) (Ioi 0) :=
          Integrable.smul lam hI
        rw [integral_sub hJ hk, integral_smul]
  rw [hei] at h
  calc
    _ = -((Δ (heatResolvent lam f)) x - lam • heatResolvent lam f x) := (neg_sub _ _).symm
    _ = f x := by rw [h, neg_neg]

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
