module

public import TruthMines.NoSlipInviscidLimit.LayerBounds
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Facts on smooth Euler flows

Velocities whose stream function vanishes on the boundary are orthogonal to gradients, and smooth
Euler flows conserve kinetic energy.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace TruthMines.NoSlipInviscidLimit

variable (Ω : SmoothDomain)

theorem integrable_carrier_of_continuous {F : Type*} [NormedAddCommGroup F] {g : Plane → F}
    (hg : Continuous g) : Integrable g (volume.restrict Ω.carrier) :=
  (hg.continuousOn.integrableOn_compact Ω.isCompact_closure).mono_set subset_closure

/-- A velocity whose stream function vanishes on the boundary is orthogonal to gradients. -/
theorem integral_fderiv_rotGrad_carrier {f q : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hzero : ∀ z, Ω.ρ z = 0 → f z = 0) (hq : ContDiff ℝ ∞ q) :
    ∫ x in Ω.carrier, fderiv ℝ q x (rotGrad f x) = 0 := by
  obtain ⟨C, h₀, hC, hh₀, -, hbound⟩ := exists_layer_bounds Ω (f := fun _ => f)
    (hf.comp contDiff_snd) 0
  have hDq : Continuous (fderiv ℝ q) := hq.continuous_fderiv (by simp)
  obtain ⟨D, hD⟩ := Ω.isCompact_closure.exists_bound_of_continuousOn hDq.continuousOn
  have key : ∀ h, 0 < h → h ≤ h₀ →
      |∫ x in Ω.carrier, fderiv ℝ q x (rotGrad f x)| ≤ max D 0 * C * h := by
    intro h hh hle
    have hin : ∫ x in Ω.carrier, fderiv ℝ q x (innerField Ω h f x) = 0 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · exact integral_fderiv_rotGrad ((contDiff_cutoff Ω h).mul hf)
          (hasCompactSupport_cutoff_mul Ω hh f) hq
      · intro x hx
        rw [innerField_eq_zero Ω hh f fun hc => hx (core_subset Ω hh hc), map_zero]
    have hsplit : ∫ x in Ω.carrier, fderiv ℝ q x (rotGrad f x) =
        ∫ x in Ω.carrier, fderiv ℝ q x (wallLayer Ω h f x) := by
      have h1 : ∀ x, fderiv ℝ q x (rotGrad f x) =
          fderiv ℝ q x (innerField Ω h f x) + fderiv ℝ q x (wallLayer Ω h f x) := by
        intro x
        rw [← map_add, innerField_add_wallLayer Ω h hf]
      simp_rw [h1]
      rw [integral_add, hin, zero_add]
      · exact integrable_carrier_of_continuous Ω
          (hDq.clm_apply (contDiff_innerField Ω h hf).continuous)
      · exact integrable_carrier_of_continuous Ω
          (hDq.clm_apply (contDiff_wallLayer Ω h hf).continuous)
    rw [hsplit, ← Real.norm_eq_abs]
    calc ‖∫ x in Ω.carrier, fderiv ℝ q x (wallLayer Ω h f x)‖
        ≤ ∫ x in Ω.carrier, max D 0 * ‖wallLayer Ω h f x‖ := by
          refine norm_integral_le_of_norm_le (integrable_carrier_of_continuous Ω
            (continuous_const.mul (contDiff_wallLayer Ω h hf).continuous.norm)) ?_
          refine ae_restrict_of_forall_mem Ω.measurableSet_carrier fun x hx => ?_
          refine ((fderiv ℝ q x).le_opNorm _).trans ?_
          gcongr
          exact (hD x (subset_closure hx)).trans (le_max_left _ _)
      _ = max D 0 * ∫ x in Ω.carrier, ‖wallLayer Ω h f x‖ := integral_const_mul _ _
      _ ≤ max D 0 * (C * h) := by
          gcongr
          exact (hbound h hh hle 0 (by simp) hzero).1
      _ = max D 0 * C * h := by ring
  have hlim : Tendsto (fun h : ℝ => max D 0 * C * h) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have hle := ge_of_tendsto hlim (by
    filter_upwards [Ioc_mem_nhdsGT hh₀] with h hh using key h hh.1 hh.2)
  exact abs_nonpos_iff.mp hle

/-- Differentiation under the integral sign for smooth time-dependent functions. -/
theorem hasDerivAt_integral_carrier {g : ℝ → Plane → ℝ}
    (hg : ContDiff ℝ ∞ fun z : ℝ × Plane => g z.1 z.2) (t : ℝ) :
    HasDerivAt (fun s => ∫ x in Ω.carrier, g s x)
      (∫ x in Ω.carrier, deriv (fun s => g s x) t) t := by
  have hg' := (contDiff_deriv_param hg).continuous
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := t - 1) (b := t + 1)).prod
    Ω.isCompact_closure |>.exists_bound_of_continuousOn hg'.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C)
    (F' := fun s x => deriv (fun r => g r x) s)
    (Icc_mem_nhds (by linarith : t - 1 < t) (by linarith : t < t + 1)) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun s =>
      (contDiff_slice hg s).continuous.aestronglyMeasurable
  · exact integrable_carrier_of_continuous Ω (contDiff_slice hg t).continuous
  · exact (hg'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem Ω.measurableSet_carrier fun x hx s hs => ?_
    exact hC (s, x) ⟨hs, subset_closure hx⟩
  · exact integrable_const C
  · exact Eventually.of_forall fun x s _ =>
      (((contDiff_time hg x).differentiable (by simp)) s).hasDerivAt

/-- The Bernoulli function `|e|² / 2 + p` tested against the velocity. -/
theorem fderiv_half_norm_sq {e : Plane → Plane} (he : ContDiff ℝ ∞ e) (x y : Plane) :
    fderiv ℝ (fun z => (1 / 2 : ℝ) * ‖e z‖ ^ 2) x y = ⟪e x, fderiv ℝ e x y⟫ := by
  have h1 : HasFDerivAt e (fderiv ℝ e x) x := ((he.differentiable (by simp)) x).hasFDerivAt
  have h2 := (h1.norm_sq.const_mul (1 / 2 : ℝ)).fderiv
  rw [h2]
  simp

/-- Smooth Euler flows conserve kinetic energy. -/
theorem IsEulerFlow.energy_eq {Ω : SmoothDomain} {T : ℝ} {u₀ : Plane → Plane} {ψ p : ℝ → Plane → ℝ}
    (hE : IsEulerFlow Ω T u₀ ψ p) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ x in Ω.carrier, ‖rotGrad (ψ t) x‖ ^ 2 = ∫ x in Ω.carrier, ‖u₀ x‖ ^ 2 := by
  have he := contDiff_rotGrad_param hE.smooth_stream
  have hg : ContDiff ℝ ∞ fun z : ℝ × Plane => ‖rotGrad (ψ z.1) z.2‖ ^ 2 := he.norm_sq ℝ
  have hd : ∀ s ∈ Icc 0 T, ∫ x in Ω.carrier, deriv (fun r => ‖rotGrad (ψ r) x‖ ^ 2) s = 0 := by
    intro s hs
    have hes : ContDiff ℝ ∞ (rotGrad (ψ s)) := contDiff_rotGrad (contDiff_slice hE.smooth_stream s)
    have hps : ContDiff ℝ ∞ (p s) := contDiff_slice hE.smooth_pressure s
    have hq1 : ContDiff ℝ ∞ fun z => (1 / 2 : ℝ) * ‖rotGrad (ψ s) z‖ ^ 2 :=
      contDiff_const.mul (hes.norm_sq ℝ)
    have hq : ContDiff ℝ ∞ fun z => (1 / 2 : ℝ) * ‖rotGrad (ψ s) z‖ ^ 2 + p s z := hq1.add hps
    have h1 : ∀ x ∈ Ω.carrier, deriv (fun r => ‖rotGrad (ψ r) x‖ ^ 2) s =
        -2 * fderiv ℝ (fun z => (1 / 2 : ℝ) * ‖rotGrad (ψ s) z‖ ^ 2 + p s z) x
          (rotGrad (ψ s) x) := by
      intro x hx
      have h2 : HasDerivAt (fun r => rotGrad (ψ r) x) (deriv (fun r => rotGrad (ψ r) x) s) s :=
        (((contDiff_time he x).differentiable (by simp)) s).hasDerivAt
      have h3 := hE.momentum s hs x hx
      have h4 : deriv (fun r => rotGrad (ψ r) x) s =
          -(fderiv ℝ (rotGrad (ψ s)) x (rotGrad (ψ s) x)) - gradient (p s) x := by
        rw [← sub_eq_zero, ← h3]
        abel
      have h5 : fderiv ℝ (fun z => (1 / 2 : ℝ) * ‖rotGrad (ψ s) z‖ ^ 2 + p s z) x =
          fderiv ℝ (fun z => (1 / 2 : ℝ) * ‖rotGrad (ψ s) z‖ ^ 2) x + fderiv ℝ (p s) x :=
        fderiv_add ((hq1.differentiable (by simp)) x) ((hps.differentiable (by simp)) x)
      rw [h2.norm_sq.deriv, h4, h5, add_apply, fderiv_half_norm_sq hes, inner_sub_right,
        inner_neg_right, inner_gradient_right]
      simp
      ring
    rw [setIntegral_congr_fun Ω.measurableSet_carrier h1, integral_const_mul,
      integral_fderiv_rotGrad_carrier Ω (contDiff_slice hE.smooth_stream s) (hE.boundary s hs) hq,
      mul_zero]
  have hconst := constant_of_has_deriv_right_zero (a := 0) (b := T)
    (f := fun s => ∫ x in Ω.carrier, ‖rotGrad (ψ s) x‖ ^ 2)
    (fun s _ => (hasDerivAt_integral_carrier Ω (g := fun s x => ‖rotGrad (ψ s) x‖ ^ 2) hg
      s).continuousAt.continuousWithinAt)
    (fun s hs => by
      have h := hasDerivAt_integral_carrier Ω (g := fun s x => ‖rotGrad (ψ s) x‖ ^ 2) hg s
      rw [hd s ⟨hs.1, hs.2.le⟩] at h
      exact h.hasDerivWithinAt) t ht
  rw [hconst]
  exact setIntegral_congr_fun Ω.measurableSet_carrier fun x hx => by
    simp only [hE.initial x hx]

end TruthMines.NoSlipInviscidLimit
