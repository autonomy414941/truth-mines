/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.EllipticRegularity.Frequency.ConductivityFrequency

/-! # Positivity and differential bounds of the conductivity frequency

No nonvanishing condition is imposed at the center. If the sphere height
vanishes at a positive radius, Green's identity implies that the solution
is constant on the enclosed ball. Where the solution is not locally zero,
the true frequency is therefore defined on the whole punctured interval.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal ContDiff
namespace TruthMines.Core.Analysis.EllipticRegularity.Frequency

open TruthMines.Core.Analysis.EllipticRegularity
variable {n : ℕ}

private theorem sphereInt {f : UnitSphere n → ℝ} (hf : Continuous f) :
    Integrable f (surfaceMeasure n) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem ballInt {f : E n → ℝ} (hf : Continuous f) (r : ℝ) :
    IntegrableOn f (ball (0:E n) r) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

private theorem scaled_continuous {u : E n → ℝ} (hu : Continuous u) (r : ℝ) :
    Continuous (fun w : UnitSphere n => u (r • (w:E n))) :=
  hu.comp (continuous_const.smul continuous_subtype_val)

private theorem nd_continuous {u : E n → ℝ} (hu : ContDiff ℝ ∞ u) (r : ℝ) :
    Continuous (normalDerivative u r) :=
  ((hu.continuous_fderiv (by simp)).comp (continuous_const.smul continuous_subtype_val)).clm_apply
    continuous_subtype_val

theorem gradSq_nonneg (u : E n → ℝ) (x : E n) : 0 ≤ gradSq u x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem fderiv_eq_zero_of_gradSq_eq_zero {u : E n → ℝ} {x : E n}
    (h : gradSq u x = 0) : fderiv ℝ u x = 0 := by
  have hz : ∀ i : Fin n, partialDeriv i u x = 0 := by
    intro i
    have hle := Finset.single_le_sum (f:=fun j : Fin n => (partialDeriv j u x)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    change (partialDeriv i u x)^2 ≤ gradSq u x at hle
    rw [h] at hle
    nlinarith
  ext v
  rw [directional_eq_sum]
  simp [hz]

theorem conductivityEnergy_nonneg {a u : E n → ℝ} {r : ℝ}
    (hpos : ∀ x ∈ ball (0:E n) r, 0 ≤ a x) :
    0 ≤ conductivityEnergy a u r :=
  setIntegral_nonneg measurableSet_ball fun x hx => mul_nonneg (hpos x hx) (gradSq_nonneg u x)

/-- Zero Dirichlet integral implies constancy on the actual Euclidean ball. -/
theorem constant_on_ball_of_zero_energy {a u : E n → ℝ} (ha : ContDiff ℝ ∞ a)
    (hu : ContDiff ℝ ∞ u) {r : ℝ} (hr : 0 < r) (hpos : ∀ x ∈ ball (0:E n) r, 0 < a x)
    (hE : conductivityEnergy a u r = 0) : ∀ x ∈ ball (0:E n) r, u x = u 0 := by
  let F := fun x => a x * gradSq u x
  have hc : Continuous F := ha.continuous.mul (gradSq_smooth hu).continuous
  have hb : ∀ᵐ x ∂(volume.restrict (ball (0:E n) r)), 0 ≤ F x :=
    (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun x hx =>
      mul_nonneg (hpos x hx).le (gradSq_nonneg u x))
  have hz : F =ᵐ[volume.restrict (ball (0:E n) r)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hb (ballInt hc r)).mp hE
  have heq : EqOn F 0 (ball (0:E n) r) :=
    eqOn_open_of_ae_eq hz isOpen_ball hc.continuousOn continuous_const.continuousOn
  intro x hx
  apply (convex_ball (0:E n) r).is_const_of_fderivWithin_eq_zero
    (hu.differentiable (by simp)).differentiableOn _ hx (mem_ball_self hr)
  intro y hy
  have h := heq hy
  change a y * gradSq u y = 0 at h
  rw [fderivWithin_of_isOpen isOpen_ball hy]
  exact fderiv_eq_zero_of_gradSq_eq_zero ((mul_eq_zero.mp h).resolve_left (hpos y hy).ne')

/-- If the true height vanishes, the sphere trace vanishes pointwise,
and Green's identity gives zero energy in the enclosed ball. -/
theorem constant_on_ball_of_zero_height (hn : 0 < n) {a u : E n → ℝ}
    (ha : ContDiff ℝ ∞ a) (hu : ContDiff ℝ ∞ u) {r : ℝ} (hr : 0 < r)
    (hpos : ∀ x ∈ closedBall (0:E n) r, 0 < a x)
    (hpde : ∀ x ∈ ball (0:E n) r, conductivityDiv a u x = 0)
    (hH : conductivityHeight a u r = 0) :
    ∀ x ∈ ball (0:E n) r, u x = u 0 := by
  let F (w : UnitSphere n) := a (r • (w:E n)) * u (r • (w:E n))^2
  have hc : Continuous F := (scaled_continuous ha.continuous r).mul ((scaled_continuous hu.continuous r).pow 2)
  have hp (w : UnitSphere n) : 0 < a (r • (w:E n)) :=
    hpos _ (smul_unitSphere_mem_closedBall w hr.le le_rfl)
  have hz : F =ᵐ[surfaceMeasure n] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun w => mul_nonneg (hp w).le (sq_nonneg _))
      (sphereInt hc)).mp hH
  have hF : F = 0 := (hc.ae_eq_iff_eq (surfaceMeasure n) continuous_const).mp hz
  have hv (w : UnitSphere n) : u (r • (w:E n)) = 0 := by
    have hw : F w = 0 := congrFun hF w
    have hsq := (mul_eq_zero.mp hw).resolve_left (hp w).ne'
    nlinarith
  have hB : conductivityFlux a u r = 0 := by
    simp [conductivityFlux,hv]
  have hE := conductivityEnergy_eq_flux hn ha hu hr hpde
  rw [hB,mul_zero] at hE
  exact constant_on_ball_of_zero_energy ha hu hr (fun x hx => hpos x (ball_subset_closedBall hx)) hE

/-- Actual frequency derivative in the punctured interval. In particular
the coefficient-error constant is supplied by positivity and C¹ regularity,
not assumed as an independent frequency condition. -/
theorem conductivity_frequency_monotone (hn : 2 ≤ n) {a u : E n → ℝ}
    (ha : ContDiff ℝ ∞ a) (hu : ContDiff ℝ ∞ u) {R : ℝ} (hR : 0 < R)
    (hpos : ∀ x ∈ closedBall (0:E n) R, 0 < a x)
    (hpde : ∀ x ∈ ball (0:E n) R, conductivityDiv a u x = 0)
    (hnonconstant : ∀ r ∈ Ioo (0:ℝ) R, ∃ x ∈ ball (0:E n) r, u x ≠ u 0) :
    ∃ C ≥ 0, ∀ r ∈ Ioo (0:ℝ) R, 0 < conductivityHeight a u r ∧
      0 ≤ conductivityFlux a u r ∧
      heightError a u r ≤ C*conductivityHeight a u r ∧
      MonotoneOn (fun t => Real.exp (2*C*t) *
        frequency (conductivityHeight a u) (conductivityFlux a u) t) (Ioo 0 R) := by
  obtain ⟨C,hC,hbound⟩ := exists_conductivity_derivative_bound ha hR hpos
  have hp r (hr : r ∈ Ioo (0:ℝ) R) :
      ∀ x ∈ closedBall (0:E n) r, 0 < a x :=
    fun x hx => hpos x (closedBall_subset_closedBall hr.2.le hx)
  have hd r (hr : r ∈ Ioo (0:ℝ) R) :
      ∀ x ∈ ball (0:E n) r, conductivityDiv a u x = 0 :=
    fun x hx => hpde x (ball_subset_ball hr.2.le hx)
  have hH r (hr : r ∈ Ioo (0:ℝ) R) : 0 < conductivityHeight a u r := by
    have h0 : 0 ≤ conductivityHeight a u r := integral_nonneg fun w =>
      mul_nonneg (hp r hr _ (smul_unitSphere_mem_closedBall w hr.1.le le_rfl)).le (sq_nonneg _)
    apply lt_of_le_of_ne h0
    intro he
    obtain ⟨x,hx,hx'⟩ := hnonconstant r hr
    exact hx' (constant_on_ball_of_zero_height (by omega : 0<n) ha hu hr.1 (hp r hr) (hd r hr) he.symm x hx)
  have hGreen r (hr : r ∈ Ioo (0:ℝ) R) :
      conductivityEnergy a u r = r^(n-1)*conductivityFlux a u r :=
    conductivityEnergy_eq_flux (by omega : 0<n) ha hu hr.1 (hd r hr)
  have hB r (hr : r ∈ Ioo (0:ℝ) R) : 0 ≤ conductivityFlux a u r := by
    have hE := conductivityEnergy_nonneg (a:=a) (u:=u) (r:=r)
      (fun x hx => (hp r hr x (ball_subset_closedBall hx)).le)
    rw [hGreen r hr] at hE
    exact nonneg_of_mul_nonneg_right hE (pow_pos hr.1 _)
  have heta r (hr : r ∈ Ioo (0:ℝ) R) : heightError a u r ≤ C*conductivityHeight a u r := by
    unfold heightError conductivityHeight sphereIntegral
    rw [← integral_const_mul]
    apply integral_mono (sphereInt ((nd_continuous ha r).mul ((scaled_continuous hu.continuous r).pow 2)))
      (sphereInt (continuous_const.mul ((scaled_continuous ha.continuous r).mul ((scaled_continuous hu.continuous r).pow 2))))
    intro w
    have hb := hbound _ (smul_unitSphere_mem_closedBall w hr.1.le hr.2.le) (w:E n)
    rw [unitSphere_norm,mul_one] at hb
    exact (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hb) (sq_nonneg _)).trans_eq (by ring)
  have hxi r (hr : r ∈ Ioo (0:ℝ) R) :
      -(C*conductivityFlux a u r) ≤ energyError a u r/r^n := by
    apply (le_div_iff₀ (pow_pos hr.1 _)).mpr
    have hl : (-C*r)*conductivityEnergy a u r ≤ energyError a u r := by
      unfold conductivityEnergy energyError
      rw [← integral_const_mul]
      apply setIntegral_mono_on (ballInt (continuous_const.mul (ha.continuous.mul (gradSq_smooth hu).continuous)) r)
        (ballInt ((radialDeriv_smooth ha).continuous.mul (gradSq_smooth hu).continuous) r) measurableSet_ball
      intro x hx
      have hxnorm : ‖x‖ < r := by simpa [Metric.mem_ball,dist_zero_right] using hx
      have hab := hbound x (closedBall_subset_closedBall hr.2.le (ball_subset_closedBall hx)) x
      have hp' := hp r hr x (ball_subset_closedBall hx)
      rw [directional_eq_sum] at hab
      have hrad : (-C*r)*a x ≤ radialDeriv a x := by
        have hl := (neg_le_abs (radialDeriv a x)).trans hab
        have hmul := mul_le_mul_of_nonneg_left hxnorm.le (mul_nonneg hC hp'.le)
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hrad (gradSq_nonneg u x)]
    rw [hGreen r hr] at hl
    have hpow : r^n = r*r^(n-1) := by
      conv_lhs => rw [show n=(n-1)+1 by omega,pow_succ]
      ring
    rw [hpow]
    convert hl using 1 <;> ring
  have hmono := frequency_corrected_monotone (R:=R) hC hH hB
    (fun r _ => conductivityHeight_deriv ha hu r)
    (fun r hr => conductivityFlux_deriv hn ha hu hr hpde)
    (fun r hr => conductivityFlux_cauchy a u ha hu r
      (fun w => (hp r hr _ (smul_unitSphere_mem_closedBall w hr.1.le le_rfl)).le) (hH r hr))
    heta hxi
  exact ⟨C,hC,fun r hr => ⟨hH r hr,hB r hr,heta r hr,hmono⟩⟩

theorem conductivity_height_power_lower (hn : 2 ≤ n) {a u : E n → ℝ}
    (ha : ContDiff ℝ ∞ a) (hu : ContDiff ℝ ∞ u) {R : ℝ} (hR : 0 < R)
    (hpos : ∀ x ∈ closedBall (0:E n) R, 0 < a x)
    (hpde : ∀ x ∈ ball (0:E n) R, conductivityDiv a u x = 0)
    (hnonconstant : ∀ r ∈ Ioo (0:ℝ) R, ∃ x ∈ ball (0:E n) r, u x ≠ u 0) :
    ∃ r₀ ∈ Ioo (0:ℝ) R, ∃ k : ℕ, ∃ d > 0, ∀ r ∈ Ioc 0 r₀, d*r^k ≤ conductivityHeight a u r := by
  obtain ⟨C,hC,h⟩ := conductivity_frequency_monotone hn ha hu hR hpos hpde hnonconstant
  exact height_power_lower hR hC (fun r hr => (h r hr).1) (fun r hr => (h r hr).2.1)
    (fun r _ => conductivityHeight_deriv ha hu r) (fun r hr => (h r hr).2.2.1)
    (h (R/2) ⟨by positivity,by linarith⟩).2.2.2

end TruthMines.Core.Analysis.EllipticRegularity.Frequency
end
