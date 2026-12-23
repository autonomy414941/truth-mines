module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeMeasure
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Fixing spectator momenta on the full support
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition

open MeasureTheory Set
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X} [IsFiniteMeasure μ] {x : X}

private theorem support_of_moments (hx : x ∈ μ.support)
    {f : X → ℝ} (hf : Continuous f) (hf₀ : ∀ y, 0 ≤ f y)
    {C r : ℝ} (hr : 0 < r) (hb : ∀ n : ℕ, (∫ y, f y ^ n ∂μ) ≤ C * r^n) :
    f x ≤ r := by
  by_contra! h
  obtain ⟨s, hs, hxs⟩ := exists_between h
  let U := {y | s < f y}
  have ho : IsOpen U := isOpen_lt continuous_const hf
  have hU : 0 < μ U := (Measure.mem_support_iff_forall x).mp hx U (ho.mem_nhds hxs)
  have hp : 0 < μ.real U := ENNReal.toReal_pos hU.ne' (measure_ne_top _ _)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / μ.real U) ((one_lt_div hr).mpr hs)
  rw [div_pow, div_lt_div_iff₀ hp (pow_pos hr _)] at hn
  have hi : Integrable (fun y => f y ^ n) μ :=
    (hf.pow n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hu : μ.real U * s^n ≤ C * r^n := calc
    _ = ∫ _ in U, s^n ∂μ := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ y in U, f y ^ n ∂μ :=
      setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn ho.measurableSet
        (fun y hy => pow_le_pow_left₀ (hr.trans hs).le (le_of_lt hy) n)
    _ ≤ ∫ y, f y ^ n ∂μ := setIntegral_le_integral hi
      (Filter.Eventually.of_forall fun y => pow_nonneg (hf₀ y) n)
    _ ≤ _ := hb n
  exact (not_lt_of_ge hu) (by rwa [mul_comm (μ.real U)])

/-- A matrix coefficient need not be positive. It only has to be bounded by a
fixed constant times the uniform norm on the joint spectral support. -/
def Controlled (L : C(X, ℂ) →L[ℂ] ℂ) (K : Set X) : Prop :=
  ∃ C : ℝ, ∀ (g : C(X, ℂ)) (r : ℝ), 0 ≤ r → (∀ y ∈ K, ‖g y‖ ≤ r) → ‖L g‖ ≤ C * r

theorem integral_controlled (μ : Measure X) [IsFiniteMeasure μ] :
    Controlled (integralFunctional μ) μ.support := by
  refine ⟨μ.real univ, fun g r _ hb => ?_⟩
  rw [integralFunctional_apply]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hgi := g.continuous.norm.integrable_of_hasCompactSupport (μ := μ)
    (HasCompactSupport.of_compactSpace _)
  have hh : (fun y => ‖g y‖) ≤ᵐ[μ] fun _ => r := by
    filter_upwards [Measure.support_mem_ae (μ := μ)] with y hy
    exact hb y hy
  simpa [integral_const, smul_eq_mul] using integral_mono_ae hgi (integrable_const r) hh

variable {K : Set X} {L : C(X, ℂ) →L[ℂ] ℂ}

/-- Compare high moments after a continuous cutoff in the spectator variables.
The projection of the bad set on the other slice is compact, so a cutoff
distinguishes the exact fiber, even if the fiber has zero marginal measure. -/
theorem fiber_bound (hx : x ∈ μ.support) (hK : IsCompact K) (hL : Controlled L K)
    (m : C(X, X)) (f : C(X, ℝ)) (g : C(X, ℂ)) (hf : ∀ y, 0 ≤ f y)
    (hm : ∀ (a : C(X, ℝ)) (n : ℕ),
      ((∫ y, (a (m y) * f y) ^ n ∂μ : ℝ) : ℂ) =
        L ((realLift (a.comp m) * g)^n))
    {r : ℝ} (hr : 0 < r) (hb : ∀ y ∈ K, m y = m x → ‖g y‖ ≤ r) :
    f x ≤ r := by
  by_contra! h
  obtain ⟨s, hrs, hs⟩ := exists_between h
  let B := m '' (K ∩ {y | s ≤ ‖g y‖})
  have hB : IsClosed B := ((hK.inter_right (isClosed_le continuous_const
    g.continuous.norm)).image m.continuous).isClosed
  have hdis : Disjoint B {m x} := by
    apply disjoint_singleton_right.mpr
    rintro ⟨y, ⟨hy, hy'⟩, he⟩
    exact hrs.not_ge (le_trans hy' (hb y hy he))
  obtain ⟨a, ha, ha1, haI⟩ := exists_continuous_zero_one_of_isClosed hB
    isClosed_singleton hdis
  have hax : a (m x) = 1 := ha1 (mem_singleton _)
  have hpos := hr.trans hrs
  let G := realLift (a.comp m) * g
  have hG (y : X) (hy : y ∈ K) : ‖G y‖ ≤ s := by
    change ‖(a (m y) : ℂ) * g y‖ ≤ s
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (haI _).1]
    by_cases hgy : s ≤ ‖g y‖
    · have haz : a (m y) = 0 := ha (mem_image_of_mem m ⟨hy, hgy⟩)
      rw [haz, zero_mul]
      exact hpos.le
    · exact (mul_le_of_le_one_left (norm_nonneg _) (haI _).2).trans (le_of_not_ge hgy)
  obtain ⟨C, hC⟩ := hL
  have hp : a (m x) * f x ≤ s := by
    apply support_of_moments (C := C) hx ((a.continuous.comp m.continuous).mul f.continuous)
      (fun y => mul_nonneg (haI _).1 (hf y)) hpos
    intro n
    have hi := hC (G^n) (s^n) (pow_nonneg hpos.le _) (by
      intro y hy
      rw [ContinuousMap.pow_apply, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hG y hy) n)
    rw [show L (G^n) = _ from (hm a n).symm, Complex.norm_real, Real.norm_eq_abs] at hi
    exact (le_abs_self _).trans hi
  rw [hax, one_mul] at hp
  exact hs.not_ge hp

end TruthMines.LatticeSpectralCondition
