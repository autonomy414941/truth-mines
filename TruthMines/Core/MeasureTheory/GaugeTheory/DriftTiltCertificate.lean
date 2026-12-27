module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DriftKernelMass
import Mathlib.Tactic

/-!
# Conditional changes of a compact spin action

It suffices to bound the variance under the linear field along the
whole segment from zero to twice the change. The scalar log normalizer
is computed with the actual background held fixed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DriftKernel

open _root_.MeasureTheory Set

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- One positive, unnormalized column, with a bound on the second
derivative of its log normalizer. -/
structure Column (μ : Measure X) (a : C(X, ℝ)) (c : ℝ) : Prop where
  one : 0 < ∫ x, a x ∂μ
  two : 0 < ∫ x, (a x)^2 ∂μ
  logDerivative : ∃ f g w : ℝ → ℝ,
    (∀ t, HasDerivAt f (g t) t) ∧ (∀ t, HasDerivAt g (w t) t) ∧
    (∀ t ∈ Ioo (0:ℝ) 2, w t ≤ c) ∧ f 0 = 0 ∧
    f 1 = Real.log (∫ x, a x ∂μ) ∧ f 2 = Real.log (∫ x, (a x)^2 ∂μ)

variable {a : C(X, ℝ)} {c r : ℝ}

omit [T2Space X] [SecondCountableTopology X] in
theorem Column.control (h : Column μ a c) (he : Real.exp c - 1 ≤ r^2) :
    (∫ x, a x / (∫ z, a z ∂μ) ∂μ) = 1 ∧
    (∫ x, (a x / (∫ z, a z ∂μ)-1)^2 ∂μ) ≤ r^2 := by
  obtain ⟨heq,hm⟩ := normalizedColumn μ a h.one
  refine ⟨heq,hm.le.trans ?_⟩
  obtain ⟨f,g,w,hf,hg,hc,h₀,h₁,h₂⟩ := h.logDerivative
  have e := Real.exp_le_exp.mpr (second f g w c hf hg hc)
  rw [h₀,h₁,h₂,add_zero,Real.exp_sub,Real.exp_log h.two,
    show (2:ℝ) = (↑(2:ℕ) : ℝ) by norm_num, Real.exp_nat_mul,Real.exp_log h.one] at e
  exact (sub_le_sub e (le_refl 1)).trans he

/-- The input may vary with the second spin, without joint symmetry. -/
theorem ofTilt (K : C(X × X, ℝ)) (a : X → C(X, ℝ))
    (ha : ∀ y, Column μ (a y) c)
    (he : Real.exp c - 1 ≤ r^2) (hr : 0 ≤ r)
    (hk : ∀ x y, K (x,y) = (a y) x / (∫ z, (a y) z ∂μ)) :
    Bound μ ν K r := by
  have h (y : X) := (ha y).control he
  have hn : mean μ K 1 := by
    intro y
    simp_rw [hk]
    exact (h y).1
  have hd (y : X) : (∫ x, (K (x,y)-1)^2 ∂μ) ≤ r^2 := by
    simp_rw [hk]
    exact (h y).2
  have e := (ofColumns μ ν hr K hn hd).bound
  rwa [pow_one] at e

theorem variancePrice {s b v : ℝ} (hb : b ≤ 0.12)
    (hs : 0 ≤ s) (hv : v ≤ Real.exp b * ((1/4)*s^2)) :
    v ≤ 0.282*s^2 := by
  have h := (Real.exp_le_exp.mpr hb).trans factor
  nlinarith only [hv,mul_le_mul_of_nonneg_right h (pow_nonneg hs 2)]

end TruthMines.Core.MeasureTheory.GaugeTheory.DriftKernel
