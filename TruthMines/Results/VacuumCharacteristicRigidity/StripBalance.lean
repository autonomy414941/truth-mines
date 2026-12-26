module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! # A cancellation across neighboring characteristics -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace TruthMines.Results.VacuumCharacteristicRigidity

open MeasureTheory

/-- Integrate a one-sided balance law across a rectangle. Only the flux
itself is estimated on the two lateral edges. Its angular derivative
can have either sign and can be arbitrarily large. -/
theorem strip_balance {a b k D m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (F G : ℝ → ℝ → ℝ)
    (hc : ContinuousOn (fun x : ℝ × ℝ => deriv (G x.2) x.1) (Icc 0 a ×ˢ Icc 0 b))
    (hs : ∀ t ∈ Icc 0 b, ∀ s ∈ Icc 0 a, DifferentiableAt ℝ (G t) s ∧
      |G t s| ≤ k ∧ ∃ v, HasDerivAt (fun u => F u s) v t ∧ v ≤ deriv (G t) s + D)
    (hl : ∀ s ∈ Icc 0 a, m ≤ F b s - F 0 s) :
    a * (m-b*D) ≤ b * (2*k) := by
  let J (s t : ℝ) := deriv (G t) s
  have hi : Integrable (Function.uncurry J)
      ((volume.restrict (Icc 0 a)).prod (volume.restrict (Icc 0 b))) := by
    rw [Measure.prod_restrict]
    exact hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have low (s : ℝ) (h : s ∈ Icc 0 a) : m-b*D ≤ ∫ t in Icc 0 b, J s t := by
    have hj : ContinuousOn (J s) (Icc 0 b) :=
      hc.comp (continuousOn_const.prodMk continuousOn_id) fun _ ht => ⟨h,ht⟩
    have r (t : ℝ) (ht : t ∈ Icc 0 b) := (hs t ht s h).2.2.choose_spec
    have h1 : F b s - F 0 s ≤ ∫ t in (0:ℝ)..b, J s t + D := by
      refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
        (g := fun t => F t s) (g' := deriv (fun t => F t s)) hb
        (fun t ht => (r t ht).1.continuousAt.continuousWithinAt)
        (fun t ht => (r t (Ioo_subset_Icc_self ht)).1.differentiableAt.hasDerivAt.hasDerivWithinAt)
        ((hj.add continuousOn_const).integrableOn_Icc) ?_
      intro t ht
      obtain ⟨h₂,h₃⟩ := r t (Ioo_subset_Icc_self ht)
      rw [h₂.deriv]
      exact h₃
    rw [intervalIntegral.integral_add (hj.intervalIntegrable_of_Icc hb)
      intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,smul_eq_mul,
      intervalIntegral.integral_of_le hb,← integral_Icc_eq_integral_Ioc] at h1
    exact sub_le_iff_le_add.mpr ((hl s h).trans h1)
  have high (t : ℝ) (h : t ∈ Icc 0 b) : (∫ s in Icc 0 a, J s t) ≤ 2*k := by
    have hj : ContinuousOn (fun s => J s t) (Icc 0 a) :=
      hc.comp (continuousOn_id.prodMk continuousOn_const) fun _ hh => ⟨hh,h⟩
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ha,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := G t) _
        (hj.intervalIntegrable_of_Icc ha)]
    · linarith only [abs_le.mp (hs t h _ (left_mem_Icc.mpr ha)).2.1,
        abs_le.mp (hs t h _ (right_mem_Icc.mpr ha)).2.1]
    intro s H
    rw [uIcc_of_le ha] at H
    exact (hs t h s H).1.hasDerivAt
  have h₁ := setIntegral_mono_on (f := fun _ => m-b*D)
    continuousOn_const.integrableOn_Icc
    hi.integral_prod_left measurableSet_Icc low
  have h₂ := setIntegral_mono_on hi.integral_prod_right
    (g := fun _ => 2*k) continuousOn_const.integrableOn_Icc measurableSet_Icc high
  have h := (h₁.trans (integral_integral_swap hi).le).trans h₂
  simpa only [setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left ha,
    max_eq_left hb,smul_eq_mul] using h

end TruthMines.Results.VacuumCharacteristicRigidity
