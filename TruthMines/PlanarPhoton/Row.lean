import TruthMines.PlanarPhoton.Turning

/-!
# Constancy of the row integrals of the angular kernel
-/
noncomputable section

namespace TruthMines.PlanarPhoton

open Set Filter MeasureTheory
open scoped Topology Real

private theorem cos_const {f : ℝ → ℝ} (hc : ContinuousOn f (Ioc 0 1))
    (hf : ∀ t ∈ Ioc (0:ℝ) 1, Real.cos (f t) = -1)
    {x y : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) (hy : y ∈ Ioc (0:ℝ) 1) : f x = f y := by
  suffices ∀ a ∈ Ioc (0:ℝ) 1, ∀ b ∈ Ioc (0:ℝ) 1, ¬ f a < f b from
    le_antisymm (le_of_not_gt (this _ hy _ hx)) (le_of_not_gt (this _ hx _ hy))
  intro a ha b hb lt
  obtain ⟨i,hi⟩ := Real.cos_eq_neg_one_iff.mp (hf _ ha)
  obtain ⟨j,hj⟩ := Real.cos_eq_neg_one_iff.mp (hf _ hb)
  have ij : i < j := by
    by_contra! h
    have le : (j:ℝ) ≤ i := by exact_mod_cast h
    nlinarith [Real.pi_pos]
  have le : (i:ℝ) + 1 ≤ j := by exact_mod_cast (show i + 1 ≤ j by omega)
  have hmid : f a + π ∈ Icc (f a) (f b) :=
    ⟨by linarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  obtain ⟨c, hc', he⟩ := isPreconnected_Ioc.intermediate_value ha hb hc hmid
  have hh := hf c hc'
  rw [he, Real.cos_add_pi, hf _ ha] at hh
  norm_num at hh

namespace Curve

variable {z : ℝ → ℂ} (h : Curve z)
include h

theorem angle_row_mem {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) : MemLp (angle z x) 2 unit := by
  obtain ⟨B,_,hb⟩ := h.angle_bound
  apply MemLp.of_bound (h.angle_meas x).aestronglyMeasurable B
  filter_upwards [in_unit] with y hy
  exact hb _ (Ioc_subset_Icc_self hx) _ (abs_le.mpr
    ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩)

theorem rows :
    ∃ c : ℝ, π ^ 2 ≤ c ^ 2 ∧ ∀ x ∈ Ioc (0:ℝ) 1, (∫ s, angle z x s ∂unit) = c := by
  let f (x : ℝ) := ∫ s, angle z x s ∂unit
  have hf (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) : Real.cos (f x) = -1 :=
    h.cos_angle (Ioc_subset_Icc_self hx)
  have hc : ContinuousOn f (Ioc 0 1) := by
    obtain ⟨B, _, hb⟩ := h.angle_bound
    intro x hx
    apply continuousWithinAt_of_dominated (F := angle z) (bound := fun _ => B)
      (Eventually.of_forall fun x => (h.angle_meas x).aestronglyMeasurable) _ (integrable_const _)
    · filter_upwards [in_unit, unit.ae_ne x] with s hs ne
      have nz := sub_ne_zero.mpr (show z s ≠ z x from fun he => ne (h.inj hs hx he))
      exact (Complex.continuous_im.continuousAt.comp (continuousAt_const.div
        (continuousAt_const.sub h.cont.continuousAt) nz)).continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with y hy
      filter_upwards [in_unit] with s hs
      exact hb _ (Ioc_subset_Icc_self hy) _ (abs_le.mpr
        ⟨by linarith [hy.2, hs.1], by linarith [hy.1, hs.2]⟩)
  have h1 : (1:ℝ) ∈ Ioc (0:ℝ) 1 := right_mem_Ioc.mpr zero_lt_one
  refine ⟨f 1, ?_, fun _ hx => cos_const hc hf hx h1⟩
  obtain ⟨i,hi⟩ := Real.cos_eq_neg_one_iff.mp (hf _ h1)
  rcases le_or_gt 0 i with hp | hn
  · have : (0:ℝ) ≤ i := by exact_mod_cast hp
    have : π ≤ f 1 := by nlinarith [Real.pi_pos]
    exact pow_le_pow_left₀ Real.pi_pos.le this _
  · have : (i:ℝ) ≤ -1 := by exact_mod_cast (show i ≤ -1 by omega)
    have : π ≤ -(f 1) := by nlinarith [Real.pi_pos]
    simpa only [neg_sq] using pow_le_pow_left₀ Real.pi_pos.le this 2

end Curve

end TruthMines.PlanarPhoton
