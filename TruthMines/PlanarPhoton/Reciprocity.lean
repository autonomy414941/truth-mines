import TruthMines.PlanarPhoton.Row
import TruthMines.PlanarPhoton.LogBounds

/-!
# Logarithmic reciprocity

Integrate the single-valued primitive between two marked points on the
curve. The two constant terms cancel by constancy of angular row integrals.
-/
noncomputable section

namespace TruthMines.PlanarPhoton

open Set Filter MeasureTheory
open scoped Topology Real

open intervalIntegral

private theorem two_exceptions {f F : ℝ → ℝ} {a b : ℝ}
    (hi : Integrable f unit) (hc : Continuous F) (hp : F 1 = F 0)
    (ha : a ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1)
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, t ≠ a → t ≠ b → HasDerivAt F (f t) t) :
    (∫ s, f s ∂unit) = 0 := by
  wlog le : a ≤ b generalizing a b
  · exact this hb ha (fun _ h n m => hd _ h m n) (le_of_not_ge le)
  have sub (x y : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
      IntervalIntegrable f volume x y :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi).mono_set
      ((uIcc_subset_Icc hx hy).trans Icc_subset_uIcc)
  have i := sub 0 a (left_mem_Icc.mpr zero_le_one) (Ioc_subset_Icc_self ha)
  have j := sub a b (Ioc_subset_Icc_self ha) (Ioc_subset_Icc_self hb)
  have k := sub b 1 (Ioc_subset_Icc_self hb) (right_mem_Icc.mpr zero_le_one)
  have eq (x y : ℝ) (h : x ≤ y) (hi' : IntervalIntegrable f volume x y)
      (hx : 0 ≤ x) (hy : y ≤ 1) (h1 : a ≤ x ∨ y ≤ a) (h2 : b ≤ x ∨ y ≤ b) :
      ∫ s in x..y, f s = F y - F x := by
    apply integral_eq_sub_of_hasDerivAt_of_le h hc.continuousOn _ hi'
    intro t ht
    apply hd _ ⟨hx.trans_lt ht.1, ht.2.trans_le hy⟩ <;>
      rcases ht with ⟨l,r⟩ <;> rcases h1 with d|d <;> rcases h2 with e|e <;> linarith
  change (∫ s in Ioc (0:ℝ) 1, f s) = 0
  rw [← integral_of_le zero_le_one, ← integral_add_adjacent_intervals (i.trans j) k,
    ← integral_add_adjacent_intervals i j, eq _ _ ha.1.le i le_rfl ha.2 (.inr le_rfl) (.inr le),
    eq _ _ le j ha.1.le hb.2 (.inl le_rfl) (.inr le_rfl),
    eq _ _ hb.2 k hb.1.le le_rfl (.inl le) (.inl le_rfl), hp]
  ring

private theorem normalized_diff (x y u v : ℂ) (hne : y ≠ x) (hx : u ≠ x) (hy : u ≠ y) :
    differential ((u-x)/(y-x)) (v/(y-x)) =
      (Real.log ‖u-x‖ - Real.log ‖y-x‖) * (v/(u-y)).im -
      (Real.log ‖u-y‖ - Real.log ‖y-x‖) * (v/(u-x)).im := by
  have a := sub_ne_zero.mpr hne
  have b := sub_ne_zero.mpr hx
  have c := sub_ne_zero.mpr hy
  have he : 1 - (u-x)/(y-x) = -((u-y)/(y-x)) := by field_simp; ring
  unfold differential
  rw [he, norm_neg, neg_div_neg_eq, div_div_div_cancel_right₀ a, div_div_div_cancel_right₀ a,
    norm_div, norm_div, Real.log_div (norm_ne_zero_iff.mpr b) (norm_ne_zero_iff.mpr a),
    Real.log_div (norm_ne_zero_iff.mpr c) (norm_ne_zero_iff.mpr a)]

namespace Curve

variable {z : ℝ → ℂ} (h : Curve z)
include h

theorem log_row_mem : ∀ᵐ x ∂unit, MemLp (logChord z x) 2 unit := by
  have ha := (memLp_two_iff_integrable_sq h.log_mem.aestronglyMeasurable).mp h.log_mem
  filter_upwards [ha.prod_right_ae] with x hx
  have hm : Measurable (logChord z x) :=
    h.measurable_log.comp (measurable_const.prodMk measurable_id)
  exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hx

theorem reciprocity {x y : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) (hy : y ∈ Ioc (0:ℝ) 1)
    (lx : MemLp (logChord z x) 2 unit) (ly : MemLp (logChord z y) 2 unit) :
    (∫ s, angle z x s * logChord z y s ∂unit) = ∫ s, angle z y s * logChord z x s ∂unit := by
  by_cases e : y = x
  · rw [e]
  have ne := sub_ne_zero.mpr (show z y ≠ z x from fun he => e (h.inj hy hx he))
  let C := Real.log ‖z y-z x‖
  let f (s : ℝ) := (logChord z x s-C) * angle z y s - (logChord z y s-C) * angle z x s
  have hi : Integrable f unit :=
    ((lx.sub (memLp_const C)).integrable_mul (h.angle_row_mem hy)).sub
      ((ly.sub (memLp_const C)).integrable_mul (h.angle_row_mem hx))
  obtain ⟨B,hc,hd⟩ := global_primitive
  let w (s : ℝ) := (z s-z x)/(z y-z x)
  have hc' : Continuous (B ∘ w) := hc.comp ((h.cont.sub continuous_const).div_const _)
  have he : (B ∘ w) 1 = (B ∘ w) 0 := by
    have := h.periodic 0
    rw [zero_add] at this
    simp only [Function.comp_apply, w, this]
  have hi0 : (∫ s, f s ∂unit) = 0 := by
    apply two_exceptions hi hc' he hx hy
    intro t ht hn hn'
    have nx : z t ≠ z x := fun e => hn (h.inj (Ioo_subset_Ioc_self ht) hx e)
    have ny : z t ≠ z y := fun e => hn' (h.inj (Ioo_subset_Ioc_self ht) hy e)
    have h1 : w t ≠ 1 := fun e => ny (sub_left_inj.mp ((div_eq_one_iff_eq ne).mp e))
    have hg := hd (((h.diff t).sub_const (z x)).div_const (z y-z x))
      (div_ne_zero (sub_ne_zero.mpr nx) ne) h1
    rw [normalized_diff _ _ _ _ (sub_ne_zero.mp ne) nx ny] at hg
    exact hg
  have hg (a b : ℝ) (ha : a ∈ Ioc (0:ℝ) 1) (lb : MemLp (logChord z b) 2 unit) :
      ∫ s, (logChord z b s-C) * angle z a s ∂unit =
        (∫ s, angle z a s * logChord z b s ∂unit) - C * ∫ s, angle z a s ∂unit := by
    have hq := h.angle_row_mem ha
    simp only [sub_mul, mul_comm (logChord z b _) (angle z a _)]
    erw [integral_sub (hq.integrable_mul lb) ((hq.integrable (by norm_num)).const_mul C),
      MeasureTheory.integral_const_mul]
    rfl
  obtain ⟨c,_,hr⟩ := h.rows
  unfold f at hi0
  erw [integral_sub ((lx.sub (memLp_const C)).integrable_mul (h.angle_row_mem hy))
    ((ly.sub (memLp_const C)).integrable_mul (h.angle_row_mem hx)), hg _ _ hy lx,
      hg _ _ hx ly, hr _ hx, hr _ hy] at hi0
  linarith

end Curve

end TruthMines.PlanarPhoton
