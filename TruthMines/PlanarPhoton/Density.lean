import TruthMines.PlanarPhoton.Moments
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Detecting functions by all chordal moments

Stone–Weierstrass on the compact image turns vanishing polynomial moments
into vanishing against every continuous test. The image of a compact
parameter set, restricted to one period, recovers that set up to endpoints.
-/
noncomputable section

namespace TruthMines.PlanarPhoton

open Set Filter MeasureTheory
open scoped Topology Real
open scoped InnerProductSpace

namespace Curve
variable {z : ℝ → ℂ} (h : Curve z) {f : ℝ → ℝ}
include h

private theorem all_tests (hf : Integrable f unit) (hz : ∀ n, energy z f n = 0)
    (g : C(ℂ, ℝ)) : (∫ s, g (z s) * f s ∂unit) = 0 := by
  have sep : (Algebra.adjoin ℝ (range feature)).SeparatesPoints := by
    intro x y he
    obtain ⟨i,hi⟩ := separates he
    exact ⟨_, ⟨feature i, Algebra.subset_adjoin (mem_range_self i), rfl⟩, hi⟩
  have hb (ε : ℝ) (he : 0 < ε) :
      ‖∫ s, g (z s) * f s ∂unit‖ ≤ ε * (∫ s, ‖f s‖ ∂unit) := by
    obtain ⟨p,hp,he'⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      sep g ((isCompact_Icc (a := (0:ℝ)) (b := 1)).image h.cont) he
    have e : (∫ s, (p (z s)-g (z s)) * f s ∂unit) = -(∫ s, g (z s) * f s ∂unit) := by
      simp only [sub_mul]
      rw [integral_sub (h.weighted hf p) (h.weighted hf g), h.algebra_zero hf hz hp, zero_sub]
    rw [← norm_neg, ← e, ← integral_const_mul]
    apply norm_integral_le_of_norm_le (hf.norm.const_mul ε)
    filter_upwards [in_unit] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (he' _ (mem_image_of_mem z (Ioc_subset_Icc_self hx))).le (norm_nonneg _)
  have ht := (tendsto_nhdsWithin_of_tendsto_nhds
    (continuousAt_id.tendsto (x := (0:ℝ))) (s := Ioi 0)).mul_const (∫ s, ‖f s‖ ∂unit)
  rw [id_eq, zero_mul] at ht
  exact norm_le_zero_iff.mp (ge_of_tendsto ht (Eventually.mono self_mem_nhdsWithin hb))

open Metric

theorem moments_injective (hf : Integrable f unit) (hz : ∀ n, energy z f n = 0) :
    f =ᵐ[unit] 0 := by
  apply ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero hf
  intro s hs
  rw [← integral_indicator hs.measurableSet]
  let F := z '' (s ∩ Icc 0 1)
  have he : ∀ᵐ t ∂unit, z t ∈ F ↔ t ∈ s := by
    filter_upwards [in_unit, unit.ae_ne 1] with t ht ht'
    refine ⟨?_, fun u => ⟨t, ⟨u, Ioc_subset_Icc_self ht⟩, rfl⟩⟩
    rintro ⟨x, ⟨hx,hx'⟩, hxt⟩
    have e : x = t := by
      by_contra hn
      have lt : |t-x| < 1 := abs_lt.mpr
        ⟨by linarith [ht.1,hx'.2], by linarith [lt_of_le_of_ne ht.2 ht',hx'.1]⟩
      exact h.separated lt hn hxt
    exact e ▸ hx
  rcases F.eq_empty_or_nonempty with h0 | h1
  · apply integral_eq_zero_of_ae
    filter_upwards [he] with t ht
    exact indicator_of_notMem (fun u => notMem_empty _ (h0 ▸ ht.mpr u)) _
  have hc : IsClosed F := ((hs.inter_right isClosed_Icc).image h.cont).isClosed
  let g : C(ℂ, ℝ) := ⟨fun x => (1 + infDist x F)⁻¹,
    (continuous_const.add (continuous_infDist_pt F)).inv₀ (fun x =>
      (add_pos_of_pos_of_nonneg zero_lt_one infDist_nonneg).ne')⟩
  have hg (x : ℂ) : 0 ≤ g x ∧ g x ≤ 1 :=
    ⟨inv_nonneg.mpr (add_nonneg zero_le_one infDist_nonneg),
      inv_le_one_of_one_le₀ (le_add_of_nonneg_right infDist_nonneg)⟩
  have ht : Tendsto (fun n : ℕ => ∫ t, g (z t)^n * f t ∂unit) atTop
      (𝓝 (∫ t, s.indicator f t ∂unit)) := by
    apply tendsto_integral_of_dominated_convergence (fun t => ‖f t‖)
    · intro n
      exact (h.weighted hf (g^n)).aestronglyMeasurable
    · exact hf.norm
    · intro n
      filter_upwards with t
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hg _).1 _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (hg _).1 (hg _).2)
    · filter_upwards [he] with t hi
      by_cases it : t ∈ s
      · have ge : g (z t) = 1 := by simp [g, infDist_zero_of_mem (hi.mpr it)]
        simp [ge,it]
      have hp := (hc.notMem_iff_infDist_pos h1).mp (mt hi.mp it)
      have gl : g (z t) < 1 := inv_lt_one_of_one_lt₀ (lt_add_of_pos_right _ hp)
      simpa [it] using (tendsto_pow_atTop_nhds_zero_of_lt_one (hg _).1 gl).mul_const (f t)
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
    (h.all_tests hf hz (g^n)).symm))

end Curve

end TruthMines.PlanarPhoton
