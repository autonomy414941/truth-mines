module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import TruthMines.Core.Geometry.Lorentzian.Vacuum

/-! # Two scalar consequences of maximizing a broken geodesic -/

@[expose] public noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.StrongCosmicCensorship.Direct.Flow

/-- A one-dimensional second derivative test with the first derivative
specified on a neighbourhood. -/
lemma second_nonpos {f d : ℝ → ℝ} {b : ℝ} (h : IsLocalMax f 0)
    (hd : ∀ᶠ u in 𝓝 0, HasDerivAt f (d u) u) (hb : HasDerivAt d b 0) : b ≤ 0 := by
  by_contra! hpos
  have dz := h.hasDerivAt_eq_zero hd.self_of_nhds
  have ha : ∀ᶠ u in 𝓝 (0:ℝ), 0 < u → 0 < d u := by
    have hin := hb.tendsto_slope_zero.eventually (lt_mem_nhds hpos)
    rw [eventually_nhdsWithin_iff] at hin
    filter_upwards [hin] with u hu
    intro hp
    have h' := hu hp.ne'
    simp only [zero_add, dz, sub_zero, smul_eq_mul] at h'
    exact pos_of_mul_pos_right h' (inv_pos.mpr hp).le
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp ((hd.and ha).and (show ∀ᶠ u in 𝓝 0,
    f u ≤ f 0 from h))
  have he (x : ℝ) (hx : x ∈ Icc 0 (δ/2)) :
      (HasDerivAt f (d x) x ∧ (0 < x → 0 < d x)) ∧ f x ≤ f 0 := by
    apply hδ'
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    exact hx.2.trans_lt (half_lt_self hδ)
  obtain ⟨u,hu,heq⟩ := exists_hasDerivAt_eq_slope f d (half_pos hδ)
    (fun y hy => (he y hy).1.1.continuousAt.continuousWithinAt)
    (fun y hy => (he y (Ioo_subset_Icc_self hy)).1.1)
  have hu' := (he u (Ioo_subset_Icc_self hu)).1.2 hu.1
  rw [heq] at hu'
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (he _ (right_mem_Icc.mpr (half_pos hδ).le)).2)
    (sub_nonneg.mpr (half_pos hδ).le))) hu'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At a zero of a family of variations, the radial derivative is killed
by the linearized first variation. This avoids differentiating a cut time. -/
lemma stationary_pair {J : ℝ → E} {C : ℝ → E →L[ℝ] ℝ} {t : ℝ} {v : E}
    (h : ∀ᶠ s in 𝓝 t, C s (J s) ≤ 0) (hC : DifferentiableAt ℝ C t) (hJ : HasDerivAt J v t)
    (hz : J t = 0) : C t v = 0 := by
  have hm : IsLocalMax (fun s => C s (J s)) t := by
    change ∀ᶠ s in 𝓝 t, C s (J s) ≤ C t (J t)
    rwa [hz,map_zero]
  simpa [hz] using hm.hasDerivAt_eq_zero (hC.hasDerivAt.clm_apply hJ)

end TruthMines.Results.StrongCosmicCensorship.Direct.Flow
