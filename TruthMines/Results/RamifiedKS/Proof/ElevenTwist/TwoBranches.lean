module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.RootGerm

/-!
# Exactly two simple mirror points on each nearby noncentral curve

The radius is fixed before choosing the parameter. All sufficiently
small nonzero parameters are covered, with no exceptional directions.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric
open scoped Topology

def TwoBranches (f : ℂ → ℂ) (R : ℝ) (b : ℂ) : Prop :=
  ∃ x ∈ ball (0:ℂ) R, ∃ y ∈ ball (0:ℂ) R, x ≠ y ∧
    deriv f x ≠ 0 ∧ deriv f y ≠ 0 ∧
    ∀ r ∈ ball (0:ℂ) R, f r = b ↔ r = x ∨ r = y

theorem distinct_square_roots {b : ℂ} (hb : b ≠ 0) :
    Complex.sqrt b ≠ -Complex.sqrt b := by
  intro h
  have hz : Complex.sqrt b = 0 := by linear_combination h/2
  exact hb (by rw [← square_sqrt b,hz]; norm_num)

theorem split_double {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : analyticOrderAt f 0 = ↑(2:ℕ)) :
    ∀ᶠ R : ℝ in 𝓝[>] 0, ∀ᶠ b : ℂ in 𝓝[≠] 0, TwoBranches f R b := by
  obtain ⟨g,hg,h₀,hd,he⟩ := square_germ hf h
  let j := hg.hasStrictDerivAt.localInverse _ _ _ hd
  have hj : AnalyticAt ℂ j 0 := h₀ ▸ hg.analyticAt_localInverse hd
  have hl : ∀ᶠ z in 𝓝 0, j (g z) = z := hg.hasStrictDerivAt.eventually_left_inverse hd
  have hr : ∀ᶠ z in 𝓝 0, g (j z) = z := by
    have hh := hg.hasStrictDerivAt.eventually_right_inverse hd
    rw [h₀] at hh
    exact hh
  have hj₀ : j 0 = 0 := by simpa only [h₀] using hl.self_of_nhds
  have hv : ∀ᶠ z in 𝓝 (0:ℂ), j (g z) = z ∧ f z = g z^2 ∧ (g z ≠ 0 → deriv f z ≠ 0) := by
    filter_upwards [hl,he,he.deriv,hg.eventually_analyticAt,hg.deriv.continuousAt.eventually_ne hd]
      with z hz hgz hzd hga hgd
    refine ⟨hz,hgz, fun hn => ?_⟩
    rw [hzd]
    change deriv (g^2) z ≠ 0
    rw [(hga.differentiableAt.hasDerivAt.pow 2).deriv]
    simp [hgd,hn]
  obtain ⟨ε,hε,hall⟩ := Metric.mem_nhds_iff.mp hv
  filter_upwards [Ioo_mem_nhdsGT hε] with R hR
  have hjR : ∀ᶠ z in 𝓝 0, j z ∈ ball (0:ℂ) R :=
    hj.continuousAt.eventually (isOpen_ball.mem_nhds (by rw [hj₀]; exact mem_ball_self hR.1))
  have hs : Tendsto Complex.sqrt (𝓝 0) (𝓝 0) := by
    simpa using (Complex.continuousAt_sqrt (z := 0) (Or.inl (by simp))).tendsto
  have hn : Tendsto (fun z => -Complex.sqrt z) (𝓝 0) (𝓝 0) := by simpa using hs.neg
  filter_upwards [self_mem_nhdsWithin, (hs.eventually (hr.and hjR)).filter_mono nhdsWithin_le_nhds,
    (hn.eventually (hr.and hjR)).filter_mono nhdsWithin_le_nhds] with b hb hp hm
  have hne : Complex.sqrt b ≠ -Complex.sqrt b := distinct_square_roots hb
  have hnp : Complex.sqrt b ≠ 0 := fun e => hne (by rw [e,neg_zero])
  have hnm := neg_ne_zero.mpr hnp
  have hall' := fun {z : ℂ} (hz : z ∈ ball (0:ℂ) R) => hall (ball_subset_ball hR.2.le hz)
  refine ⟨_,hp.2,_,hm.2,?_,(hall' hp.2).2.2 ?_,(hall' hm.2).2.2 ?_,?_⟩
  · intro h
    exact hne (hp.1.symm.trans ((congrArg g h).trans hm.1))
  · exact hp.1.symm ▸ hnp
  · exact hm.1.symm ▸ hnm
  · intro r rR
    obtain ⟨hjg,hfg,_⟩ := hall' rR
    rw [hfg,show (g r)^2 = b ↔ g r = Complex.sqrt b ∨ g r = -Complex.sqrt b from
      by rw [← sq_eq_sq_iff_eq_or_eq_neg,square_sqrt]]
    constructor
    · rintro (e|e)
      · exact .inl (hjg.symm.trans (congrArg j e))
      · exact .inr (hjg.symm.trans (congrArg j e))
    · rintro (rfl|rfl)
      · exact .inl hp.1
      · exact .inr hm.1

end Tilt

end Bend

end

end TruthMines.ElevenTwist
