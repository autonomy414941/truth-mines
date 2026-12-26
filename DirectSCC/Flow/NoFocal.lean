module

public import DirectSCC.Flow.Energy

/-! # Ruling out an interior kernel along a maximizing segment -/

@[expose] public noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.StrongCosmicCensorship.Direct.Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {B : E → Form E} {A R : Form E} {F : E → E}
  {r t : ℝ} {u v w : E}

lemma broken_deriv (l : ℝ) (ha : ∀ x y, A x y = A y x)
    {z : E} (hf : DifferentiableAt ℝ F z) (hr : R (F z) (F z) < 0)
    (hg : ∀ a : E, rayCov B F z (fderiv ℝ F z a) = A z a) :
    HasFDerivAt (energy A - rest R l ∘ F)
      (((-fderiv ℝ (rest R l) ∘ F - rayCov B F) z).comp (fderiv ℝ F z)) z := by
  have hu := ((rest_smooth l hr).differentiableAt (by simp)).hasFDerivAt.comp z hf.hasFDerivAt
  convert! (energy_deriv ha z).sub hu using 1
  ext a
  simp only [Pi.sub_apply, comp_apply, ContinuousLinearMap.comp_apply, sub_apply,
    Pi.neg_apply, neg_apply,hg]
  ring

lemma test_nofocal
    (ht : 0 < t) (htr : t < r)
    (ha : ∀ x y, A x y = A y x) (hr : ∀ x y, R x y = R y x)
    (hv : A v v < 0) (hu : R u u = A v v)
    (hB : ContDiffAt ℝ ∞ B (F (t • v)))
    (hF : ContDiffAt ℝ ∞ F (t • v))
    (hray : ∀ᶠ s in 𝓝 t, F (s • v) = (s - r) • u)
    (hn : ∀ᶠ z in 𝓝 (F (t • v)), B z z = R z)
    (hgauss : ∀ᶠ z in 𝓝 (t • v), ∀ a, rayCov B F z (fderiv ℝ F z a) = A z a)
    (hlen : ∀ᶠ z in 𝓝 (t • v),
      A z z < 0 ∧ speed A z + speed R (F z) ≤ r * speed A v)
    (hpos : ∀ a, rayCov B F (t • v) a = 0 → a ≠ 0 → 0 < B (F (t • v)) a a)
    (hk : fderiv ℝ F (t • v) w = 0) : fderiv ℝ (fderiv ℝ F) (t • v) v w = 0 := by
  let x := t • v
  let l := r * speed A v
  let W := -fderiv ℝ (rest R l)
  let H := energy A - rest R l ∘ F
  have hh : R (F (t • v)) (F (t • v)) < 0 := by
    rw [hray.self_of_nhds]
    simp only [map_smul,smul_apply,smul_eq_mul,hu]
    have := sub_neg.mpr htr
    exact mul_neg_of_neg_of_pos this (mul_pos_of_neg_of_neg this hv)
  have hs : ContDiffAt ℝ ∞ W (F x) :=
    ((rest_smooth l hh).fderiv_right (by simp)).neg
  have hc : ContinuousAt (fun z => R (F z) (F z)) x :=
    (R.continuous.continuousAt.comp hF.continuousAt).clm_apply hF.continuousAt
  have hf : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ F z :=
    ((hF.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)).eventually (by simp)).mono
      (fun z hz => hz.differentiableAt (by simp))
  have ht' : Tendsto (fun s : ℝ => s • v) (𝓝 t) (𝓝 x) :=
    (continuous_id.smul continuous_const).continuousAt
  have hW : ∀ᶠ s in 𝓝 t, W (F (s • v)) = rayCov B F (s • v) := by
    filter_upwards [gt_mem_nhds htr,hray.eventually_nhds,ht'.eventually hf,
      ht'.eventually (hF.continuousAt.eventually hn)] with s hs' he hg hc'
    have h1 : HasDerivAt (fun s : ℝ => s • v) v s := by
      simpa using (hasDerivAt_id' s).smul_const v
    have h2 : HasDerivAt (fun s : ℝ => (s-r) • u) u s := by
      simpa using ((hasDerivAt_id' s).sub_const r).smul_const u
    have hd : fderiv ℝ F (s • v) (s • v) = s • u := by
      rw [map_smul]
      exact congrArg (s • ·) ((hg.hasFDerivAt.comp_hasDerivAt s h1).unique
        (h2.congr_of_eventuallyEq he))
    exact neg_eq_iff_eq_neg.mpr (radial_rest hv hs' hr hu he.self_of_nhds hc' hd)
  have hm : ∀ᶠ s in 𝓝 t, IsLocalMax H (s • v) := by
    filter_upwards [gt_mem_nhds htr,hray, ht'.eventually hlen.eventually_nhds] with s hs' he h
    exact broken_max hv hs' hu he h
  have hd : ∀ᶠ z in 𝓝 x, HasFDerivAt H (((W ∘ F - rayCov B F) z).comp (fderiv ℝ F z)) z := by
    filter_upwards [hf, hc.eventually (gt_mem_nhds hh), hgauss] with z he h h'
    exact broken_deriv l ha he h h'
  by_contra hnz
  have hp := hpos _ (radial_perp ht hB hF hgauss hk) hnz
  exact hp.ne' (crossing_test ht hB hF hs hW hm hd hk)

end TruthMines.Results.StrongCosmicCensorship.Direct.Flow
