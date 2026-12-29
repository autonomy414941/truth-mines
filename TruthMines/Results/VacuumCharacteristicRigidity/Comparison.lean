module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One-sided comparison for rays of arbitrary length -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace TruthMines.Results.VacuumCharacteristicRigidity

/-- Bounds on every derivative of a real function on an interval
give the corresponding two-point estimate. -/
theorem one_sided {s t : ℝ} (hst : s ≤ t) {f : ℝ → ℝ} {k : ℝ}
    (h : ∀ u ∈ Icc s t, ∃ a, HasDerivAt f a u ∧ a ≤ k) :
    f t - f s ≤ k*(t-s) := by
  rcases hst.eq_or_lt with rfl|hh
  · simp
  obtain ⟨u,hu,hv⟩ := exists_deriv_eq_slope f hh
    (fun x hx => (h x hx).choose_spec.1.continuousAt.continuousWithinAt)
    (fun x hx => (h x (Ioo_subset_Icc_self hx)).choose_spec.1.differentiableAt.differentiableWithinAt)
  obtain ⟨v,he,hle⟩ := h u (Ioo_subset_Icc_self hu)
  rw [he.deriv] at hv
  exact (div_le_iff₀ (sub_pos.mpr hh)).mp (hv ▸ hle)

theorem two_sided {s t : ℝ} (hst : s ≤ t) {f : ℝ → ℝ} {k : ℝ}
    (h : ∀ u ∈ Icc s t, ∃ a, HasDerivAt f a u ∧ |a| ≤ k) :
    |f t - f s| ≤ k*(t-s) := by
  apply abs_sub_le_iff.mpr
  constructor
  · exact one_sided hst fun x hx => by
      obtain ⟨v,hv,hle⟩ := h x hx
      exact ⟨v,hv,(le_abs_self _).trans hle⟩
  · have hh : (-f) t - (-f) s ≤ k*(t-s) := one_sided hst fun x hx => by
      obtain ⟨v,hv,hle⟩ := h x hx
      exact ⟨-v,hv.neg,(neg_le_abs _).trans hle⟩
    simpa [sub_eq_add_neg,add_comm] using hh

theorem from_face {s : ℝ} (hs : s < 1) {f : ℝ → ℝ} {k : ℝ}
    (hf : Tendsto f (𝓝[<] 1) (𝓝 0))
    (hd : ∀ t ∈ Ico s 1, ∃ v, HasDerivAt f v t ∧ |v| ≤ k) :
    |f s| ≤ k*(1-s) := by
  have e : ∀ᶠ t in 𝓝[<] (1:ℝ), |f t - f s| ≤ k*(t-s) := by
    filter_upwards [Ioo_mem_nhdsLT hs] with t ht
    exact two_sided ht.1.le fun u hu => hd u ⟨hu.1,hu.2.trans_lt ht.2⟩
  have l := (hf.sub (tendsto_const_nhds (x := f s))).abs
  have r : Tendsto (fun t => k*(t-s)) (𝓝[<] (1:ℝ)) (𝓝 (k*(1-s))) :=
    (tendsto_const_nhds (x := k)).mul
    ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).sub (tendsto_const_nhds (x := s)))
  simpa using le_of_tendsto_of_tendsto l r e

/-- A positive violation with derivative at least 1/16 of its size
grows at least linearly to the end. No sign is required outside the
violation set. -/
theorem grow_to_end {s : ℝ} (hs : 0 ≤ s) {f : ℝ → ℝ} (h0 : 0 < f 0)
    (h : ∀ t ∈ Icc 0 s, ∃ a, HasDerivAt f a t ∧ (0 < f t → f t ≤ 16*a)) :
    f 0 + f 0/32*s ≤ f s := by
  let g (x : ℝ) := f x - f 0/32*x
  have hg {t v : ℝ} (ht : HasDerivAt f v t) :
      HasDerivAt g (v - f 0/32) t := by
    simpa only [mul_one] using! ht.sub ((hasDerivAt_id' t).const_mul (f 0/32))
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hs)
    (show ContinuousOn g (Icc 0 s) from fun t ht =>
      (hg (h t ht).choose_spec.1).continuousAt.continuousWithinAt)
  have hle := hmax (left_mem_Icc.mpr hs)
  have li : f 0 ≤ f t - f 0/32*t := by simpa [g] using hle
  suffices t = s by rw [this] at li; linarith
  by_contra hn
  have hlt := lt_of_le_of_ne ht.2 hn
  obtain ⟨a,ha,hpos⟩ := h t ht
  have h1 : f 0 ≤ f t := by linarith [mul_nonneg (by positivity : 0 ≤ f 0/32) ht.1]
  have h2 : 0 < a - f 0/32 := by linarith [hpos (h0.trans_le h1)]
  have h3 := (hg ha).tendsto_slope_zero_right.eventually (lt_mem_nhds h2)
  obtain ⟨u,hu,hq⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (sub_pos.mpr hlt))).and h3).exists
  have hp : 0 < u⁻¹ * (g (t+u) - g t) := hq
  have hn' : g (t+u) ≤ g t := hmax (show t+u ∈ Icc 0 s by
    exact ⟨add_nonneg ht.1 hu.1.le,by linarith [hu.2]⟩)
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos
    (inv_nonneg.mpr hu.1.le) (sub_nonpos.mpr hn'))) hp

end TruthMines.Results.VacuumCharacteristicRigidity
