module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Upper tails and their inverses

These coordinates serve both the ordinary line transport and the singular gap transport.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.Quantization

def tail (f : ℝ → ℝ) (s : ℝ) := ∫ x in Ioi s, f x

theorem tail_zero (f : ℝ → ℝ) : Tendsto (tail f) atTop (𝓝 0) :=
  tendsto_integral_Ioi_zero tendsto_id

theorem tail_deriv {f : ℝ → ℝ} {a s : ℝ} (ha : a < s) (hi : IntegrableOn f (Ioi a))
    (hm : Measurable f) (hc : ContinuousAt f s) :
    HasDerivAt (tail f) (-f s) s := by
  have hd := intervalIntegral.integral_hasDerivAt_right (a := a)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mpr
      (hi.mono_set Ioc_subset_Ioi_self)) hm.stronglyMeasurable.stronglyMeasurableAtFilter hc
  refine (hd.const_sub (tail f a)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ha] with x hx
  unfold tail; rw [← intervalIntegral.integral_Ioi_sub_Ioi hi (le_of_lt hx), sub_sub_cancel]

theorem tail_deriv_all {f : ℝ → ℝ} (hi : Integrable f) (hc : Continuous f) (s : ℝ) :
    HasDerivAt (tail f) (-f s) s :=
  tail_deriv (sub_one_lt s) hi.integrableOn hc.measurable hc.continuousAt

theorem tail_pos {f : ℝ → ℝ} {s : ℝ} (hi : IntegrableOn f (Ioi s))
    (hp : ∀ x > s, 0 < f x) : 0 < tail f s := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioi
    fun x hx => (hp x hx).le) hi).mpr
  rw [inter_eq_self_of_subset_right (show Ioi s ⊆ Function.support f from
    fun x hx => (hp x hx).ne')]
  exact isOpen_Ioi.measure_pos _ nonempty_Ioi

/-- An inverse on an open range, without prescribing behavior outside that range. -/
theorem inverse_deriv {f f' : ℝ → ℝ} {U V : Set ℝ} (hu : IsOpen U) (hv : IsOpen V)
    (hc : Convex ℝ U) (hd : ∀ x ∈ U, HasDerivAt f (f' x) x)
    (hn : ∀ x ∈ U, f' x < 0) (hs : SurjOn f U V) :
    ∃ g : ℝ → ℝ, ∀ t ∈ V, g t ∈ U ∧ f (g t) = t ∧ HasDerivAt g (f' (g t))⁻¹ t := by
  have ha := strictAntiOn_of_deriv_neg hc
    (show ContinuousOn f U from fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).deriv.symm ▸ hn x (interior_subset hx))
  let g := Function.invFunOn f U
  have h1 : MapsTo g V U := hs.mapsTo_invFunOn
  have h2 : RightInvOn g f V := hs.rightInvOn_invFunOn
  refine ⟨g, fun t ht => ⟨h1 ht, h2 ht, ?_⟩⟩
  apply HasDerivAt.of_local_left_inverse _ (hd _ (h1 ht)) (hn _ (h1 ht)).ne
    (eventually_of_mem (hv.mem_nhds ht) fun _ hx => h2 hx)
  apply tendsto_order.mpr
  obtain ⟨a, b, ⟨ha', hb'⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hu.mem_nhds (h1 ht))
  constructor
  · intro l hl
    obtain ⟨m, hm, hm'⟩ := exists_between (max_lt ha' hl)
    have hmu := hsub (show m ∈ Ioo a b from ⟨(le_max_left _ _).trans_lt hm, hm'.trans hb'⟩)
    have ht' : t < f m := (h2 ht).symm.trans_lt (ha hmu (h1 ht) hm')
    filter_upwards [hv.mem_nhds ht, gt_mem_nhds ht'] with u hu' hlt
    exact ((le_max_right _ _).trans_lt hm).trans
      ((ha.lt_iff_gt (h1 hu') hmu).mp ((h2 hu').trans_lt hlt))
  · intro l hl
    obtain ⟨m, hm, hm'⟩ := exists_between (lt_min hb' hl)
    have hmu := hsub (show m ∈ Ioo a b from ⟨ha'.trans hm, hm'.trans_le (min_le_left _ _)⟩)
    have ht' : f m < t := (ha (h1 ht) hmu hm).trans_eq (h2 ht)
    filter_upwards [hv.mem_nhds ht, lt_mem_nhds ht'] with u hu' hlt
    exact ((ha.lt_iff_gt hmu (h1 hu')).mp ((show f m < u from hlt).trans_eq (h2 hu').symm)).trans
      (hm'.trans_le (min_le_right _ _))

/-- Track a sufficient condition for strictness through marginalization. -/
def Bound (P : Prop) (a b : ℝ) : Prop := a ≤ b ∧ (P → a < b)

theorem Bound.le {P : Prop} {a b : ℝ} (h : Bound P a b) : a ≤ b := h.1

theorem Bound.lt {P : Prop} {a b : ℝ} (h : Bound P a b) (hp : P) : a < b := h.2 hp

theorem Bound.trans_le {P : Prop} {a b c : ℝ} (h : Bound P a b) (h' : b ≤ c) :
    Bound P a c := ⟨h.le.trans h', fun hp => (h.lt hp).trans_le h'⟩

theorem Bound.le_trans {P : Prop} {a b c : ℝ} (h : Bound P b c) (h' : a ≤ b) :
    Bound P a c := ⟨h'.trans h.le, fun hp => h'.trans_lt (h.lt hp)⟩

theorem Bound.mul_left {P : Prop} {a b c : ℝ} (h : Bound P a b) (hc : 0 < c) :
    Bound P (c * a) (c * b) :=
  ⟨mul_le_mul_of_nonneg_left h.le hc.le, fun hp => mul_lt_mul_of_pos_left (h.lt hp) hc⟩

theorem Bound.add_left {P : Prop} {a b : ℝ} (h : Bound P a b) (c : ℝ) :
    Bound P (c + a) (c + b) :=
  ⟨add_le_add_right h.le c, fun hp => add_lt_add_right (h.lt hp) c⟩

theorem bound_of_deriv {P : Prop} {F : ℝ → ℝ} {D : Set ℝ} (hc : Convex ℝ D)
    (hd : ∀ t ∈ D, ∃ d, HasDerivAt F d t ∧ Bound P 0 d)
    {t u : ℝ} (ht : t ∈ D) (hu : u ∈ D) (hlt : t < u) : Bound P (F t) (F u) := by
  have hdiff : DifferentiableOn ℝ F D := fun x hx =>
    (hd x hx).choose_spec.1.differentiableAt.differentiableWithinAt
  have hb (x : ℝ) (hx : x ∈ interior D) : Bound P 0 (deriv F x) := by
    obtain ⟨d, h, h'⟩ := hd x (interior_subset hx)
    rwa [h.deriv]
  exact ⟨monotoneOn_of_deriv_nonneg hc hdiff.continuousOn (hdiff.mono interior_subset)
    (fun x hx => (hb x hx).le) ht hu hlt.le, fun hp =>
      strictMonoOn_of_deriv_pos hc hdiff.continuousOn (fun x hx => (hb x hx).lt hp) ht hu hlt⟩

theorem line_transport {f : ℝ → ℝ} (hf : Continuous f) (hi : Integrable f) (hp : ∀ x, 0 < f x) :
    ∃ x : ℝ → ℝ, ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt x (-(∫ z, f z) / f (x t)) t := by
  let F := ∫ z, f z
  have hF : 0 < F := integral_pos_of_integrable_nonneg_nonzero hf hi
    (fun z => (hp z).le) (hp 0).ne'
  let H := fun s => tail f s / F
  have hd (s : ℝ) (_ : s ∈ (univ : Set ℝ)) : HasDerivAt H (-f s / F) s :=
    (tail_deriv_all hi hf s).div_const _
  have hs : SurjOn H univ (Ioo 0 1) := by
    intro t ht
    have hu : Tendsto H atBot (𝓝 1) := by
      have hh : Tendsto (tail f) atBot (𝓝 F) :=
        (aecover_Ioi tendsto_id).integral_tendsto_of_countably_generated hi
      simpa only [div_self hF.ne'] using hh.div_const F
    have hl : Tendsto H atTop (𝓝 0) := by
      simpa only [zero_div] using (tail_zero f).div_const F
    obtain ⟨a, ha⟩ := (hl.eventually (gt_mem_nhds ht.1)).exists
    obtain ⟨b, hb⟩ := (hu.eventually (lt_mem_nhds ht.2)).exists
    exact isPreconnected_univ.intermediate_value (mem_univ a) (mem_univ b)
      (fun z hz => (hd z hz).continuousAt.continuousWithinAt) ⟨ha.le, hb.le⟩
  obtain ⟨x, hx⟩ := inverse_deriv isOpen_univ isOpen_Ioo convex_univ hd
    (fun s _ => div_neg_of_neg_of_pos (neg_lt_zero.mpr (hp s)) hF) hs
  refine ⟨x, fun t ht => ?_⟩
  simpa only [F, inv_neg, inv_div, div_neg, neg_div] using (hx t ht).2.2

end TruthMines.Results.Quantization
