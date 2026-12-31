/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativePolarGeodesicEstimates
import all TruthMines.Results.KerrDeSitterUniqueness.NativePolarGeodesicEstimates
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! # Polar endpoint geometry for arbitrary Euclidean unit-speed geodesics -/

@[expose] public noncomputable section

open Set Filter Metric
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative

namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

local notation "Plane" => ℝ × ℝ

/-- A geodesic cannot have an interior local maximum of its positive
transverse coordinate in the small collar. -/
theorem polarGeodesic_no_radial_maximum {H : Plane → ℝ} {a b η c C B l r : ℝ}
    (h : PolarCollarBounds H a b η c C B) {γ : ℝ → Plane}
    (geo : PolarUnitGeodesicOn H γ (Ioo l r))
    (hin : ∀ t ∈ Ioo l r, γ t ∈ Icc a b ×ˢ Ioo 0 η)
    {t : ℝ} (ht : t ∈ Ioo l r) : ¬ IsLocalMax (fun s => (γ s).2) t := by
  intro hm
  have dt : (deriv γ t).2 = 0 := by
    rw [← (polar_hasDerivAt_snd ((geo.smooth t ht).differentiableAt (by simp)).hasDerivAt).deriv]
    exact hm.deriv_eq_zero
  have hw : ∀ᶠ z in 𝓝[>] t, z ∈ Ioo t r :=
    inter_mem self_mem_nhdsWithin ((eventually_lt_nhds ht.2).filter_mono nhdsWithin_le_nhds)
  have hm' : ∀ᶠ z in 𝓝[>] t, (γ z).2 ≤ (γ t).2 := hm.filter_mono nhdsWithin_le_nhds
  have hnear := hw.and hm'
  obtain ⟨z,hz,hz'⟩ := hnear.exists
  have hsub : Icc t z ⊆ Ioo l r := fun s hs =>
    ⟨ht.1.trans_le hs.1,hs.2.trans_lt hz.2⟩
  have hmono : StrictMonoOn (fun s => (γ s).2) (Icc t z) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc t z)
    · intro s hs
      exact ((geo.smooth s (hsub hs)).continuousAt.snd).continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hsi : s ∈ Ioo l r := hsub (Ioo_subset_Icc_self hs)
      have D := polarGeodesic_radial_product_difference h geo hin ht hsi hs.1.le
      rw [dt,mul_zero,sub_zero] at D
      have hp : 0 < (γ s).2 := (hin s hsi).2.1
      have hd : 0 < (deriv γ s).2 := pos_of_mul_pos_right
        ((half_pos (sub_pos.mpr hs.1)).trans_le D) hp.le
      rw [(polar_hasDerivAt_snd ((geo.smooth s hsi).differentiableAt (by simp)).hasDerivAt).deriv]
      exact hd
  exact (hmono (left_mem_Icc.mpr hz.1.le) (right_mem_Icc.mpr hz.1.le) hz.1).not_ge hz'

private theorem polar_endpoint_small {f g : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hg : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 0))
    (hb : ∀ t ∈ Ioo 0 δ, |f t| ≤ g t) :
    Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro eps he
  have win : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 δ :=
    inter_mem self_mem_nhdsWithin ((eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds)
  filter_upwards [win,hg.eventually (eventually_lt_nhds he)] with t ht hb'
  rw [Real.dist_eq,sub_zero]
  exact (hb t ht).trans_lt hb'

private theorem polar_monotone_from_endpoint {f : ℝ → ℝ} {δ : ℝ} (_hδ : 0 < δ)
    (hf : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0))
    (hd : ∀ t ∈ Ioo 0 δ, ∃ D ≥ 0, HasDerivAt f D t) :
    ∀ t ∈ Ioo 0 δ, 0 ≤ f t := by
  have hm : MonotoneOn f (Ioo 0 δ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 δ)
    · intro z hz
      obtain ⟨_,_,h⟩ := hd z hz
      exact h.continuousAt.continuousWithinAt
    · intro z hz
      obtain ⟨_,_,h⟩ := hd z (interior_subset hz)
      exact h.differentiableAt.differentiableWithinAt
    · intro z hz
      obtain ⟨D,Db,h⟩ := hd z (interior_subset hz)
      rw [h.deriv]
      exact Db
  intro t ht
  have win : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioo 0 t :=
    inter_mem self_mem_nhdsWithin ((eventually_lt_nhds ht.1).filter_mono nhdsWithin_le_nhds)
  exact le_of_tendsto hf (win.mono fun s hs =>
    hm ⟨hs.1,hs.2.trans ht.2⟩ ht hs.2.le)

/-- The true endpoint estimates in Euclidean arclength. A branch reaching
the axis has strictly positive transverse speed, longitudinal momentum of
order y², longitudinal speed of order y, and a genuine axis endpoint. -/
theorem polarGeodesic_axis_endpoint {H : Plane → ℝ} {a b η c C B δ : ℝ}
    (h : PolarCollarBounds H a b η c C B) (hδ : 0 < δ)
    (hH : ContDiff ℝ ∞ H) {γ : ℝ → Plane}
    (geo : PolarUnitGeodesicOn H γ (Ioo 0 δ))
    (hin : ∀ t ∈ Ioo 0 δ, γ t ∈ Icc a b ×ˢ Ioo 0 η)
    (limY : Tendsto (fun t => (γ t).2) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    ∃ x₀ ∈ Icc a b, Tendsto (fun t => (γ t).1) (𝓝[>] (0:ℝ)) (𝓝 x₀) ∧
      ∀ t ∈ Ioo 0 δ, (γ t).2 ≤ t ∧ 1/2 ≤ (deriv γ t).2 ∧
      |polarGeodesicWeight H (γ t)*(deriv γ t).1| ≤ B*(γ t).2^2 ∧
      |(deriv γ t).1| ≤ (B/c)*(γ t).2 := by
  let x := fun t => (γ t).1
  let y := fun t => (γ t).2
  let dx := fun t => (deriv γ t).1
  let dy := fun t => (deriv γ t).2
  let P := fun t => polarGeodesicWeight H (γ t) * dx t
  have xd (t : ℝ)(ht : t ∈ Ioo 0 δ) : HasDerivAt x (dx t) t :=
    polar_hasDerivAt_fst ((geo.smooth t ht).differentiableAt (by simp)).hasDerivAt
  have yd (t : ℝ)(ht : t ∈ Ioo 0 δ) : HasDerivAt y (dy t) t :=
    polar_hasDerivAt_snd ((geo.smooth t ht).differentiableAt (by simp)).hasDerivAt
  have h0 (t : ℝ)(ht : t ∈ Ioo 0 δ) : γ t ∈ Icc a b ×ˢ Icc 0 η :=
    ⟨(hin t ht).1,Ioo_subset_Icc_self (hin t ht).2⟩
  have py (t : ℝ)(ht : t ∈ Ioo 0 δ) : 0 < y t := (hin t ht).2.1
  have yl : ∀ t ∈ Ioo 0 δ, y t ≤ t := by
    have hle := slope_bound_from_collapsed_endpoint hδ zero_le_one yd
      (fun t ht => polar_dy_bound geo ht) limY
    intro t ht
    simpa [abs_of_pos (py t ht)] using hle t ht
  have limR : Tendsto (fun t => y t*dy t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply polar_endpoint_small hδ limY
    intro t ht
    rw [abs_mul,abs_of_pos (py t ht)]
    simpa using mul_le_mul_of_nonneg_left (polar_dy_bound geo ht) (py t ht).le
  have rad (t : ℝ)(ht : t ∈ Ioo 0 δ) : t/2 ≤ y t*dy t := by
    have win : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioo 0 t :=
      inter_mem self_mem_nhdsWithin ((eventually_lt_nhds ht.1).filter_mono nhdsWithin_le_nhds)
    have L : Tendsto (fun s : ℝ => (t-s)/2) (𝓝[>] (0:ℝ)) (𝓝 (t/2)) := by
      have hc : Continuous (fun s : ℝ => (t-s)/2) := (continuous_const.sub continuous_id).div_const 2
      simpa using (hc.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
    have R : Tendsto (fun s : ℝ => y t*dy t-y s*dy s) (𝓝[>] (0:ℝ)) (𝓝 (y t*dy t)) := by
      simpa using tendsto_const_nhds.sub limR
    exact le_of_tendsto_of_tendsto L R (win.mono fun s hs =>
      polarGeodesic_radial_product_difference h geo hin ⟨hs.1,hs.2.trans ht.2⟩ ht hs.2.le)
  have dys (t : ℝ)(ht : t ∈ Ioo 0 δ) : 1/2 ≤ dy t := by
    have hh := rad t ht
    have hy := yl t ht
    by_contra! neg
    have A := mul_lt_mul_of_pos_left neg (py t ht)
    linarith
  have PD (t : ℝ)(ht : t ∈ Ioo 0 δ) :
      HasDerivAt P (y t * orbitD 0 H (γ t)) t :=
    polarGeodesic_momentum hH geo ht (py t ht) (h.c_pos.trans_le (h.lower _ (h0 t ht)))
  have limP : Tendsto P (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have l : Tendsto (fun t => C*y t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [mul_zero] using limY.const_mul C
    apply polar_endpoint_small hδ l
    intro t ht
    have Hp := h.c_pos.trans_le (h.lower _ (h0 t ht))
    have Wp : 0 < polarGeodesicWeight H (γ t) := mul_pos (py t ht) Hp
    rw [show P t = polarGeodesicWeight H (γ t)*dx t from rfl,abs_mul,abs_of_pos Wp]
    calc
      polarGeodesicWeight H (γ t)*|dx t| ≤ polarGeodesicWeight H (γ t)*1 :=
        mul_le_mul_of_nonneg_left (polar_dx_bound geo ht) Wp.le
      _ ≤ C*y t := by
        rw [mul_one,polarGeodesicWeight,mul_comm C]
        exact mul_le_mul_of_nonneg_left (h.upper _ (h0 t ht)) (py t ht).le
  have limSq : Tendsto (fun t => B*(y t)^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [zero_pow (by decide:2≠0),mul_zero] using (limY.pow 2).const_mul B
  have plus : ∀ t ∈ Ioo 0 δ, 0 ≤ B*(y t)^2+P t := by
    apply polar_monotone_from_endpoint hδ
    · simpa only [add_zero] using limSq.add limP
    intro t ht
    refine ⟨B*(2*y t*dy t)+y t*orbitD 0 H (γ t),?_,?_⟩
    · have S := h.source _ (h0 t ht)
      have A : B ≤ B*(2*dy t) := by
        have hh := mul_le_mul_of_nonneg_left (dys t ht) h.B_nonneg
        linarith
      have T := mul_le_mul_of_nonneg_left (neg_le_of_abs_le S) (py t ht).le
      have U := mul_le_mul_of_nonneg_left A (py t ht).le
      nlinarith only [T,U]
    · convert (((yd t ht).pow 2).const_mul B).add (PD t ht) using 1
      ring
  have minus : ∀ t ∈ Ioo 0 δ, 0 ≤ B*(y t)^2-P t := by
    apply polar_monotone_from_endpoint hδ
    · simpa only [sub_zero] using limSq.sub limP
    intro t ht
    refine ⟨B*(2*y t*dy t)-y t*orbitD 0 H (γ t),?_,?_⟩
    · have S := h.source _ (h0 t ht)
      have A : B ≤ B*(2*dy t) := by
        have hh := mul_le_mul_of_nonneg_left (dys t ht) h.B_nonneg
        linarith
      have T := mul_le_mul_of_nonneg_left (le_of_abs_le S) (py t ht).le
      have U := mul_le_mul_of_nonneg_left A (py t ht).le
      nlinarith only [T,U]
    · convert (((yd t ht).pow 2).const_mul B).sub (PD t ht) using 1
      ring
  obtain ⟨x₀,xlim⟩ := axis_longitudinal_has_limit hδ zero_le_one xd
    (fun t ht => polar_dx_bound geo ht)
  have win : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 δ :=
    inter_mem self_mem_nhdsWithin ((eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds)
  have xmem : x₀ ∈ Icc a b := isClosed_Icc.mem_of_tendsto xlim
    (win.mono fun t ht => (hin t ht).1)
  refine ⟨x₀,xmem,xlim,fun t ht=>⟨yl t ht,dys t ht,?_ ,?_⟩⟩
  · exact abs_le.mpr ⟨by linarith [plus t ht],by linarith [minus t ht]⟩
  · have hm : |P t| ≤ B*(y t)^2 :=
      abs_le.mpr ⟨by linarith [plus t ht],by linarith [minus t ht]⟩
    have Hp : 0 < H (γ t) := h.c_pos.trans_le (h.lower _ (h0 t ht))
    have Wp : 0 < polarGeodesicWeight H (γ t) := mul_pos (py t ht) Hp
    rw [show P t = polarGeodesicWeight H (γ t)*dx t from rfl,abs_mul,abs_of_pos Wp] at hm
    have hlo : c*y t ≤ polarGeodesicWeight H (γ t) := by
      dsimp [polarGeodesicWeight,y]; rw [mul_comm c]
      exact mul_le_mul_of_nonneg_left (h.lower _ (h0 t ht)) (py t ht).le
    have F := (mul_le_mul_of_nonneg_right hlo (abs_nonneg (dx t))).trans hm
    have K : c*|dx t| ≤ B*y t := by
      apply (le_of_mul_le_mul_left ?_ (py t ht))
      nlinarith only [F]
    change |dx t| ≤ B/c*y t
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ h.c_pos).2 (by nlinarith only [K])

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
