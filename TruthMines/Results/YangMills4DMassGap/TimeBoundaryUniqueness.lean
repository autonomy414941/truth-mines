/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.ReImTopology
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Topology.Piecewise

/-! # Boundary uniqueness for the actual holomorphic time slices

The one-variable boundary step of the disjoint-support proof can
use the zero extension and Morera instead of Schwarz reflection.
The spectral condition of the smeared connected distributions must
supply these genuine analytic slices before the theorem can be applied. -/

@[expose] public section

set_option autoImplicit false

open Filter Set Complex MeasureTheory
open scoped Topology Interval

namespace TruthMines.Results.YangMills4DMassGap

noncomputable section

def upperHalf : Set ℂ := {z | 0<z.im}
def closedUpperHalf : Set ℂ := {z | 0≤z.im}
private def rightOf (M : ℝ) : Set ℂ := {z | M<z.re}
private def zeroBelow (f : ℂ→ℂ) : ℂ→ℂ :=
  fun z=>if 0≤z.im then f z else 0

private theorem zeroBelow_lower {f : ℂ→ℂ} {M : ℝ}
    (hz : ∀ x:ℝ,M<x→f x=0) {z:ℂ} (hx : M<z.re) (hy : z.im≤0) :
    zeroBelow f z=0 := by
  by_cases h : z.im=0
  · have he : z=(z.re:ℂ) := by apply Complex.ext <;> simp [h]
    rw [he]
    simpa [zeroBelow] using hz z.re hx
  · simp [zeroBelow,not_le_of_gt (lt_of_le_of_ne hy h)]

private theorem zeroBelow_continuousOn {f : ℂ→ℂ} {M : ℝ}
    (hc : ContinuousOn f closedUpperHalf) (hz : ∀ x:ℝ,M<x→f x=0) :
    ContinuousOn (zeroBelow f) (rightOf M) := by
  classical
  change ContinuousOn (closedUpperHalf.piecewise f (fun _=>0)) (rightOf M)
  have hclosed : IsClosed closedUpperHalf := isClosed_le continuous_const Complex.continuous_im
  have hlower : closure closedUpperHalfᶜ ⊆ {z : ℂ | z.im≤0} := by
    apply closure_minimal _ (isClosed_le Complex.continuous_im continuous_const)
    intro z hz'
    exact le_of_lt (lt_of_not_ge hz')
  apply ContinuousOn.piecewise
  · intro z hz'
    have hzu := frontier_subset_closure hz'.2
    have hfront : z∈frontier closedUpperHalfᶜ := by
      rw [frontier_compl]
      exact hz'.2
    have hzl := hlower (frontier_subset_closure hfront)
    rw [hclosed.closure_eq] at hzu
    have him : z.im=0 := le_antisymm hzl hzu
    have he : z=(z.re:ℂ) := by apply Complex.ext <;> simp [him]
    rw [he]
    exact hz z.re hz'.1
  · rw [hclosed.closure_eq]
    exact hc.mono inter_subset_right
  · exact continuousOn_const

private theorem clamp_vertical {f : ℂ→ℂ} {M : ℝ}
    (hc : ContinuousOn (zeroBelow f) (rightOf M))
    (hz : ∀ x:ℝ,M<x→f x=0) (x : ℝ) (hx : M<x) (a b : ℝ) :
    (∫ y in a..b, zeroBelow f ((x:ℂ)+y*I)) =
      ∫ y in max 0 a..max 0 b, zeroBelow f ((x:ℂ)+y*I) := by
  let g (y : ℝ) := zeroBelow f ((x:ℂ)+y*I)
  have hg : Continuous g := by
    apply ContinuousOn.comp_continuous hc (by fun_prop)
    intro y
    simpa [rightOf] using hx
  have h (y : ℝ) : (∫ t in 0..y, g t) = ∫ t in 0..max 0 y, g t := by
    by_cases hy : 0≤y
    · rw [max_eq_right hy]
    · rw [max_eq_left (le_of_not_ge hy),intervalIntegral.integral_same]
      rw [intervalIntegral.integral_congr (g:=fun _=>0)]
      · simp
      · intro t ht
        apply zeroBelow_lower hz
        · simpa using hx
        · have hh : t≤0 := ht.2.trans (max_eq_left (le_of_not_ge hy)).le
          simpa using hh
  have hab := intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (μ:=volume) 0 a)
    (hg.intervalIntegrable (μ:=volume) a b)
  have hcd := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ:=volume) 0 (max 0 a)) (hg.intervalIntegrable (μ:=volume) (max 0 a) (max 0 b))
  rw [h a,h b] at hab
  change (∫ y in a..b,g y) = ∫ y in max 0 a..max 0 b,g y
  linear_combination hab-hcd

private theorem clamp_horizontal {f : ℂ→ℂ} {M : ℝ}
    (hz : ∀ x:ℝ,M<x→f x=0) {a b : ℝ} (ha : M<a) (hb : M<b) (y : ℝ) :
    (∫ x in a..b, zeroBelow f ((x:ℂ)+y*I)) =
      ∫ x in a..b, zeroBelow f ((x:ℂ)+(max 0 y)*I) := by
  by_cases hy : 0≤y
  · rw [max_eq_right hy]
  · rw [max_eq_left (le_of_not_ge hy)]
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : M<x := (lt_min ha hb).trans_le hx.1
    change zeroBelow f ((x:ℂ)+y*I) = zeroBelow f ((x:ℂ)+(0:ℝ)*I)
    rw [zeroBelow_lower (z:=(x:ℂ)+y*I) hz (by simpa using hx') (by simpa using le_of_not_ge hy),
      zeroBelow_lower (z:=(x:ℂ)+(0:ℝ)*I) hz (by simpa using hx') (by simp)]

private theorem zeroBelow_differentiableOn {f : ℂ→ℂ} {M : ℝ}
    (hc : ContinuousOn f closedUpperHalf) (hd : DifferentiableOn ℂ f upperHalf)
    (hz : ∀ x:ℝ,M<x→f x=0) : DifferentiableOn ℂ (zeroBelow f) (rightOf M) := by
  have hU : IsOpen (rightOf M) := isOpen_lt continuous_const Complex.continuous_re
  have hc' := zeroBelow_continuousOn hc hz
  apply (Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).1
  refine ⟨?_,hc'⟩
  intro z w hzw
  have hz' : M<z.re := hzw (by simp [Complex.Rectangle,Complex.mem_reProdIm])
  have hw' : M<w.re := hzw (by simp [Complex.Rectangle,Complex.mem_reProdIm])
  let z' : ℂ := (z.re:ℂ)+(max 0 z.im)*I
  let w' : ℂ := (w.re:ℂ)+(max 0 w.im)*I
  have hrect : Complex.Rectangle z' w' ⊆ rightOf M := by
    intro x hx
    have hh : x.re ∈ [[z.re,w.re]] := by
      simpa [Complex.Rectangle,Complex.mem_reProdIm,z',w'] using hx.1
    exact (lt_min hz' hw').trans_le hh.1
  have hd' : DifferentiableOn ℂ (zeroBelow f)
      (Ioo (min z'.re w'.re) (max z'.re w'.re) ×ℂ
        Ioo (min z'.im w'.im) (max z'.im w'.im)) := by
    intro x hx
    have hpos : 0<x.im := (le_min (by simp [z']) (by simp [w'])).trans_lt hx.2.1
    have ho : IsOpen upperHalf := isOpen_lt continuous_const Complex.continuous_im
    have hh := hd.differentiableAt (ho.mem_nhds hpos)
    apply (hh.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [ho.mem_nhds hpos] with y hy
    change 0<y.im at hy
    simp [zeroBelow,le_of_lt hy]
  have hi := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    (zeroBelow f) z' w' (hc'.mono hrect) hd'
  rw [← add_eq_zero_iff_eq_neg,Complex.wedgeIntegral_add_wedgeIntegral_eq,
    clamp_horizontal hz hz' hw' z.im,clamp_horizontal hz hz' hw' w.im,
    clamp_vertical hc' hz w.re hw',clamp_vertical hc' hz z.re hz']
  simpa [z',w'] using hi

/-- Actual upper-half-plane boundary uniqueness; continuous boundary
values on a final real interval force the whole holomorphic function
to vanish. -/
theorem upper_halfplane_boundary_unique (f : ℂ→ℂ) (M : ℝ)
    (hc : ContinuousOn f closedUpperHalf) (hd : DifferentiableOn ℂ f upperHalf)
    (hz : ∀ x:ℝ,M<x→f x=0) :
    ∀ x:ℝ,f x=0 := by
  have hU : IsOpen (rightOf M) := isOpen_lt continuous_const Complex.continuous_re
  have hV : IsOpen upperHalf := isOpen_lt continuous_const Complex.continuous_im
  have hg := zeroBelow_differentiableOn hc hd hz
  let z₀ : ℂ := (M+1:ℝ)-I
  have hzero : zeroBelow f =ᶠ[𝓝 z₀] (fun _=>0) := by
    have hN : {z : ℂ | z.im<0} ∈ 𝓝 z₀ :=
      (isOpen_lt Complex.continuous_im continuous_const).mem_nhds (by simp [z₀])
    filter_upwards [hN] with z hz'
    simp [zeroBelow,not_le_of_gt hz']
  have hG := (hg.analyticOnNhd hU).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_re_gt M).isPreconnected (z₀:=z₀) (by simp [z₀,rightOf]) hzero
  let z₁ : ℂ := (M+1:ℝ)+I
  have hEq : f =ᶠ[𝓝 z₁] (fun _=>0) := by
    filter_upwards [hU.mem_nhds (show z₁∈rightOf M by simp [z₁,rightOf]),
      hV.mem_nhds (show z₁∈upperHalf by simp [z₁,upperHalf])] with z hzU hzV
    change 0<z.im at hzV
    simpa [zeroBelow,le_of_lt hzV] using hG hzU
  have hF := (hd.analyticOnNhd hV).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_im_gt 0).isPreconnected
    (z₀:=z₁) (by simp [z₁,upperHalf]) hEq
  have hcl : closure upperHalf=closedUpperHalf := Complex.closure_setOfPred_lt_im 0
  have hFc : EqOn f (fun _=>0) closedUpperHalf :=
    hF.of_subset_closure hc continuousOn_const (fun x hx=>show 0≤x.im from le_of_lt (show 0<x.im from hx)) (by rw [hcl])
  exact fun x=>hFc (by simp [closedUpperHalf])

/-- Iterated one-variable uniqueness on the time-difference product.
Each slice is continuous up to the real boundary and holomorphic
in the upper half-plane; the other variables remain real. -/
theorem time_product_boundary_unique {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : (ι→ℝ)→ℂ) (M : ℝ)
    (hslice : ∀ s i,∃ f : ℂ→ℂ, ContinuousOn f closedUpperHalf ∧
      DifferentiableOn ℂ f upperHalf ∧ ∀ t:ℝ, f t=H (Function.update s i t))
    (hz : ∀ s, (∀ i,M<s i)→H s=0) :
    ∀ s,H s=0 := by
  classical
  have h (A : Finset ι) : ∀ s, (∀ i∉A,M<s i)→H s=0 := by
    induction A using Finset.induction_on with
    | empty => simpa using hz
    | @insert i A hi ih =>
      intro s hs
      obtain ⟨f,hc,hd,hf⟩ := hslice s i
      have hzero (t:ℝ) (ht:M<t) : f t=0 := by
        rw [hf]
        apply ih
        intro j hj
        by_cases hij : j=i
        · subst j
          simpa using ht
        · rw [Function.update_of_ne hij]
          exact hs j (by simp [hj,hij])
      have hh := upper_halfplane_boundary_unique f M hc hd hzero (s i)
      rw [hf,Function.update_eq_self] at hh
      exact hh
  exact fun s=>h Finset.univ s (by simp)

end
end TruthMines.Results.YangMills4DMassGap