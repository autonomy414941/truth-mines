/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.HuhProjectionAreaPentagon.PlaneSlice
public import Mathlib.Analysis.Convex.Jensen

/-! Running-side envelopes of actual convex projection strips. -/

@[expose] public section

open Set MeasureTheory
open scoped Interval

namespace TruthMines.Results.HuhProjectionAreaPentagon

/-- A concave continuous profile attaining its maximum at an indicated point. -/
structure UnitPeak (f : ℝ → ℝ) (a : ℝ) : Prop where
  concave : ConcaveOn ℝ (Icc (0 : ℝ) 1) f
  continuous : ContinuousOn f (Icc (0 : ℝ) 1)
  peak_mem : a ∈ Icc (0 : ℝ) 1
  peak_max : ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ f a

def prefixPeak (f : ℝ → ℝ) (a y : ℝ) : ℝ := f (min y a)
def suffix (f : ℝ → ℝ) (a y : ℝ) : ℝ := f (max y a)

namespace UnitPeak

variable {f : ℝ → ℝ} {a : ℝ} (h : UnitPeak f a)
include h

theorem mono_left : MonotoneOn f (Icc 0 a) := by
  intro x hx y hy hxy
  have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans h.peak_mem.2⟩
  have hm := h.concave.min_le_of_mem_Icc hx' h.peak_mem (show y ∈ Icc x a from ⟨hxy,hy.2⟩)
  simpa only [min_eq_left (h.peak_max x hx')] using hm

theorem anti_right : AntitoneOn f (Icc a 1) := by
  intro x hx y hy hxy
  have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨h.peak_mem.1.trans hy.1, hy.2⟩
  have hm := h.concave.min_le_of_mem_Icc h.peak_mem hy' (show x ∈ Icc a y from ⟨hx.1,hxy⟩)
  simpa only [min_eq_right (h.peak_max y hy')] using hm

private theorem min_mem {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : min y a ∈ Icc 0 a :=
  ⟨le_min hy.1 h.peak_mem.1,min_le_right _ _⟩

private theorem max_mem {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : max y a ∈ Icc a 1 :=
  ⟨le_max_right _ _,max_le hy.2 h.peak_mem.2⟩

theorem prefix_mono : MonotoneOn (prefixPeak f a) (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  exact h.mono_left (h.min_mem hx) (h.min_mem hy) (min_le_min_right _ hxy)

theorem suffix_anti : AntitoneOn (suffix f a) (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  exact h.anti_right (h.max_mem hx) (h.max_mem hy) (max_le_max_right _ hxy)

theorem prefix_ge {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : f x ≤ prefixPeak f a x := by
  unfold prefixPeak
  rcases le_total x a with hxa | hax
  · rw [min_eq_left hxa]
  · rw [min_eq_right hax]
    exact h.peak_max x hx

theorem suffix_ge {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : f x ≤ suffix f a x := by
  unfold suffix
  rcases le_total x a with hxa | hax
  · rw [max_eq_right hxa]
    exact h.peak_max x hx
  · rw [max_eq_left hax]

private theorem min_image : (fun x : ℝ => min x a) '' Icc 0 1 = Icc 0 a := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact h.min_mem hx
  · intro x hx
    exact ⟨x, ⟨hx.1,hx.2.trans h.peak_mem.2⟩, min_eq_left hx.2⟩

private theorem max_image : (fun x : ℝ => max x a) '' Icc 0 1 = Icc a 1 := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact h.max_mem hx
  · intro x hx
    exact ⟨x, ⟨h.peak_mem.1.trans hx.1,hx.2⟩, max_eq_left hx.1⟩

theorem prefix_concave : ConcaveOn ℝ (Icc (0 : ℝ) 1) (prefixPeak f a) := by
  have hg : ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun x => min x a) :=
    (concaveOn_id (convex_Icc 0 1)).inf (concaveOn_const a (convex_Icc 0 1))
  refine ConcaveOn.comp (f := fun x : ℝ => min x a) ?_ hg ?_
  · rw [h.min_image]
    exact h.concave.subset (Icc_subset_Icc le_rfl h.peak_mem.2) (convex_Icc 0 a)
  · rw [h.min_image]
    exact h.mono_left

theorem suffix_concave : ConcaveOn ℝ (Icc (0 : ℝ) 1) (suffix f a) := by
  have hg : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun x => max x a) :=
    (convexOn_id (convex_Icc 0 1)).sup (convexOn_const a (convex_Icc 0 1))
  refine ConcaveOn.comp_convexOn (f := fun x : ℝ => max x a) ?_ hg ?_
  · rw [h.max_image]
    exact h.concave.subset (Icc_subset_Icc h.peak_mem.1 le_rfl) (convex_Icc a 1)
  · rw [h.max_image]
    exact h.anti_right

theorem prefix_continuous : ContinuousOn (prefixPeak f a) (Icc (0 : ℝ) 1) := by
  apply h.continuous.comp (continuous_id.min continuous_const).continuousOn
  exact fun x hx => Icc_subset_Icc le_rfl h.peak_mem.2 (h.min_mem hx)

theorem suffix_continuous : ContinuousOn (suffix f a) (Icc (0 : ℝ) 1) := by
  apply h.continuous.comp (continuous_id.max continuous_const).continuousOn
  exact fun x hx => Icc_subset_Icc h.peak_mem.1 le_rfl (h.max_mem hx)

theorem prefix_le_peak {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : prefixPeak f a x ≤ f a :=
  h.peak_max _ (Icc_subset_Icc le_rfl h.peak_mem.2 (h.min_mem hx))

theorem suffix_le_peak {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : suffix f a x ≤ f a :=
  h.peak_max _ (Icc_subset_Icc h.peak_mem.1 le_rfl (h.max_mem hx))

omit h in
theorem prefix_add_suffix (x : ℝ) : prefixPeak f a x + suffix f a x = f x + f a := by
  unfold prefixPeak suffix
  rcases le_total x a with hxa | hax
  · rw [min_eq_left hxa,max_eq_right hxa]
  · rw [min_eq_right hax,max_eq_left hax,add_comm (f a)]

/-- A forward slab accommodates every intervening value, even across the maximum. -/
theorem le_forward {s y t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hsy : s ≤ y) (hyt : y ≤ t) :
    f y ≤ f s + (prefixPeak f a t - prefixPeak f a s) := by
  have hy : y ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans hsy,hyt.trans ht.2⟩
  rcases le_total s a with hsa | has
  · have h1 := (h.prefix_ge hy).trans (h.prefix_mono hy ht hyt)
    have h2 : prefixPeak f a s = f s := by simp [prefixPeak,min_eq_left hsa]
    linarith
  · have h1 := h.anti_right (show s ∈ Icc a 1 from ⟨has,hs.2⟩)
        (show y ∈ Icc a 1 from ⟨has.trans hsy,hy.2⟩) hsy
    linarith [h.prefix_mono hs ht (hsy.trans hyt)]

/-- The same enclosure measured backward from the far endpoint. -/
theorem le_backward {s y t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hsy : s ≤ y) (hyt : y ≤ t) :
    f y ≤ f t + (suffix f a s - suffix f a t) := by
  have hy : y ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans hsy,hyt.trans ht.2⟩
  rcases le_total a t with hat | hta
  · have h1 := (h.suffix_ge hy).trans (h.suffix_anti hs hy hsy)
    have h2 : suffix f a t = f t := by simp [suffix,max_eq_left hat]
    linarith
  · have h1 := h.mono_left (show y ∈ Icc 0 a from ⟨hy.1,hyt.trans hta⟩)
        (show t ∈ Icc 0 a from ⟨ht.1,hta⟩) hyt
    linarith [h.suffix_anti hs ht (hsy.trans hyt)]

end UnitPeak

/-- Chosen locations of the upper and reflected-lower boundary maxima of a genuine strip. -/
structure StripEnvelope (P : Set (ℝ × ℝ)) where
  source : FullStrip P
  a : ℝ
  b : ℝ
  upper_peak : UnitPeak (stripHi P) a
  lower_peak : UnitPeak (fun x => 1 - stripLo P x) b
  upper_one : stripHi P a = 1
  lower_one : 1 - stripLo P b = 1

noncomputable def FullStrip.envelopes {P : Set (ℝ × ℝ)} (hP : FullStrip P) :
    StripEnvelope P := by
  classical
  let a := Classical.choose hP.hi_attains_one
  let b := Classical.choose hP.lo_attains_zero
  have ha := Classical.choose_spec hP.hi_attains_one
  have hb := Classical.choose_spec hP.lo_attains_zero
  refine ⟨hP,a,b,⟨hP.hi_concave,hP.hi_continuous,ha.1,?_⟩,
    ⟨(concaveOn_const 1 (convex_Icc 0 1)).sub hP.lo_convex,
      continuousOn_const.sub hP.lo_continuous,hb.1,?_⟩,ha.2,?_⟩
  · intro x hx
    rw [show stripHi P a = 1 from ha.2]
    exact (hP.hi_bounds hx).2
  · intro x hx
    rw [show stripLo P b = 0 from hb.2]
    linarith [(hP.lo_bounds hx).1]
  · rw [show stripLo P b = 0 from hb.2,sub_zero]

namespace StripEnvelope

variable {P : Set (ℝ × ℝ)} (E : StripEnvelope P)

noncomputable def forward : ℝ → ℝ := fun y =>
  prefixPeak (stripHi P) E.a y + prefixPeak (fun x => 1 - stripLo P x) E.b y - 1

noncomputable def backward : ℝ → ℝ := fun y =>
  suffix (stripHi P) E.a y + suffix (fun x => 1 - stripLo P x) E.b y - 1

noncomputable def excessForward : ℝ → ℝ := fun y => E.forward y - y
noncomputable def excessBackward : ℝ → ℝ := fun y => E.backward y - (1-y)

theorem forward_mono : MonotoneOn E.forward (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  unfold forward
  linarith [E.upper_peak.prefix_mono hx hy hxy, E.lower_peak.prefix_mono hx hy hxy]

theorem backward_anti : AntitoneOn E.backward (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  unfold backward
  linarith [E.upper_peak.suffix_anti hx hy hxy, E.lower_peak.suffix_anti hx hy hxy]

theorem forward_concave : ConcaveOn ℝ (Icc (0 : ℝ) 1) E.forward :=
  (E.upper_peak.prefix_concave.add E.lower_peak.prefix_concave).sub
    (convexOn_const 1 (convex_Icc 0 1))

theorem backward_concave : ConcaveOn ℝ (Icc (0 : ℝ) 1) E.backward :=
  (E.upper_peak.suffix_concave.add E.lower_peak.suffix_concave).sub
    (convexOn_const 1 (convex_Icc 0 1))

theorem forward_continuous : ContinuousOn E.forward (Icc (0 : ℝ) 1) :=
  (E.upper_peak.prefix_continuous.add E.lower_peak.prefix_continuous).sub continuousOn_const

theorem backward_continuous : ContinuousOn E.backward (Icc (0 : ℝ) 1) :=
  (E.upper_peak.suffix_continuous.add E.lower_peak.suffix_continuous).sub continuousOn_const

theorem forward_zero : E.forward 0 = stripWidth P 0 := by
  unfold forward prefixPeak stripWidth
  rw [min_eq_left E.upper_peak.peak_mem.1, min_eq_left E.lower_peak.peak_mem.1]
  ring

theorem forward_one : E.forward 1 = 1 := by
  unfold forward prefixPeak
  rw [min_eq_right E.upper_peak.peak_mem.2, min_eq_right E.lower_peak.peak_mem.2]
  dsimp only
  rw [E.upper_one,E.lower_one]
  norm_num

theorem backward_zero : E.backward 0 = 1 := by
  unfold backward suffix
  rw [max_eq_right E.upper_peak.peak_mem.1, max_eq_right E.lower_peak.peak_mem.1]
  dsimp only
  rw [E.upper_one,E.lower_one]
  norm_num

theorem backward_one : E.backward 1 = stripWidth P 1 := by
  unfold backward suffix stripWidth
  rw [max_eq_left E.upper_peak.peak_mem.2, max_eq_left E.lower_peak.peak_mem.2]
  ring

theorem forward_le_one {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : E.forward y ≤ 1 := by
  rw [← E.forward_one]
  exact E.forward_mono hy ⟨zero_le_one,le_rfl⟩ hy.2

theorem backward_le_one {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : E.backward y ≤ 1 := by
  rw [← E.backward_zero]
  exact E.backward_anti ⟨le_rfl,zero_le_one⟩ hy hy.1

theorem envelope_sum (y : ℝ) : E.forward y + E.backward y = stripWidth P y + 1 := by
  have h1 := UnitPeak.prefix_add_suffix (f := stripHi P) (a := E.a) y
  have h2 := UnitPeak.prefix_add_suffix (f := fun x => 1-stripLo P x) (a := E.b) y
  unfold forward backward stripWidth
  linarith [E.upper_one,E.lower_one]

theorem excess_sum : (fun y => E.excessForward y + E.excessBackward y) = stripWidth P := by
  funext y
  unfold excessForward excessBackward
  linarith [E.envelope_sum y]

theorem excessForward_concave : ConcaveOn ℝ (Icc (0 : ℝ) 1) E.excessForward :=
  E.forward_concave.sub (convexOn_id (convex_Icc 0 1))

theorem excessBackward_concave : ConcaveOn ℝ (Icc (0 : ℝ) 1) E.excessBackward :=
  E.backward_concave.sub ((convexOn_const 1 (convex_Icc 0 1)).sub
    (concaveOn_id (convex_Icc 0 1)))

theorem excessForward_continuous : ContinuousOn E.excessForward (Icc (0 : ℝ) 1) :=
  E.forward_continuous.sub continuous_id.continuousOn

theorem excessBackward_continuous : ContinuousOn E.excessBackward (Icc (0 : ℝ) 1) :=
  E.backward_continuous.sub (continuous_const.sub continuous_id).continuousOn

theorem excessForward_nonneg {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    0 ≤ E.excessForward y := by
  have h := concave_chord_le E.forward_concave (a := 0) (b := 1) le_rfl le_rfl hy.1 hy.2 zero_lt_one
  rw [E.forward_zero,E.forward_one] at h
  have hm := mul_nonneg (sub_nonneg.mpr hy.2) (E.source.width_nonneg (y := 0) ⟨le_rfl,zero_le_one⟩)
  unfold excessForward
  norm_num at h
  linarith

theorem excessBackward_nonneg {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    0 ≤ E.excessBackward y := by
  have h := concave_chord_le E.backward_concave (a := 0) (b := 1) le_rfl le_rfl hy.1 hy.2 zero_lt_one
  rw [E.backward_zero,E.backward_one] at h
  have hm := mul_nonneg hy.1 (E.source.width_nonneg (y := 1) ⟨zero_le_one,le_rfl⟩)
  unfold excessBackward
  norm_num at h
  linarith

theorem excessForward_cap {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    E.excessForward y ≤ 1-y := by
  unfold excessForward
  linarith [E.forward_le_one hy]

theorem excessBackward_cap {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    E.excessBackward y ≤ y := by
  unfold excessBackward
  linarith [E.backward_le_one hy]

theorem excessForward_one : E.excessForward 1 = 0 := by
  simp [excessForward,E.forward_one]

theorem excessBackward_zero : E.excessBackward 0 = 0 := by
  simp [excessBackward,E.backward_zero]

theorem mass_eq : unitMass E.excessForward + unitMass E.excessBackward = unitMass (stripWidth P) := by
  unfold unitMass
  rw [← intervalIntegral.integral_add
      (E.excessForward_continuous.intervalIntegrable_of_Icc zero_le_one)
      (E.excessBackward_continuous.intervalIntegrable_of_Icc zero_le_one), E.excess_sum]

end StripEnvelope

end TruthMines.Results.HuhProjectionAreaPentagon
