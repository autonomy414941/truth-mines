/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.HuhProjectionAreaPentagon.EnvelopeConcavity
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Actual vertical intervals of a compact convex planar projection. -/

@[expose] public section

open Set MeasureTheory Filter
open scoped Topology Interval

namespace TruthMines.Results.HuhProjectionAreaPentagon

/-- A compact convex planar set whose two coordinate images are the closed unit interval. -/
structure FullStrip (P : Set (ℝ × ℝ)) : Prop where
  compact : IsCompact P
  convex : Convex ℝ P
  fst_image : Prod.fst '' P = Icc (0 : ℝ) 1
  snd_image : Prod.snd '' P = Icc (0 : ℝ) 1

/-- Slice over its first coordinate, with the actual second coordinate as variable. -/
def stripSlice (P : Set (ℝ × ℝ)) (y : ℝ) : Set ℝ := {x | (y, x) ∈ P}

noncomputable def stripLo (P : Set (ℝ × ℝ)) (y : ℝ) : ℝ := sInf (stripSlice P y)
noncomputable def stripHi (P : Set (ℝ × ℝ)) (y : ℝ) : ℝ := sSup (stripSlice P y)
noncomputable def stripWidth (P : Set (ℝ × ℝ)) (y : ℝ) : ℝ := stripHi P y - stripLo P y

namespace FullStrip

variable {P : Set (ℝ × ℝ)} (hP : FullStrip P)
include hP

theorem mem_fst {p : ℝ × ℝ} (hp : p ∈ P) : p.1 ∈ Icc (0 : ℝ) 1 := by
  rw [← hP.fst_image]
  exact ⟨p, hp, rfl⟩

theorem mem_snd {p : ℝ × ℝ} (hp : p ∈ P) : p.2 ∈ Icc (0 : ℝ) 1 := by
  rw [← hP.snd_image]
  exact ⟨p, hp, rfl⟩

theorem slice_subset (y : ℝ) : stripSlice P y ⊆ Icc (0 : ℝ) 1 :=
  fun _ hx => hP.mem_snd hx

theorem slice_nonempty {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    (stripSlice P y).Nonempty := by
  rw [← hP.fst_image] at hy
  obtain ⟨p, hp, rfl⟩ := hy
  exact ⟨p.2, hp⟩

theorem slice_compact (y : ℝ) : IsCompact (stripSlice P y) :=
  isCompact_Icc.of_isClosed_subset
    (hP.compact.isClosed.preimage (continuous_const.prodMk continuous_id)) (hP.slice_subset y)

theorem slice_convex (y : ℝ) : Convex ℝ (stripSlice P y) := by
  intro a ha b hb r s hr hs hrs
  have h := hP.convex (show (y,a) ∈ P from ha) (show (y,b) ∈ P from hb) hr hs hrs
  change (r * y + s * y, r * a + s * b) ∈ P at h
  rw [← add_mul, hrs, one_mul] at h
  exact h

theorem lo_mem {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : stripLo P y ∈ stripSlice P y :=
  (hP.slice_compact y).sInf_mem (hP.slice_nonempty hy)

theorem hi_mem {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : stripHi P y ∈ stripSlice P y :=
  (hP.slice_compact y).sSup_mem (hP.slice_nonempty hy)

theorem lo_le {y x : ℝ} (hx : x ∈ stripSlice P y) : stripLo P y ≤ x :=
  csInf_le (hP.slice_compact y).bddBelow hx

theorem le_hi {y x : ℝ} (hx : x ∈ stripSlice P y) : x ≤ stripHi P y :=
  le_csSup (hP.slice_compact y).bddAbove hx

theorem lo_bounds {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : stripLo P y ∈ Icc (0 : ℝ) 1 :=
  hP.slice_subset y (hP.lo_mem hy)

theorem hi_bounds {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : stripHi P y ∈ Icc (0 : ℝ) 1 :=
  hP.slice_subset y (hP.hi_mem hy)

theorem lo_le_hi {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : stripLo P y ≤ stripHi P y :=
  hP.lo_le (hP.hi_mem hy)

theorem width_nonneg {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : 0 ≤ stripWidth P y :=
  sub_nonneg.mpr (hP.lo_le_hi hy)

theorem width_le_one {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : stripWidth P y ≤ 1 := by
  unfold stripWidth
  linarith [(hP.lo_bounds hy).1,(hP.hi_bounds hy).2]

theorem slice_eq_Icc {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    stripSlice P y = Icc (stripLo P y) (stripHi P y) := by
  apply Subset.antisymm
  · intro x hx
    exact ⟨hP.lo_le hx, hP.le_hi hx⟩
  · exact (hP.slice_convex y).ordConnected.out (hP.lo_mem hy) (hP.hi_mem hy)

theorem slice_empty {y : ℝ} (hy : y ∉ Icc (0 : ℝ) 1) : stripSlice P y = ∅ := by
  ext x
  exact ⟨fun hx => (hy (hP.mem_fst hx)).elim, False.elim⟩

theorem lo_convex : ConvexOn ℝ (Icc (0 : ℝ) 1) (stripLo P) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro y hy z hz a b ha hb hab
  have h := hP.convex (show (y,stripLo P y) ∈ P from hP.lo_mem hy)
    (show (z,stripLo P z) ∈ P from hP.lo_mem hz) ha hb hab
  exact hP.lo_le (show (a • stripLo P y + b • stripLo P z) ∈ stripSlice P (a • y + b • z) from h)

theorem hi_concave : ConcaveOn ℝ (Icc (0 : ℝ) 1) (stripHi P) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro y hy z hz a b ha hb hab
  have h := hP.convex (show (y,stripHi P y) ∈ P from hP.hi_mem hy)
    (show (z,stripHi P z) ∈ P from hP.hi_mem hz) ha hb hab
  exact hP.le_hi (show (a • stripHi P y + b • stripHi P z) ∈ stripSlice P (a • y + b • z) from h)

theorem width_concave : ConcaveOn ℝ (Icc (0 : ℝ) 1) (stripWidth P) :=
  hP.hi_concave.sub hP.lo_convex

theorem lo_attains_zero : ∃ y ∈ Icc (0 : ℝ) 1, stripLo P y = 0 := by
  have h : (0 : ℝ) ∈ Prod.snd '' P := by rw [hP.snd_image]; exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨p,hp,hp0⟩ := h
  refine ⟨p.1, hP.mem_fst hp, ?_⟩
  exact le_antisymm (hp0 ▸ hP.lo_le hp) (hP.lo_bounds (hP.mem_fst hp)).1

theorem hi_attains_one : ∃ y ∈ Icc (0 : ℝ) 1, stripHi P y = 1 := by
  have h : (1 : ℝ) ∈ Prod.snd '' P := by rw [hP.snd_image]; exact ⟨zero_le_one, le_rfl⟩
  obtain ⟨p,hp,hp1⟩ := h
  refine ⟨p.1, hP.mem_fst hp, ?_⟩
  exact le_antisymm (hP.hi_bounds (hP.mem_fst hp)).2 (hp1 ▸ hP.le_hi hp)

theorem hi_usc : UpperSemicontinuousOn (stripHi P) (Icc (0 : ℝ) 1) := by
  rw [upperSemicontinuousOn_iff_preimage_Ici]
  intro c
  let V : Set ℝ := Prod.fst '' (P ∩ {p : ℝ × ℝ | c ≤ p.2})
  have hV : IsCompact V :=
    (hP.compact.inter_right (isClosed_le continuous_const continuous_snd)).image continuous_fst
  refine ⟨V, hV.isClosed, ?_⟩
  ext y
  change (y ∈ Icc (0 : ℝ) 1 ∧ c ≤ stripHi P y) ↔ (y ∈ Icc (0 : ℝ) 1 ∧ y ∈ V)
  constructor
  · rintro ⟨hy,hc⟩
    exact ⟨hy, ⟨(y, stripHi P y), ⟨hP.hi_mem hy, hc⟩, rfl⟩⟩
  · rintro ⟨hy, p, ⟨hp,hpc⟩, rfl⟩
    exact ⟨hy, hpc.trans (hP.le_hi hp)⟩

theorem neg_lo_usc : UpperSemicontinuousOn (fun y => -stripLo P y) (Icc (0 : ℝ) 1) := by
  rw [upperSemicontinuousOn_iff_preimage_Ici]
  intro c
  let V : Set ℝ := Prod.fst '' (P ∩ {p : ℝ × ℝ | p.2 ≤ -c})
  have hV : IsCompact V :=
    (hP.compact.inter_right (isClosed_le continuous_snd continuous_const)).image continuous_fst
  refine ⟨V, hV.isClosed, ?_⟩
  ext y
  change (y ∈ Icc (0 : ℝ) 1 ∧ c ≤ -stripLo P y) ↔ (y ∈ Icc (0 : ℝ) 1 ∧ y ∈ V)
  constructor
  · rintro ⟨hy,hc⟩
    exact ⟨hy, ⟨(y, stripLo P y), ⟨hP.lo_mem hy, show stripLo P y ≤ -c by linarith⟩, rfl⟩⟩
  · rintro ⟨hy,p,⟨hp,hpc⟩,rfl⟩
    change p.2 ≤ -c at hpc
    exact ⟨hy, by linarith [hP.lo_le (show p.2 ∈ stripSlice P p.1 from hp)]⟩

end FullStrip

private theorem concave_usc_continuous {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Icc (0 : ℝ) 1) f) (hu : UpperSemicontinuousOn f (Icc (0 : ℝ) 1)) :
    ContinuousOn f (Icc (0 : ℝ) 1) := by
  rw [continuousOn_iff_lower_upperSemicontinuousOn]
  refine ⟨?_, hu⟩
  let g : ℝ → ℝ := fun y => (1-y) * f 0 + y * f 1
  have hg : Continuous g := by fun_prop
  have hgf : ∀ y ∈ Icc (0 : ℝ) 1, g y ≤ f y := fun y hy => by
    simpa [g] using concave_chord_le hf (a := 0) (b := 1) le_rfl le_rfl hy.1 hy.2 zero_lt_one
  intro x hx
  by_cases he : x = 0 ∨ x = 1
  · have hgx : g x = f x := by rcases he with rfl | rfl <;> simp [g]
    change LowerSemicontinuousWithinAt f (Icc (0 : ℝ) 1) x
    rw [lowerSemicontinuousWithinAt_iff]
    intro r hr
    have hgl : LowerSemicontinuousWithinAt g (Icc (0 : ℝ) 1) x :=
      hg.continuousAt.continuousWithinAt.lowerSemicontinuousWithinAt
    have hlt := hgl r (by change r < g x; rw [hgx]; exact hr)
    filter_upwards [hlt, self_mem_nhdsWithin] with y hy hyS
    exact hy.trans_le (hgf y hyS)
  · have hx' : x ∈ interior (Icc (0 : ℝ) 1) := by
      rw [interior_Icc]
      exact ⟨lt_of_le_of_ne hx.1 (fun h => he (Or.inl h.symm)),
        lt_of_le_of_ne hx.2 (fun h => he (Or.inr h))⟩
    exact (hf.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hx')).continuousWithinAt.lowerSemicontinuousWithinAt

namespace FullStrip

variable {P : Set (ℝ × ℝ)} (hP : FullStrip P)
include hP

theorem hi_continuous : ContinuousOn (stripHi P) (Icc (0 : ℝ) 1) :=
  concave_usc_continuous hP.hi_concave hP.hi_usc

theorem lo_continuous : ContinuousOn (stripLo P) (Icc (0 : ℝ) 1) := by
  have h := concave_usc_continuous hP.lo_convex.neg hP.neg_lo_usc
  simpa only [Pi.neg_apply, neg_neg] using h.neg

theorem width_continuous : ContinuousOn (stripWidth P) (Icc (0 : ℝ) 1) :=
  hP.hi_continuous.sub hP.lo_continuous

theorem area_eq_width_mass : (volume P).toReal = unitMass (stripWidth P) := by
  change ((volume : Measure ℝ).prod volume P).toReal = _
  rw [Measure.prod_apply hP.compact.measurableSet]
  have hslice : (fun y : ℝ => volume (Prod.mk y ⁻¹' P)) =
      (Icc (0 : ℝ) 1).indicator (fun y => ENNReal.ofReal (stripWidth P y)) := by
    funext y
    change volume (stripSlice P y) = _
    by_cases hy : y ∈ Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hy, hP.slice_eq_Icc hy, Real.volume_Icc]
      rfl
    · rw [Set.indicator_of_notMem hy, hP.slice_empty hy, measure_empty]
  rw [hslice, lintegral_indicator measurableSet_Icc]
  have hmeas : AEStronglyMeasurable (stripWidth P) (volume.restrict (Icc (0 : ℝ) 1)) :=
    (hP.width_continuous.integrableOn_Icc).aestronglyMeasurable
  have hnon : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] stripWidth P := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact hP.width_nonneg hy
  rw [← integral_eq_lintegral_of_nonneg_ae hnon hmeas, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  rfl

end FullStrip

end TruthMines.Results.HuhProjectionAreaPentagon
