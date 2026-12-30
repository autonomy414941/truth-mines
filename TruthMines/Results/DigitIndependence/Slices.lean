module

public import TruthMines.Results.DigitIndependence.HalfPlane

/-!
# Transverse slices of a limit in a translated half-plane

On a line of smaller slope, the half-plane bounds real rates from
below. The entire slice therefore stabilizes at finite precision.
A nonzero limit has a nonzero slice.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.DigitIndependence

open Core.NumberTheory Arith Transcendence IndependentBases PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.SampledResidue
open scoped Classical

variable [Sampling] {w : Place ℚ} {c d t : ℝ} {x y z : Limit}

structure Slice (w : Place ℚ) (c t : ℝ) (x y : Limit) : Prop where
  onLine : InBand w (fun a b => b-c*a = t) y
  offLine : ClosedBand w (fun a b => b-c*a ≠ t) (x-y)

theorem Slice.unique (hy : Slice w c t x y) (hz : Slice w c t x z) : y = z := by
  apply sub_eq_zero.mp
  apply (hy.onLine.sub hz.onLine).close.disjoint (Q := fun a b => b-c*a ≠ t) _ (fun _ _ h h' => h' h)
  simpa using hz.offLine.sub hy.offLine

omit [Sampling] in
private theorem intersection_bound (h : c < d) (s t : ℝ) :
    ∃ r : ℝ, ∀ a b : ℝ, b-d*a ≤ s → b-c*a = t → r ≤ a := by
  refine ⟨(t-s)/(d-c),fun a b hs ht => ?_⟩
  rw [div_le_iff₀ (sub_pos.mpr h)]
  linarith

theorem slice_exists (h : c < d) (hx : x ∈ halfPlane w d) (t : ℝ) :
    ∃ y, Slice w c t x y := by
  obtain ⟨s,hs⟩ := mem_halfPlane.mp hx
  obtain ⟨r,hr⟩ := intersection_bound h s t
  obtain ⟨u,hu,hu'⟩ := hs r
  obtain ⟨y,hy,hy'⟩ := hu.split (fun a b => b-c*a = t)
  refine ⟨y,hy.mono (fun _ _ p => p.2),fun k => ?_⟩
  obtain ⟨v,hv,hv'⟩ := hs (min r k)
  obtain ⟨z,hz,hz'⟩ := hv.split (fun a b => b-c*a = t)
  have he : y = z := by
    apply sub_eq_zero.mp
    apply (hy.sub hz).vanish (r := r) _ (fun a b p => hr a b p.1 p.2)
    apply (hy.sub hz).separate (hz'.sub hy') (fun _ _ p q => q.2 p.2)
    rw [show y-z-((v-z)-(u-y)) = (x-v)-(x-u) by ring]
    exact (hv'.mono (min_le_left ..)).sub hu'
  subst z
  exact ⟨_,hz'.mono (fun _ _ p => p.2),by simpa using hv'.mono (min_le_right ..)⟩

private theorem vanish_without_slices (hx : x ∈ limits allSums)
    (h : ∀ t, ClosedBand w (fun a b => b-c*a ≠ t) x) : x = 0 := by
  apply Small.vanish
  intro r
  obtain ⟨u,hu,hu'⟩ := hx
  obtain ⟨j,hj⟩ := (hu' r).exists
  obtain ⟨s,hs⟩ := (inBand_all w (hu j)).finite_lines c
  generalize hv' : u j = v at hj hs
  have hv := hs.mono (Q := fun a b => b-c*a ∈ s) fun _ _ h => h.2
  have he : Small r (x-v) := by simpa only [neg_sub] using hj.neg
  clear hs hv' hj
  induction s using Finset.induction_on generalizing v with
  | empty =>
    have hv0 : Small r v := hv.small fun a b p => (Finset.notMem_empty _ p).elim
    simpa using he.add hv0
  | insert t s ht ih =>
    obtain ⟨y,hy,hy'⟩ := hv.split (fun a b => b-c*a = t)
    have hcomp := hy'.mono (Q := fun a b => b-c*a ≠ t) (fun _ _ p => p.2)
    have hy0 : Small r y := by
      apply hy.close.separate ((h t).sub hcomp.close) (fun _ _ p q => q p.2)
      rw [show y-(x-(v-y)) = -(x-v) by ring]
      exact he.neg
    apply ih (v-y) (hy'.mono fun _ _ p => (Finset.mem_insert.mp p.1).resolve_left p.2)
    rw [show x-(v-y) = x-v+y by ring]
    exact he.add hy0

theorem slice_nonzero (h : c < d) (hx : x ∈ halfPlane w d) (hx' : x ≠ 0) :
    ∃ t y, Slice w c t x y ∧ y ≠ 0 := by
  by_contra! hn
  apply hx' (vanish_without_slices (halfPlane_le _ _ hx) (c := c) (w := w) ?_)
  intro t
  obtain ⟨y,hy⟩ := slice_exists h hx t
  simpa [hn t y hy] using hy.offLine

end TruthMines.DigitIndependence
