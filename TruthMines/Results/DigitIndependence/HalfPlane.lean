module

public import TruthMines.Results.DigitIndependence.ClosedBands

/-!
# Limits supported below a translated line

Each limit is approximable on a fixed half-plane at every precision.
A line of steeper slope contributes to this ring because real rates
in any single limit are bounded above.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.DigitIndependence

open Core.NumberTheory Arith Transcendence IndependentBases PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.SampledResidue
open scoped Classical

variable [Sampling] {w : Place ℚ} {P : ℝ → ℝ → Prop} {x : Limit} {c : ℝ}

theorem InBand.finite_lines (hx : InBand w P x) (c : ℝ) :
    ∃ s : Finset ℝ, InBand w (fun a b => P a b ∧ b-c*a ∈ s) x := by
  obtain ⟨u,hu,rfl⟩ := hx
  suffices ∃ s : Finset ℝ, u ∈ band realPlace w (fun a b => P a b ∧ b-c*a ∈ s) by
    obtain ⟨s,hs⟩ := this
    exact ⟨s,_,hs,rfl⟩
  unfold band at hu
  induction hu using Submodule.span_induction with
  | zero => exact ⟨∅,Submodule.zero_mem _⟩
  | mem u hu =>
    exact ⟨{rate w u - c * rate realPlace u},Submodule.subset_span
      ⟨hu.1,hu.2,Finset.mem_singleton_self _⟩⟩
  | add u v hu hv h h' =>
    obtain ⟨s,hs⟩ := h
    obtain ⟨t,ht⟩ := h'
    exact ⟨s ∪ t,Submodule.add_mem _
      (band_le (fun _ _ h => ⟨h.1,Finset.mem_union_left _ h.2⟩) hs)
      (band_le (fun _ _ h => ⟨h.1,Finset.mem_union_right _ h.2⟩) ht)⟩
  | smul a u hu h =>
    obtain ⟨s,hs⟩ := h
    exact ⟨s,Submodule.smul_mem _ _ hs⟩

theorem inBand_all (w : Place ℚ) (hx : x ∈ allSums) : InBand w (fun _ _ => True) x := by
  obtain ⟨u,hu,rfl⟩ := generated_all.mem.mp hx
  refine ⟨u,?_,rfl⟩
  simp only [band,and_true]
  exact hu

private theorem cap (hx : ClosedBand w P x) :
    ∃ k, ClosedBand w (fun a b => P a b ∧ a < k) x := by
  obtain ⟨k,hk⟩ := bounded x
  refine ⟨k,fun r => ?_⟩
  obtain ⟨u,hu,hu'⟩ := hx (min k r)
  obtain ⟨y,hy,hy'⟩ := hu.split (fun a _ => a < k)
  have he : u = y := by
    have hm : Small k u := by simpa using hk.sub (hu'.mono (min_le_left ..))
    exact sub_eq_zero.mp (hy'.vanish (hm.sub (hy.small fun _ _ h => h.2))
      (fun a b p => le_of_not_gt p.2))
  exact ⟨y,hy,he ▸ hu'.mono (min_le_right ..)⟩

def halfPlane (w : Place ℚ) (c : ℝ) : Subalgebra ℚ Limit where
  carrier := {x | ∃ k : ℝ, ClosedBand w (fun a b => b-c*a ≤ k) x}
  zero_mem' := ⟨0,.zero⟩
  one_mem' := by
    refine ⟨0, InBand.close ?_⟩
    simpa using InBand.rat (w := w) (P := fun a b => b-c*a ≤ 0) (by simp) 1
  add_mem' := by
    rintro x y ⟨s,hs⟩ ⟨t,ht⟩
    exact ⟨max s t,ClosedBand.add (hs.mono fun _ _ h => h.trans (le_max_left ..))
      (ht.mono fun _ _ h => h.trans (le_max_right ..))⟩
  mul_mem' := by
    rintro x y ⟨s,hs⟩ ⟨t,ht⟩
    refine ⟨s+t,hs.mul ht fun a b u v ha hu => ?_⟩
    rw [show b+v-c*(a+u) = (b-c*a)+(v-c*u) by ring]
    exact add_le_add ha hu
  algebraMap_mem' a := by
    rw [eq_ratCast]
    exact ⟨0, InBand.close (InBand.rat (by simp) a)⟩

theorem mem_halfPlane : x ∈ halfPlane w c ↔
    ∃ k : ℝ, ClosedBand w (fun a b => b-c*a ≤ k) x := Iff.rfl

theorem limits_le_halfPlane (w : Place ℚ) {c d : ℝ} (h : d ≤ c) :
    limits (sums w c) ≤ halfPlane w d := by
  intro x hx
  obtain ⟨k,hk⟩ := cap (ClosedBand.of_limits hx)
  refine ⟨(c-d)*k,hk.mono fun a b p => ?_⟩
  rw [show b-d*a = (c-d)*a by rw [show b = c*a from p.1]; ring]
  exact mul_le_mul_of_nonneg_left p.2.le (sub_nonneg.mpr h)

theorem all_le_halfPlane (w : Place ℚ) (c : ℝ) : allSums ≤ halfPlane w c := by
  intro x hx
  obtain ⟨s,hs⟩ := (inBand_all w hx).finite_lines c
  obtain ⟨k,hk⟩ := s.bddAbove
  exact ⟨k,(hs.mono fun _ _ h => hk h.2).close⟩

theorem halfPlane_le (w : Place ℚ) (c : ℝ) : halfPlane w c ≤ limits allSums := by
  rintro x ⟨s,h⟩
  exact h.in_limits

end TruthMines.DigitIndependence
