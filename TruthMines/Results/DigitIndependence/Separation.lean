module

public import TruthMines.Results.DigitIndependence.Slices

/-!
# Separation of two directions

For a finite family of limits along one line, independence over finite
sums on that line persists over limits below a translated line of
larger slope. Extract one common transverse slice and divide by a shift.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.DigitIndependence

open Core.NumberTheory Arith Transcendence IndependentBases PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.SampledResidue
open scoped Classical

variable [Sampling] {w : Place ℚ} {c d t : ℝ} {x : Limit} {u : ℕ → ℚ}

theorem inv_shift (hu : u ∈ shifts ℚ) : u⁻¹ ∈ shifts ℚ := by
  refine ⟨Moderate.inv hu.1,fun n => inv_ne_zero (hu.2.1 n),?_⟩
  filter_upwards [hu.2.2] with v hv n
  rw [Pi.inv_apply,map_inv₀,hv,inv_one]

theorem inv_rate (v : Place ℚ) (hu : u ∈ shifts ℚ) : rate v u⁻¹ = -rate v u := by
  apply eq_neg_of_add_eq_zero_right
  rw [← shift_rate_mul _ hu (inv_shift hu),
    show u * u⁻¹ = (fun _ => 1) from funext fun i => mul_inv_cancel₀ (hu.2.1 i),rate_const]

theorem value_shift_ne (hu : u ∈ shifts ℚ) : value u ≠ 0 :=
  mt (value_eq_zero hu.1).mp (shift_ne hu)

private theorem normalize_slice (h : InBand w (fun a b => b-c*a = t) x) (h0 : x ≠ 0) :
    ∃ z : Limit, z ≠ 0 ∧ InBand w (fun a b => b-c*a = -t) z := by
  obtain ⟨v,hv,rfl⟩ := h
  let S := {u : ℕ → ℚ | u ∈ shifts ℚ ∧ rate w u-c*rate realPlace u = t}
  have hs : S.Nonempty := by
    by_contra hn
    change v ∈ Submodule.span ℚ S at hv
    rw [Set.not_nonempty_iff_eq_empty.mp hn,Submodule.span_empty,Submodule.mem_bot] at hv
    exact h0 (hv ▸ value_zero)
  obtain ⟨u,hu,he⟩ := hs
  refine ⟨_,value_shift_ne (inv_shift hu),u⁻¹,Submodule.subset_span ⟨inv_shift hu,?_⟩,rfl⟩
  change rate w u⁻¹ - c*rate realPlace u⁻¹ = -t
  rw [inv_rate _ hu,inv_rate _ hu,← he]
  ring

variable {I : Type} [Fintype I] {a b y : I → Limit}

private theorem slice_relation (ha : ∀ i, a i ∈ limits (sums w c))
    (hy : ∀ i, Slice w c t (b i) (y i)) (he : ∑ i, a i * b i = 0) :
    ∑ i, a i * y i = 0 := by
  have hon : ClosedBand w (fun u v => v-c*u = t) (∑ i, a i * y i) := by
    refine ClosedBand.sum fun i _ =>
      (ClosedBand.of_limits (ha i)).mul (hy i).onLine.close (fun u v r s h h' => ?_)
    unfold line at h
    linarith
  have hoff : ClosedBand w (fun u v => v-c*u ≠ t) (∑ i, a i * (b i - y i)) := by
    refine ClosedBand.sum fun i _ =>
      (ClosedBand.of_limits (ha i)).mul (hy i).offLine (fun u v r s h h' he' => h' ?_)
    unfold line at h
    linarith
  simp only [mul_sub] at hoff
  erw [Finset.sum_sub_distrib,he,zero_sub] at hoff
  apply hon.disjoint _ (Q := fun u v => v-c*u ≠ t) (fun _ _ h h' => h' h)
  simpa using! hoff.neg

theorem separate_halfPlane (h : c < d) (ha : ∀ i, a i ∈ limits (sums w c))
    (hi : IndependentOver (sums w c) a) : IndependentOver (halfPlane w d) a := by
  intro b hb he i
  by_contra hn
  obtain ⟨t,z,hz,h0⟩ := slice_nonzero h (hb i) hn
  choose y hy using fun j => slice_exists h (hb j) t
  have hy0 : y i ≠ 0 := (hy i).unique hz ▸ h0
  obtain ⟨u,hu,hm⟩ := normalize_slice hz.onLine h0
  have hm' (j : I) : y j * u ∈ sums w c := by
    refine mem_sums.mpr ((hy j).onLine.mul hm (fun r s v v' h₁ h₂ => ?_))
    unfold line
    linarith
  apply mul_ne_zero hy0 hu
  apply hi _ hm' _ i
  simp only [← mul_assoc]
  erw [← Finset.sum_mul,slice_relation ha hy he,zero_mul]

end TruthMines.DigitIndependence
