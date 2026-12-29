/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.HuhProjectionAreaPentagon.SlabGeometry
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The three-coordinate projection-area inequality

The exact finite-grid identity combines the two slab counts, the concave excess profiles,
and the mixed envelope bound. Only a nonnegative product of slab increments remains; uniform
continuity and telescoping make its sum arbitrarily small.
-/

@[expose] public section

open Set Finset MeasureTheory
open scoped BigOperators

namespace TruthMines.Results.HuhProjectionAreaPentagon

noncomputable def gridProductDelta (n : ℕ) (e f : ℝ → ℝ) (j : ℕ) : ℝ :=
  e (gridPoint n (j+1)) * f (gridPoint n (j+1)) - e (gridPoint n j) * f (gridPoint n j)

theorem sum_gridProductDelta {n : ℕ} (hn : 0 < n) (e f : ℝ → ℝ) :
    (∑ j ∈ Finset.range n, gridProductDelta n e f j) = e 1*f 1-e 0*f 0 := by
  simpa only [gridProductDelta,Nat.Ico_zero_eq_range,gridPoint_last hn,gridPoint_zero] using
    sum_Ico_sub (fun j => e (gridPoint n j)*f (gridPoint n j)) (Nat.zero_le n)

noncomputable def gridTrapezoidMass (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (gridPoint n (j+1)-gridPoint n j)*gridAverage n f j

theorem gridTrapezoidMass_le {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Icc (0 : ℝ) 1) f) (hc : ContinuousOn f (Icc (0 : ℝ) 1)) :
    gridTrapezoidMass n f ≤ unitMass f := by
  simpa only [gridTrapezoidMass,Nat.Ico_zero_eq_range,gridPoint_zero,unitMass] using
    grid_trapezoid_le_integral hn (k := 0) (Nat.zero_le _) hf hc

private noncomputable def gridCross {P Q : Set (ℝ × ℝ)}
    (n : ℕ) (E : StripEnvelope P) (F : StripEnvelope Q) (j : ℕ) : ℝ :=
  (-gridDelta n E.backward j)*gridDelta n F.forward j +
    (-gridDelta n F.backward j)*gridDelta n E.forward j

private noncomputable def forwardTerm {P Q : Set (ℝ × ℝ)} (n : ℕ)
    (E : StripEnvelope P) (F : StripEnvelope Q) (j : ℕ) : ℝ :=
  stripWidth P (gridPoint n j)*gridDelta n F.forward j +
  stripWidth Q (gridPoint n j)*gridDelta n E.forward j +
  gridDelta n E.forward j*gridDelta n F.forward j

private noncomputable def backwardTerm {P Q : Set (ℝ × ℝ)} (n : ℕ)
    (E : StripEnvelope P) (F : StripEnvelope Q) (j : ℕ) : ℝ :=
  stripWidth P (gridPoint n (j+1))*(-gridDelta n F.backward j) +
  stripWidth Q (gridPoint n (j+1))*(-gridDelta n E.backward j) +
  (-gridDelta n E.backward j)*(-gridDelta n F.backward j)

private theorem slab_identity {P Q : Set (ℝ × ℝ)} (E : StripEnvelope P)
    (F : StripEnvelope Q) (n j : ℕ) :
    forwardTerm n E F j + backwardTerm n E F j =
      2*((gridPoint n (j+1)-gridPoint n j)*gridAverage n (stripWidth P) j +
        (gridPoint n (j+1)-gridPoint n j)*gridAverage n (stripWidth Q) j) +
      gridProductDelta n E.excessForward F.excessForward j -
      gridProductDelta n E.excessBackward F.excessBackward j +
      gridProductDelta n E.excessBackward F.excessForward j +
      gridProductDelta n F.excessBackward E.excessForward j -
      2*(gridAverage n E.excessForward j*gridDelta n F.excessBackward j +
        gridAverage n F.excessForward j*gridDelta n E.excessBackward j) +
      gridCross n E F j := by
  have hP (y : ℝ) : stripWidth P y = E.forward y+E.backward y-1 := by
    linarith [E.envelope_sum y]
  have hQ (y : ℝ) : stripWidth Q y = F.forward y+F.backward y-1 := by
    linarith [F.envelope_sum y]
  unfold forwardTerm backwardTerm gridCross gridProductDelta gridAverage gridDelta
    StripEnvelope.excessForward StripEnvelope.excessBackward
  simp only [hP,hQ]
  ring

private theorem averaged_area_bound (B : Set (ℝ × ℝ × ℝ))
    (E : StripEnvelope (projectionXY B)) (F : StripEnvelope (projectionYZ B))
    {n : ℕ} (hn : 0 < n) :
    2*(volume : Measure (ℝ × ℝ)).real (projectionXZ B) ≤
      2*(gridTrapezoidMass n (stripWidth (projectionXY B)) +
        gridTrapezoidMass n (stripWidth (projectionYZ B))) +
      2*(gridMixed n E.excessForward F.excessBackward +
        gridMixed n F.excessForward E.excessBackward) +
      ∑ j ∈ Finset.range n, gridCross n E F j := by
  have hfwd := forward_area_bound B E F hn
  have hbwd := backward_area_bound B E F hn
  change _ ≤ _ + ∑ j ∈ Finset.range n, forwardTerm n E F j at hfwd
  change _ ≤ _ + ∑ j ∈ Finset.range n, backwardTerm n E F j at hbwd
  have hsum := Finset.sum_congr (rfl : Finset.range n = Finset.range n)
    (fun j _ => slab_identity E F n j)
  have e0 : E.excessForward 0 = stripWidth (projectionXY B) 0 := by
    simp [StripEnvelope.excessForward,E.forward_zero]
  have g0 : F.excessForward 0 = stripWidth (projectionYZ B) 0 := by
    simp [StripEnvelope.excessForward,F.forward_zero]
  have f1 : E.excessBackward 1 = stripWidth (projectionXY B) 1 := by
    norm_num [StripEnvelope.excessBackward,E.backward_one]
  have h1 : F.excessBackward 1 = stripWidth (projectionYZ B) 1 := by
    norm_num [StripEnvelope.excessBackward,F.backward_one]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    sum_gridProductDelta hn,E.excessForward_one,F.excessForward_one,
    E.excessBackward_zero,F.excessBackward_zero,e0,g0,f1,h1] at hsum
  norm_num at hsum
  unfold gridTrapezoidMass gridMixed
  linarith

private theorem sum_backward_steps {P : Set (ℝ × ℝ)} (E : StripEnvelope P)
    {n : ℕ} (hn : 0 < n) :
    (∑ j ∈ Finset.range n, -gridDelta n E.backward j) ≤ 1 := by
  have ht : (∑ j ∈ Finset.range n, gridDelta n E.backward j) = E.backward 1-E.backward 0 := by
    simpa only [gridDelta,Nat.Ico_zero_eq_range,gridPoint_last hn,gridPoint_zero] using
      sum_Ico_sub (fun j => E.backward (gridPoint n j)) (Nat.zero_le n)
  rw [Finset.sum_neg_distrib,ht,E.backward_one,E.backward_zero]
  linarith [E.source.width_nonneg (y := 1) ⟨zero_le_one,le_rfl⟩]

private theorem arbitrarily_small_forward_steps {P Q : Set (ℝ × ℝ)}
    (E : StripEnvelope P) (F : StripEnvelope Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∀ j < n,
      gridDelta n E.forward j ≤ ε ∧ gridDelta n F.forward j ≤ ε := by
  have hE := isCompact_Icc.uniformContinuousOn_of_continuous E.forward_continuous
  have hF := isCompact_Icc.uniformContinuousOn_of_continuous F.forward_continuous
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp hE ε hε
  obtain ⟨η,he,hη⟩ := Metric.uniformContinuousOn_iff.mp hF ε hε
  let d := min δ η
  have hd' : 0 < d := lt_min hd he
  obtain ⟨n,hn⟩ := exists_nat_gt (max (1 : ℝ) (1/d))
  have hn' : 0 < (n : ℝ) := zero_lt_one.trans_le ((le_max_left _ _).trans hn.le)
  have hn0 : 0 < n := by exact_mod_cast hn'
  have hsmall : 1/(n : ℝ) < d := by
    apply (div_lt_iff₀ hn').2
    have hh : 1/d < (n : ℝ) := (le_max_right _ _).trans_lt hn
    simpa only [mul_comm d (n : ℝ)] using (div_lt_iff₀ hd').1 hh
  refine ⟨n,hn0,?_⟩
  intro j hj
  have hs := gridPoint_mem hn0 hj.le
  have ht := gridPoint_mem hn0 (Nat.succ_le_of_lt hj)
  have hdist : dist (gridPoint n (j+1)) (gridPoint n j) < d := by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (gridPoint_mono (Nat.le_succ j))),
      gridPoint_step]
    exact hsmall
  have h1 := hδ _ ht _ hs (hdist.trans_le (min_le_left _ _))
  have h2 := hη _ ht _ hs (hdist.trans_le (min_le_right _ _))
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (E.forward_mono hs ht
    (gridPoint_mono (Nat.le_succ j))))] at h1
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (F.forward_mono hs ht
    (gridPoint_mono (Nat.le_succ j))))] at h2
  exact ⟨h1.le,h2.le⟩

private theorem gridCross_small {P Q : Set (ℝ × ℝ)} (E : StripEnvelope P)
    (F : StripEnvelope Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ (∑ j ∈ Finset.range n, gridCross n E F j) ≤ 2*ε := by
  obtain ⟨n,hn,hsmall⟩ := arbitrarily_small_forward_steps E F hε
  refine ⟨n,hn,?_⟩
  calc
    _ ≤ ∑ j ∈ Finset.range n,
        ((-gridDelta n E.backward j)*ε+(-gridDelta n F.backward j)*ε) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hs := gridPoint_mem hn hj'.le
      have ht := gridPoint_mem hn (Nat.succ_le_of_lt hj')
      have hst := gridPoint_mono (n := n) (Nat.le_succ j)
      have he : 0 ≤ -gridDelta n E.backward j := by
        unfold gridDelta
        linarith [E.backward_anti hs ht hst]
      have hf : 0 ≤ -gridDelta n F.backward j := by
        unfold gridDelta
        linarith [F.backward_anti hs ht hst]
      unfold gridCross
      exact add_le_add (mul_le_mul_of_nonneg_left (hsmall j hj').2 he)
        (mul_le_mul_of_nonneg_left (hsmall j hj').1 hf)
    _ ≤ 2*ε := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul]
      nlinarith [mul_le_mul_of_nonneg_right (sum_backward_steps E hn) hε.le,
        mul_le_mul_of_nonneg_right (sum_backward_steps F hn) hε.le]

/-- The actual projected area in the two outer coordinates is at most 13/10 of the
sum of the two middle-coordinate projected areas, when both strips have unit widths. -/
theorem normalized_three_coordinate_bound (B : Set (ℝ × ℝ × ℝ))
    (hP : FullStrip (projectionXY B)) (hQ : FullStrip (projectionYZ B)) :
    (volume (projectionXZ B)).toReal ≤
      (13/10 : ℝ)*((volume (projectionXY B)).toReal+(volume (projectionYZ B)).toReal) := by
  let E := hP.envelopes
  let F := hQ.envelopes
  rw [hP.area_eq_width_mass,hQ.area_eq_width_mass]
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n,hn,hcross⟩ := gridCross_small E F hε
  have harea := averaged_area_bound B E F hn
  have hPmass := gridTrapezoidMass_le hn hP.width_concave hP.width_continuous
  have hQmass := gridTrapezoidMass_le hn hQ.width_concave hQ.width_continuous
  have hM1 := gridMixed_bound hn E.excessForward_concave E.excessForward_continuous
    F.excessBackward_concave F.excessBackward_continuous
    (fun y hy => E.excessForward_nonneg hy) (fun y hy => F.excessBackward_nonneg hy)
    (fun y hy => E.excessForward_cap hy) (fun y hy => F.excessBackward_cap hy)
    E.excessForward_one F.excessBackward_zero
  have hM2 := gridMixed_bound hn F.excessForward_concave F.excessForward_continuous
    E.excessBackward_concave E.excessBackward_continuous
    (fun y hy => F.excessForward_nonneg hy) (fun y hy => E.excessBackward_nonneg hy)
    (fun y hy => F.excessForward_cap hy) (fun y hy => E.excessBackward_cap hy)
    F.excessForward_one E.excessBackward_zero
  change 2*(volume (projectionXZ B)).toReal ≤ _ at harea
  linarith [E.mass_eq,F.mass_eq]

end TruthMines.Results.HuhProjectionAreaPentagon
