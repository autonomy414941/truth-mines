module

public import TruthMines.Results.LowComplexityNumbers.Rays

/-!
# Quantitative noncancellation of rational approximation errors

The real-valued conclusion has no sampling filter. When all the
approximations are close on the same scale, a rationally weighted
sum can be much smaller only if the isolated term is itself small.
There is no irrationality, Diophantine type or shared denominator
assumption here.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

namespace TruthMines.LowComplexityNumbers

open Core.NumberTheory Arith Transcendence IndependentBases DigitIndependence Cobham PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.SampledResidue
open TruthMines.Core.NumberTheory.Transcendence.ExpScale (samplingScale)
open scoped Classical

open Core.Combinatorics.Words

variable {I : Type} [Fintype I] {i : I} {x : I → ℝ} {a : I → ℕ}

private theorem at_filter (ha : ∀ j, 1 < a j) (hi : ∀ j, j ≠ i → Independent (a i) (a j))
    (hw : ∀ j, ∃ K, LinearBound (a j) (x j) K) (B : ℝ) :
    ∃ W : ℝ, ∀ᶠ D in atTop, ∀ [Sampling] (r d : I → ℕ → ℚ),
      (∀ j, ∀ᶠ n in along, height (r j n) ≤ n ∧ height (d j n) ≤ n ∧
        |x j - (r j n:ℝ)| ≤ scale (-D) n) →
      Small (-D-W) (∑ j, value (d j) * (real (x j) - value (r j))) →
      Small (-D-B) (value (d i) * (real (x i) - value (r i))) := by
  obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd (ha i).ne'
  let : Fact p.Prime := ⟨hp⟩
  have hc (j) (hj : j ≠ i) : direction p (a i) ≠ direction p (a j) :=
    distinct (ha i) (ha j) (hi j hj) hpa
  choose K hK using hw
  choose A fA H hH hA using fun j => tail_table (ha j) (hK j)
  let : ∀ j, Fintype (A j) := fA
  obtain ⟨W,hW⟩ := separate_rays (c := direction p ∘ a) (primePlace p) hc A hH B
  refine ⟨W,?_⟩
  filter_upwards [hW,eventually_gt_atTop 0] with D h hD
  intro σ r d hr
  choose t ht hy using fun j => hA j D hD (r j) (d j) (hr j)
  exact h t _ ht fun j => hy j p

private theorem sum_val [Sampling] (y : I → MildSeq) (n : ℕ) :
    (∑ j, y j).val n = ∑ j, (y j).val n := by
  let v := (samplingScale.mildAlgebra ℝ).val
  change v (∑ j, y j) n = _
  rw [map_sum,Finset.sum_apply]
  rfl

/-- At sufficiently high accuracy D and sufficiently large scale n,
precision D+W in a weighted sum forces precision D+B in any term whose
base is independent of every other base. The other bases can repeat. -/
theorem noncancellation (ha : ∀ j, 1 < a j) (hi : ∀ j, j ≠ i → Independent (a i) (a j))
    (hw : ∀ j, ∃ K, LinearBound (a j) (x j) K) (B : ℝ) :
    ∃ W : ℝ, ∀ᶠ D in atTop, ∀ᶠ n : ℕ in atTop, ∀ r d : I → ℚ,
      (∀ j, height (r j) ≤ n ∧ height (d j) ≤ n ∧ |x j - (r j:ℝ)| ≤ scale (-D) n) →
      |∑ j, (d j:ℝ) * (x j - (r j:ℝ))| ≤ scale (-D-W) n →
      |(d i:ℝ) * (x i - (r i:ℝ))| ≤ scale (-D-B) n := by
  obtain ⟨W,hW⟩ := at_filter ha hi hw B
  refine ⟨W+1,?_⟩
  filter_upwards [hW] with D h
  by_contra! hbad
  obtain ⟨σ,hs⟩ := sampling_of_frequently hbad
  obtain ⟨U,hU,hU'⟩ := eventually_iff_exists_mem.mp hs
  choose! r d he ht hn using hU'
  have hr (j : I) := (show ∀ᶠ n in along, n ∈ U from hU).mono fun n hu => he n hu j
  have hm (j) : Moderate (fun n => r n j) :=
    moderate_iff.mpr ⟨1,one_pos,by simpa using (hr j).mono fun _ hh => hh.1⟩
  have hm' (j) : Moderate (fun n => d n j) :=
    moderate_iff.mpr ⟨1,one_pos,by simpa using (hr j).mono fun _ hh => hh.2.1⟩
  let y (j : I) : MildSeq := ⟨_,mild_rat (hm' j)⟩ *
    (algebraMap ℝ MildSeq (x j) - ⟨_,mild_rat (hm j)⟩)
  have hy (j) : takeSeq (y j) =
      value (fun n => d n j) * (real (x j) - value (fun n => r n j)) := by
    rw [value_def (hm' j),value_def (hm j),real,RingHom.comp_apply]
    exact (map_mul takeSeq _ _).trans (congrArg (_ * ·) (map_sub takeSeq _ _))
  have hs' : Small (-D-W) (takeSeq (∑ j, y j)) := by
    refine ⟨_,-D-(W+1),rfl,by linarith,?_⟩
    filter_upwards [hU] with n hn'
    rw [sum_val,Real.norm_eq_abs]
    exact ht n hn'
  rw [map_sum] at hs'
  simp_rw [hy] at hs'
  have hb := h (fun j n => r n j) (fun j n => d n j) hr hs'
  rw [← hy] at hb
  obtain ⟨n,h₁,h₂⟩ := (hb.bound.and (show ∀ᶠ n in along, n ∈ U from hU)).exists
  rw [Real.norm_eq_abs] at h₁
  exact (hn n h₂).not_ge h₁

end TruthMines.LowComplexityNumbers
