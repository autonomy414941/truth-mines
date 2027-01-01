module

public import TruthMines.Results.LowComplexityNumbers.Variation
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.SampledResidue.RationalValue

/-!
# Rational points on the same polynomial hypersurface

A simultaneous approximation to every exponential order, with
heights growing at most exponentially, preserves polynomial identities
on a set in the sampling filter. Apply this also to the nonvanishing
of the partial derivatives.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.LowComplexityNumbers

open Core.NumberTheory Arith Transcendence Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.SampledResidue
open scoped Classical

open MvPolynomial

variable [Sampling] {I : Type} {x : I → ℝ} {r : ℕ → I → ℚ}

theorem evaluated (hr : ∀ i, Moderate (fun n => r n i))
    (hv : ∀ i, value (fun n => r n i) = real (x i)) (p : MvPolynomial I ℚ) :
    Moderate (fun n => aeval (r n) p) ∧ value (fun n => aeval (r n) p) = real (aeval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C]
    exact ⟨Moderate.const _,by simp [eq_ratCast]⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨hp.1.add hq.1,(value_add hp.1 hq.1).trans (congrArg₂ (·+·) hp.2 hq.2)⟩
  | mul_X p i hp =>
    simp only [map_mul,aeval_X]
    exact ⟨hp.1.mul (hr i),(value_mul hp.1 (hr i)).trans (congrArg₂ (·*·) hp.2 (hv i))⟩

private theorem uniform_height [Fintype I] (hr : ∀ i, Moderate (fun n => r n i)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in along, ∀ i, height (r n i) ≤ B*n := by
  obtain ⟨B,hB,h⟩ := height_sum hr
  exact ⟨B,hB,h.mono fun n hn i =>
    (Finset.single_le_sum (f := fun i => height (r n i)) (fun _ _ => height_nonneg _)
      (Finset.mem_univ i)).trans hn⟩

variable [Fintype I] [Nonempty I]

def derivativeAt (p : MvPolynomial I ℚ) (r : I → ℚ) (i : I) := aeval r (pderiv i p)

theorem rational_points (hx : ∀ i, real (x i) ∈ blocks)
    {p : MvPolynomial I ℚ} (hp : aeval x p = 0)
    (hp' : ∀ j, aeval x (pderiv j p) ≠ 0) :
    ∃ (i : I) (r : ℕ → I → ℚ) (H : ℝ), 0 < H ∧
      (∀ R, ∀ᶠ m in along, |x i - (r m i:ℝ)| ≤ scale R m) ∧
      ∀ᶠ m in along, aeval (r m) p = 0 ∧ derivativeAt p (r m) i ≠ 0 ∧
        ∀ j, height (r m j) ≤ H*m ∧ height (derivativeAt p (r m) j) ≤ H*m ∧
          |x j - (r m j:ℝ)| ≤ |x i - (r m i:ℝ)| := by
  choose t ht he using fun i => mem_blocks.mp (hx i)
  let r (m : ℕ) (i : I) := t i m
  have hh (q : MvPolynomial I ℚ) := evaluated (r := r) ht he q
  have hz : ∀ᶠ m in along, aeval (r m) p = 0 := by
    have hu := (value_eq_zero (hh p).1).mp (by rw [(hh p).2,hp,map_zero])
    rw [← map_zero atScale] at hu
    exact atScale_eq.mp hu
  have hm (i) := (hh (pderiv i p)).1
  obtain ⟨B,hB,h₁⟩ := uniform_height (r := r) ht
  obtain ⟨C,hC,h₂⟩ := uniform_height (r := fun m => derivativeAt p (r m)) hm
  have hm' : ∀ᶠ m in along, ∃ i : I, ∀ j, |x j - (r m j:ℝ)| ≤ |x i - (r m i:ℝ)| := by
    filter_upwards with m
    obtain ⟨i,_,h⟩ := Finset.univ.exists_max_image (fun j => |x j - (r m j:ℝ)|)
      Finset.univ_nonempty
    exact ⟨i,fun j => h j (Finset.mem_univ _)⟩
  obtain ⟨i,hi⟩ := Ultrafilter.eventually_exists_iff.mp hm'
  have hn : atScale (fun n => derivativeAt p (r n) i) ≠ 0 := by
    apply mt (value_eq_zero (hm i)).mpr
    rw [(hh (pderiv i p)).2,map_eq_zero]
    exact hp' i
  refine ⟨i,r,B+C,add_pos hB hC,?_,?_⟩
  · intro R
    filter_upwards [((value_real (ht i) (x i)).mp (he i)).2 R] with m h
    rw [eq_ratCast,Real.norm_eq_abs,abs_sub_comm] at h
    exact h
  · filter_upwards [hz,ne_along hn,h₁,h₂,hi] with m h₀ hn' hb hc hi'
    refine ⟨h₀,hn',fun j => ?_⟩
    rw [add_mul]
    exact ⟨le_add_of_le_of_nonneg (hb j) (by positivity),
      le_add_of_nonneg_of_le (by positivity) (hc j),hi' j⟩

end TruthMines.LowComplexityNumbers
