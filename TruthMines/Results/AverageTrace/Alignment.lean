module

public import TruthMines.Results.AverageTrace.Typical
public import TruthMines.Results.AverageTrace.Transfer

/-!
# Typical source strings and the induced shift experiment
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open TruthMines.Core.InformationTheory.UniformAverage (ind)

namespace Marker

variable {p : Parameter} (b : Marker p) {k : ℕ}

def good (k : ℕ) (e : ℝ) (x : Bits) :=
  ∀ i ≤ x.length, k*b.C ≤ i → b.miss k (x.take i) ≤ e

lemma atypical {e : ℝ} (he : 0 < e) (hk : 0 < k) (n : ℕ) :
    prob (source n) (fun x => ¬ b.good k e x) ≤
      ((n:ℝ)+1) * (b.missBound k n / e) := by
  let F := fun (i : ℕ) (x : Bits) => k*b.C ≤ i ∧ e < b.miss k (x.take i)
  have hh (i : ℕ) (hi : i ∈ range (n+1)) :
      prob (source n) (F i) ≤ b.missBound k n / e := by
    have hu := Nat.le_of_lt_succ (mem_range.mp hi)
    by_cases h : k*b.C ≤ i
    · refine (markov (f := fun x => b.miss k (x.take i)) (fun _ _ => prob_ge _ _)
        he (fun _ _ hf => hf.2.le)).trans ?_
      unfold source
      rw [sample_take _ hu]
      apply div_le_div_of_nonneg_right _ he.le
      refine (b.miss_prefix hk h).trans ?_
      unfold missBound
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        (add_le_add_left (Nat.cast_le.mpr hu) _) (exp_pos _).le) _
    simp only [F,h,false_and,prob,ind,ite_false,Experiment.point_const]
    unfold missBound maskError scoreError
    positivity
  have h := prob_union _ _ _ hh
  rw [card_range,Nat.cast_succ] at h
  refine (prob_mono ?_).trans h
  intro x hx hn
  unfold good at hn
  push Not at hn
  obtain ⟨i,hi,hk',hf⟩ := hn
  exact ⟨i,mem_range.mpr (by rw [source_len hx] at hi; omega),hk',hf⟩

def shiftLaw (k : ℕ) (u : Bits) := push (trace p u) (b.offset k (b.tailBlock k u))

lemma shift_spread (k : ℕ) (u : Bits) : spread (b.shiftLaw k u) (2*(k*b.C)) := by
  intro i hi
  obtain ⟨y,_,rfl⟩ := from_push hi
  exact b.offset_le _ _ _

def scanTest (k : ℕ) (u : Bits) (i : ℕ) (f : Test) : Test :=
  fun y => f (y.drop (b.first k (b.tailBlock k u) y + 2*(k*b.C) + i))

/-- The expected test on the full read is uniformly close to a shifted
test on the suffix. This compares to the entire law, without conditioning
on a successful lock. -/
theorem align (k : ℕ) (u x : Bits) (i : ℕ) {f : Test} (hf : bounded f) :
    |(trace p (u ++ x)).E (b.scanTest k u i f) -
      advance (b.shiftLaw k u) (probe p x f) i| ≤ 2 * b.miss k u := by
  rw [trace_append,advance,shiftLaw,eval_push]
  refine bad_mean (fun _ => abs_mean _ fun _ _ => hf _) (fun _ => ?_) ?_
  · exact abs_mean _ fun _ _ => hf _
  intro y _ h
  have hh := of_not_not h
  unfold scanTest probe
  simp only [b.observe hh]

end Marker

end

end TruthMines.Results.AverageTrace
