module

public import TruthMines.Results.VariableTrace.Nodes

/-!
# Lagrange weights as combinations of nearby geometric bit sums
-/

@[expose] public section

namespace TruthMines.Results.VariableTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace CircularTrace PopulationTrace
open TruthMines.Core.InformationTheory.DeletionChannel.Words hiding channel
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y W z : ℝ} {x y : Bits} {f g : Test}

variable {I J : Finset ℕ}

def weight (n j : ℕ) (I : Finset ℕ) (i : ℕ) :=
  (node n ^ j)^i * ∏ a ∈ I, (node n^i - node n^a)

lemma insert_reading (n j : ℕ) (ha : a ∉ I) (x : Bits) :
    reading (weight n j (insert a I)) x = reading (weight n (j+1) I) x -
      node n ^ a * reading (weight n j I) x := by
  rw [reading,reading,reading,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [weight,weight,weight,prod_insert ha,pow_succ (node n) j,mul_pow]
  ring

lemma lift_reading (h : Grid p n) (hi : I ⊆ range n) (hj : j+I.card ≤ n)
    (hf : Bound n f B) :
    ∃ g : Test, Bound n g ((n:ℝ)^(I.card+3)*B) ∧
      ∀ x : Bits, (trace p x).E g = reading (weight n j I) x * (trace p x).E f := by
  have hn := h.pos
  have hb := (abs_nonneg _).trans (hf [] (by simp))
  induction I using Finset.induction_on generalizing j with
  | empty =>
    refine ⟨advance p (node n^j) f,h.operator (by simpa using hj) hf,fun x => ?_⟩
    simp [advance_mean,geometric,reading,weight]
  | @insert a I ha ih =>
    rw [card_insert_of_notMem ha] at hj ⊢
    obtain ⟨ha',hi'⟩ := insert_subset_iff.mp hi
    obtain ⟨g,hg,hg'⟩ := ih hi' (show j+1+I.card ≤ n by omega)
    obtain ⟨v,hv,hv'⟩ := ih hi' (show j+I.card ≤ n by omega)
    refine ⟨fun u => g u - node n ^ a * v u,fun u hu => ?_,fun x => ?_⟩
    · refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_of_nonneg (zero_le_one.trans (one_le_pow₀ (Grid.ratio n)))]
      have hc := (h.close (mem_range.mp ha').le).2
      refine (add_le_add (hg u hu) (mul_le_mul hc (hv u hu) (abs_nonneg _) (by norm_num))).trans ?_
      rw [show I.card+1+3 = I.card+3+1 by omega,pow_succ (n:ℝ) (I.card+3)]
      linarith only [mul_le_mul_of_nonneg_right (show (3:ℝ) ≤ n by linarith [h.large])
        (show 0 ≤ (n:ℝ)^(I.card+3)*B by positivity)]
    rw [(trace p x).sub,(trace p x).mul,hg',hv',insert_reading n j ha]
    ring

def probe (n : ℕ) (I : Finset ℕ) := reading (weight n 0 I)

lemma probe_bound (h : Grid p n) (hi : I ⊆ range n) (hx : x.length ≤ n) :
    |probe n I x| ≤ (n:ℝ)^(I.card+3) := by
  have hc : I.card ≤ n := (card_le_card hi).trans_eq (card_range _)
  obtain ⟨g,hg,he⟩ := lift_reading (j := 0) h hi (by omega)
    (show Bound n (fun _ => 1) 1 from fun _ _ => by simp)
  have hh := abs_mean (trace p x) (f := g) (fun u hu => hg u ((trace_le hu).trans hx))
  simpa only [probe,he,Experiment.point_const,mul_one] using hh

end

end TruthMines.Results.VariableTrace
