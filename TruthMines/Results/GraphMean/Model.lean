module

public import TruthMines.Results.GraphMean.Statement
public import TruthMines.Results.AverageTrace.Orthogonal
public import TruthMines.Results.AverageTrace.Unbiased

/-!
# Ordered induced subgraphs and the mean trace model

We use the ordered model of McGregor and Sengupta, ICALP 2022.
The mean vector consists of the expectations of the padded entries.
The refined vector also separates the contributions at each output size.
No original label is retained in either vector.
-/

@[expose] public section

namespace TruthMines.Results.GraphMean

noncomputable section

open LargeAlphabetDeletion hiding prob
open Finset Real RepeatChannel MultiTrace AverageTrace
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y : ℝ} {z v q w α β γ : ℂ}

variable {G F : Graph n} {x : Vertices}

lemma survive_length (hx : 0 < (survivors p n).mass x) : x.length ≤ n :=
  (trace_le hx).trans_eq List.length_range

lemma entry_zero (h : x.length ≤ i+j+1) : entry G x i j = 0 := by
  rw [entry,List.getElem?_eq_none h]
  cases x[i]? <;> rfl

lemma entry_full (G : Graph n) (i j : ℕ) :
    entry G (List.range n) i j = bit (G.edge i j) := by
  by_cases h : i+j+1 < n
  · rw [entry,List.getElem?_range (by omega : i < n),List.getElem?_range h]
    simp [adjacency,show i+j+1-i-1 = j by omega]
  rw [entry_zero (by rw [List.length_range]; omega),G.outside i j (by omega)]
  rfl

lemma sum_length (hn : 0 < n) (p : Parameter) (G : Graph n) (i j : ℕ) :
    ∑ t ∈ range n, byLength p G i j t = mean p G i j := by
  unfold byLength mean
  rw [← Experiment.sum]
  apply econgr
  intro x hx
  have hh : x.length-(i+j+2) < n := by have := survive_length hx; omega
  simp [hh]

lemma distance_le_joint (hn : 0 < n) (p : Parameter) (G F : Graph n) :
    distance n (mean p G) (mean p F) ≤ jointDistance n (byLength p G) (byLength p F) := by
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [← sum_length hn,← sum_length hn,← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

end

end TruthMines.Results.GraphMean
