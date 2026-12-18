module

public import TruthMines.AverageTrace.Orthogonal
public import TruthMines.AverageTrace.Unbiased

/-!
# Ordered induced subgraphs and the mean trace model

We use the ordered model of McGregor and Sengupta, ICALP 2022.
The mean vector consists of the expectations of the padded entries.
The refined vector also separates the contributions at each output size.
No original label is retained in either vector.
-/

@[expose] public section

namespace TruthMines.GraphMean

noncomputable section

open LargeAlphabetDeletion hiding prob
open Finset Real RepeatChannel MultiTrace AverageTrace
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y : ℝ} {z v q w α β γ : ℂ}

/-- A simple ordered graph, recorded once per possible undirected edge.
The two indices for an edge from i to i+j+1 are i and j. -/
@[ext] structure Graph (n : ℕ) where
  edge : ℕ → ℕ → Bool
  outside : ∀ i j, n ≤ i+j+1 → edge i j = false

abbrev Vertices := List ℕ
abbrev Table := ℕ → ℕ → ℝ
abbrev Refined := ℕ → ℕ → ℕ → ℝ

def bit (a : Bool) : ℝ := if a then 1 else 0

def adjacency (G : Graph n) (i j : ℕ) : ℝ := bit (G.edge i (j-i-1))

/-- Entry of the induced submatrix on the increasing list of survivors,
padded with zeros. Only the strict upper triangle is stored. -/
def entry (G : Graph n) (x : Vertices) (i j : ℕ) : ℝ :=
  match x[i]?, x[i+j+1]? with
  | some a, some b => adjacency G a b
  | _, _ => 0

/-- A single random list of surviving vertices indexes both axes.
Each vertex independently survives with probability 1-p.d. -/
def survivors (p : Parameter) (n : ℕ) := trace p (List.range n)

def mean (p : Parameter) (G : Graph n) : Table :=
  fun i j => (survivors p n).E fun x => entry G x i j

/-- Keep each contribution separately by output size. At a present entry,
t counts survivors strictly after the second endpoint. -/
def byLength (p : Parameter) (G : Graph n) : Refined :=
  fun i j t => (survivors p n).E fun x =>
    if x.length-(i+j+2) = t then entry G x i j else 0

def distance (n : ℕ) (A B : Table) :=
  ∑ i ∈ range n, ∑ j ∈ range n, |A i j - B i j|

def jointDistance (n : ℕ) (A B : Refined) :=
  ∑ i ∈ range n, ∑ j ∈ range n, ∑ t ∈ range n, |A i j t - B i j t|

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

end TruthMines.GraphMean
