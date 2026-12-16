module

public import TruthMines.AverageTrace.Events

/-!
# Degree-count vectors of induced subgraphs

The target and the observation are those of Gandikota, Grootveld and
Yang, Section 2.1 (arXiv:2609.09397). The graph has no observed vertex
names. For a union of cliques the colors below are internal to the proof.
-/

@[expose] public section

namespace TruthMines.DegreeTrace

noncomputable section

open LargeAlphabetDeletion hiding prob
open RepeatChannel hiding rate
open Finset Real MultiTrace AverageTrace
open scoped Nat

variable {p : Parameter} {i j k l m n N R M r s d t u a b L B : ℕ}
variable {c δ ε E X Y : ℝ} {S T : Finset ℕ} {x y : List ℕ}

abbrev Counts := ℕ → ℕ
abbrev Test := Counts → ℝ

/-- A simple graph on the initial segment of the natural numbers.
Only vertices in that segment are used. -/
structure Graph (n : ℕ) where
  adj : ℕ → ℕ → Bool
  symm : ∀ i j, adj i j = adj j i
  loopless : ∀ i, adj i i = false

def degree (G : Graph n) (x : List ℕ) (i : ℕ) := (x.filter (G.adj i)).length

/-- The degree-count vector on the surviving set, extended by zeros. -/
def counts (G : Graph n) (x : List ℕ) : Counts :=
  fun d => (x.map (degree G x)).count d

def target (G : Graph n) := counts G (List.range n)

/-- Retain each vertex independently with probability 1-p.d. The only
reported information is the histogram of degrees in the induced graph. -/
def observation (p : Parameter) (G : Graph n) : Experiment Counts :=
  push (trace p (List.range n)) (counts G)

/-- Vertices of the same color form a clique. -/
def cluster (n : ℕ) (c : ℕ → ℕ) : Graph n where
  adj i j := (j != i) && (c j == c i)
  symm i j := by
    apply Bool.eq_iff_iff.mpr
    simp
    exact and_congr ne_comm eq_comm
  loopless i := by simp

/-- A color class of size k contributes k vertices of degree k-1. -/
def contribution (k : ℕ) : Counts := fun d => if k-1 = d then k else 0

def histogram (x : List ℕ) : Counts := fun d =>
  (x.map fun a => x.count a - 1).count d

lemma cluster_degree (n : ℕ) (c : ℕ → ℕ) (hx : x.Nodup) (hi : i ∈ x) :
    degree (cluster n c) x i = (x.map c).count (c i) - 1 := by
  let y := x.filter fun j => c j == c i
  have hh : i ∈ y := List.mem_filter.mpr ⟨hi,by simp⟩
  have hy : y.Nodup := hx.filter _
  change (x.filter fun j => (j != i) && (c j == c i)).length = _
  rw [← List.filter_filter,← hy.erase_eq_filter i,List.length_erase_of_mem hh,
    List.count_eq_length_filter,List.filter_map,List.length_map]
  rfl

lemma cluster_counts (n : ℕ) (c : ℕ → ℕ) (hx : x.Nodup) :
    counts (cluster n c) x = histogram (x.map c) := by
  funext d
  rw [counts,histogram,List.map_map]
  exact congrArg (List.count d) (List.map_congr_left fun _ hi => cluster_degree n c hx hi)

lemma selected_sublist (u : List Bool) (x : List ℕ) : (selectBits u x).Sublist x := by
  induction u generalizing x with
  | nil => simp [selectBits]
  | cons b u ih =>
    cases x with
    | nil => cases b <;> simp [selectBits]
    | cons a x =>
      cases b
      · exact (ih x).cons a
      exact (ih x).cons_cons a

lemma selected_map (u : List Bool) (x : List ℕ) (c : ℕ → ℕ) :
    (selectBits u x).map c = selectBits u (x.map c) := by
  induction u generalizing x with
  | nil => simp [selectBits]
  | cons b u ih => cases x <;> cases b <;> simp [selectBits,ih]

def color (x : List ℕ) (i : ℕ) := x[i]?.getD 0

lemma color_list (hx : x.length = n) : (List.range n).map (color x) = x := by
  apply List.ext_getElem
  · simp [hx]
  intro i hi hj
  simp [color,List.getElem?_eq_getElem hj]

lemma target_cluster (hx : x.length = n) :
    target (cluster n (color x)) = histogram x := by
  rw [target,cluster_counts n _ List.nodup_range,color_list hx]

lemma cluster_observation (hx : x.length = n) (p : Parameter) (f : Test) :
    (observation p (cluster n (color x))).E f = (trace p x).E (fun y => f (histogram y)) := by
  simp only [observation,eval_push,trace,List.length_range,hx]
  apply econgr
  intro u _
  rw [cluster_counts n _ (List.nodup_range.sublist (selected_sublist u _)),
    selected_map,color_list hx]

end

end TruthMines.DegreeTrace
