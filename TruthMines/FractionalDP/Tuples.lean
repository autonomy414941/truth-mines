module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# A weighted count of common neighbors
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.FractionalDP

variable {V : Type*}

open SimpleGraph

variable {G : SimpleGraph V} {t : ℕ} {w : V → ℝ} {c : ℝ}

/-- No complete bipartite graph with parts of size t inside B.
The two parts are automatically disjoint since the graph is loopless. -/
def Sparse (G : SimpleGraph V) (t : ℕ) (B : Finset V) : Prop :=
  ∀ R ⊆ B, ∀ A ⊆ B, #R = t → #A = t → G.IsCompleteBetween R A → False

/-- Exclusion of the (not necessarily induced) complete tripartite graph
with parts of sizes 1, t, t. -/
def FanFree (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∀ (x : V) (B : Finset V), (∀ j ∈ B, G.Adj x j) → Sparse G t B

/-- Weight of neighbors in the monitored set. -/
def mass (G : SimpleGraph V) (B : Finset V) (w : V → ℝ) (i : V) : ℝ :=
  ∑ j ∈ B.filter (G.Adj i), w j

/-- Discount enough weight to extend any tuple of fewer than t vertices
by a new, distinct member. -/
def excess (G : SimpleGraph V) (t : ℕ) (c : ℝ) (B : Finset V)
    (w : V → ℝ) (i : V) : ℝ := max 0 (mass G B w i - t * (2*c))

private theorem extend_tuple (B A : Finset V) (i : V) (hA : #A ≤ t)
    (hw : ∀ j, 0 ≤ w j) (hc : 0 ≤ c) (hb : ∀ j, w j ≤ 2*c) :
    excess G t c B w i ≤ ∑ j ∈ B, if j ∉ A ∧ G.Adj i j then w j else 0 := by
  rw [← sum_filter]
  apply max_le (sum_nonneg fun j _ => hw j)
  rw [sub_le_iff_le_add]
  let F := B.filter (G.Adj i)
  have he : F.filter (fun j => j ∉ A) = B.filter fun j => j ∉ A ∧ G.Adj i j := by
    ext j
    simp [F, and_left_comm, and_comm]
  change ∑ j ∈ F, w j ≤ _
  rw [← sum_filter_add_sum_filter_not F (fun j => j ∈ A), he, add_comm]
  apply add_le_add_right
  calc
    _ ≤ ∑ _j ∈ A, 2*c := by
      exact (sum_le_sum_of_subset_of_nonneg
        (show F.filter (fun j => j ∈ A) ⊆ A from fun _ hj => (mem_filter.mp hj).2)
        (fun j _ _ => hw j)).trans (sum_le_sum fun j _ => hb j)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (by positivity)

private theorem remaining_tuples
    {B : Finset V} (free : Sparse G t B)
    (hw : ∀ j, 0 ≤ w j) (hc : 0 ≤ c) (hb : ∀ j, w j ≤ 2*c)
    (k : ℕ) (R A : Finset V) (hr : R ⊆ B) (hs : A ⊆ B) (ha : #A + k = t)
    (cross : ∀ i ∈ R, ∀ j ∈ A, G.Adj i j) :
    ∑ i ∈ R, excess G t c B w i ^ k ≤ (t : ℝ) * (∑ j ∈ B, w j)^k := by
  induction k generalizing R A with
  | zero =>
    have small : #R ≤ t := by
      by_contra! h
      obtain ⟨U, hu, eq⟩ := exists_subset_card_eq h.le
      exact free U (hu.trans hr) A hs eq (by omega) (fun i hi j hj => cross i (hu hi) j hj)
    simp only [pow_zero, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast small
  | succ k ih =>
    let e := excess G t c B w
    calc
      _ ≤ ∑ i ∈ R, ∑ j ∈ B, if j ∉ A ∧ G.Adj i j then w j * e i ^ k else 0 := by
        apply sum_le_sum
        intro i hi
        rw [pow_succ', show (∑ j ∈ B, if j ∉ A ∧ G.Adj i j then w j * e i ^ k else 0)
          = (∑ j ∈ B, if j ∉ A ∧ G.Adj i j then w j else 0) * e i ^ k by
            simp [sum_mul, ite_mul]]
        exact mul_le_mul_of_nonneg_right (extend_tuple B A i (by omega) hw hc hb)
          (pow_nonneg (le_max_left _ _) _)
      _ ≤ ∑ j ∈ B, w j * ((t : ℝ) * (∑ u ∈ B, w u)^k) := by
        rw [sum_comm]
        apply sum_le_sum
        intro j hj
        rw [← sum_filter, ← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (hw j)
        by_cases h : j ∈ A
        · simp only [h, not_true, false_and, filter_false, sum_empty]
          exact mul_nonneg (by positivity) (pow_nonneg (sum_nonneg fun u _ => hw u) _)
        refine ih _ (insert j A) ((filter_subset _ _).trans hr) (insert_subset hj hs) (by rw [card_insert_of_notMem h]; omega) ?_
        intro i hi u hu
        obtain ⟨hi, _, adj⟩ := mem_filter.mp hi
        rcases mem_insert.mp hu with rfl | hu
        · exact adj
        exact cross i hi u hu
      _ = _ := by rw [← sum_mul, pow_succ]; ring

/-- The sum over rows costs at most t times the total column weight to
power t, irrespective of how many rows there are. -/
theorem tuple_bound {B : Finset V} (free : Sparse G t B)
    (hw : ∀ j, 0 ≤ w j) (hc : 0 ≤ c) (hb : ∀ j, w j ≤ 2*c) {R : Finset V} (hr : R ⊆ B) :
    ∑ i ∈ R, excess G t c B w i ^ t ≤ (t : ℝ) * (∑ j ∈ B, w j)^t :=
  remaining_tuples free hw hc hb t R ∅ hr (empty_subset _) (by simp) (by simp)

end TruthMines.FractionalDP
