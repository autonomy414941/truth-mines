module

public import TruthMines.Results.NikodymNeighborhoods.Sweep

/-!
# Small horizontal sections from the first binary decisions

At the i-th meeting height, all later bits together contribute at
most 2⁻ⁱ/n. There are at most 2ⁱ prefixes for each initial line.
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Results.NikodymNeighborhoods

open scoped Classical

def prefixes (S : Finset Plane) (A b : ℝ) (n : ℕ) := Greedy.prefixes S (increment A b n)

lemma prefixes_count (S : Finset Plane) (A b : ℝ) (n i : ℕ) :
    (prefixes S A b n i).card ≤ S.card * 2^i :=
  Greedy.count S _ i

lemma sweep_mem {S : Finset Plane} {l : Plane} (hl : l ∈ S)
    (A b : ℝ) (n : ℕ) (p : Plane) (i : ℕ) :
    sweep A b n p l i ∈ prefixes S A b n i :=
  Greedy.mem hl _ p i

variable {A : ℝ}

lemma tail_estimate (hA : 0 < A) (b y : ℝ) (n : ℕ) (p l : Plane)
    {i j : ℕ} (hij : i ≤ j) :
    |eval (sweep A b n p l j) y - eval (sweep A b n p l i) y| +
      A * dyad j * (|meet b n j-y| + 1/n) ≤
      A * dyad i * (|meet b n i-y| + 1/n) := by
  apply Greedy.tail p l y hij hA (step := increment A b n)
    (g := fun j => |meet b n j-y|) (D := 1/n)
  · intro j _
    have h : eval (increment A b n j) y = A * dyad (j+1) * (meet b n j - y) := by
      simpa only [Greedy.eval_add,add_right_inj] using eval_step A b n j l y
    rw [h,abs_mul,abs_of_pos (mul_pos hA (dyad_pos (j+1)))]
  intro j _
  rw [meet_succ,add_sub_right_comm]
  simpa only [abs_of_nonneg (by positivity : 0 ≤ (1:ℝ)/n)] using
    abs_add_le (meet b n j-y) (1/(n:ℝ))

def index (b y : ℝ) (n : ℕ) := ⌊(y-b)*n⌋₊

lemma index_bounds {n : ℕ} {b y : ℝ} (hn : 0 < n) (hy : y ∈ Icc b (b+1)) :
    index b y n ≤ n ∧ |meet b n (index b y n)-y| ≤ 1/n := by
  have h0 := sub_nonneg.mpr hy.1
  have hn' : 0 < (n:ℝ) := by positivity
  have hd : 0 ≤ (y-b)*n := by positivity
  unfold index meet
  refine ⟨Nat.floor_le_of_le ((mul_le_of_le_one_left hn'.le) (by linarith [hy.2])), ?_⟩
  have hu := Nat.lt_floor_add_one ((y-b)*n)
  have hl := Nat.floor_le hd
  generalize ⌊(y-b)*n⌋₊ = k at *
  rw [abs_le]
  constructor <;> field_simp <;> linarith

theorem near_prefix (hA : 0 < A) (h1 : A ≤ 1) {n : ℕ} (hn : 0 < n) {b y : ℝ}
    (hy : y ∈ Icc b (b+1)) (p l : Plane) :
    |eval (sweep A b n p l (3*n)) y - eval (sweep A b n p l (index b y n)) y| ≤
      2 * dyad (index b y n) / n := by
  obtain ⟨hi,hd⟩ := index_bounds hn hy
  have H := tail_estimate hA b y n p l
    (show index b y n ≤ 3*n by omega)
  refine (le_add_of_nonneg_right ?_).trans (H.trans ?_)
  · have := dyad_pos (3*n)
    positivity
  have hp := dyad_pos (index b y n)
  refine (mul_le_mul (mul_le_of_le_one_left hp.le h1) (add_le_add hd le_rfl)
    (by positivity) hp.le).trans (le_of_eq ?_)
  ring

end TruthMines.Results.NikodymNeighborhoods
