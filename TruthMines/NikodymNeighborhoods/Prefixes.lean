module

public import TruthMines.NikodymNeighborhoods.Sweep

/-!
# Small horizontal sections from the first binary decisions

At the i-th meeting height, all later bits together contribute at
most 2⁻ⁱ/n. There are at most 2ⁱ prefixes for each initial line.
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.NikodymNeighborhoods

open scoped Classical

def prefixes (S : Finset Plane) (A b : ℝ) (n : ℕ) : ℕ → Finset Plane
  | 0 => S
  | i+1 =>
    let T := prefixes S A b n i
    T ∪ T.image (· + increment A b n i)

lemma prefixes_count (S : Finset Plane) (A b : ℝ) (n i : ℕ) :
    (prefixes S A b n i).card ≤ S.card * 2^i := by
  induction i with
  | zero => simp [prefixes]
  | succ i ih =>
    rw [prefixes, pow_succ, ← mul_assoc, mul_two]
    exact (Finset.card_union_le ..).trans (add_le_add ih (Finset.card_image_le.trans ih))

lemma sweep_mem {S : Finset Plane} {l : Plane} (hl : l ∈ S)
    (A b : ℝ) (n : ℕ) (p : Plane) (i : ℕ) :
    sweep A b n p l i ∈ prefixes S A b n i := by
  induction i with
  | zero => exact hl
  | succ i ih =>
    simp only [sweep, prefixes, Finset.mem_union]
    split
    · exact Or.inr (Finset.mem_image_of_mem _ ih)
    · exact Or.inl ih

variable {A : ℝ}

private lemma single_step (hA : 0 < A) (b y : ℝ) (n : ℕ) (p l : Plane) (i : ℕ) :
    |eval (sweep A b n p l (i+1)) y - eval (sweep A b n p l i) y| ≤
      A * dyad (i+1) * |meet b n i - y| := by
  have := dyad_pos (i+1)
  rw [sweep]
  split
  · rw [eval_step, add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : 0 < A*dyad (i+1))]
  · rw [sub_self, abs_zero]
    positivity

lemma tail_estimate (hA : 0 < A) (b y : ℝ) (n : ℕ) (p l : Plane)
    {i j : ℕ} (hij : i ≤ j) :
    |eval (sweep A b n p l j) y - eval (sweep A b n p l i) y| +
      A * dyad j * (|meet b n j-y| + 1/n) ≤
      A * dyad i * (|meet b n i-y| + 1/n) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    have H := abs_sub_le (eval (sweep A b n p l (j+1)) y)
      (eval (sweep A b n p l j) y) (eval (sweep A b n p l i) y)
    have h1 := single_step hA b y n p l j
    have h2 : |meet b n (j+1)-y| ≤ |meet b n j-y| + 1/n := by
      rw [meet_succ, add_sub_right_comm]
      simpa only [abs_of_nonneg (by positivity : 0 ≤ (1:ℝ)/n)] using
        abs_add_le (meet b n j-y) (1/(n:ℝ))
    rw [dyad_succ] at h1 ⊢
    linarith only [ih,H,h1,mul_le_mul_of_nonneg_left h2 (mul_pos hA (dyad_pos j)).le]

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

end TruthMines.NikodymNeighborhoods
