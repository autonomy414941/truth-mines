module

public import TruthMines.Results.SimplexLatticeCoverings.Grid

@[expose] public section

/-!
# A lattice of index 2255 covering by the 4-simplex of radius 20

The basis is obtained by deleting the last row and column of a circulant
with first column (7, 2, -4, -1, -4). The certificate lists coefficient
vectors, so membership of every move in the column lattice is automatic.
-/

namespace TruthMines.Results.SimplexLatticeCoverings
open Finset Matrix

variable {d : ℕ}

/-- Remove the upper orthant based at each positive-weight move. A box
missing a move can pass to the next one unchanged. Otherwise we retain
the subboxes lying strictly below one of the positive coordinates. -/
private def checkBoxes (k : ℤ) : List (Grid d) → Grid d → Bool
  | [], b => decide ((∑ i, b i) ≤ k)
  | w :: ws, b =>
    if w ≤ b ∧ 0 < ∑ i, w i then
      (List.finRange d).all fun j => decide (w j ≤ 0) ||
        checkBoxes k ws (Function.update b j (w j - 1))
    else checkBoxes k ws b

private theorem boxes_sound (k : ℤ) (L : AddSubgroup (Grid d)) (y : Grid d)
    (hy : 0 ≤ y) (hr : Reduced L y) (ws : List (Grid d)) (hw : ∀ w ∈ ws, w ∈ L)
    (b : Grid d) (hb : y ≤ b) (ok : checkBoxes k ws b = true) : ∑ i, y i ≤ k := by
  induction ws generalizing b with
  | nil =>
    simp only [checkBoxes, decide_eq_true_eq] at ok
    exact (sum_le_sum (fun i _ => hb i)).trans ok
  | cons w ws ih =>
    have htail : ∀ v ∈ ws, v ∈ L := fun v h => hw v (List.mem_cons_of_mem _ h)
    rw [checkBoxes] at ok
    split at ok
    · rename_i h
      have hn : ¬ (∀ i, w i ≤ y i) :=
        fun he => (hr w (hw w (by simp)) he).not_gt h.2
      obtain ⟨j, hj⟩ := not_forall.mp hn
      have hp : 0 < w j := lt_of_le_of_lt (hy j) (not_le.mp hj)
      have branch := List.all_eq_true.mp ok j (List.mem_finRange j)
      simp only [decide_eq_false hp.not_ge, Bool.false_or] at branch
      refine ih htail _ ?_ branch
      intro i
      by_cases he : i = j
      · subst i
        rw [Function.update_self]
        exact Int.le_sub_one_of_lt (not_le.mp hj)
      · rw [Function.update_of_ne he]
        exact hb i
    · exact ih htail b hb ok

private theorem cover_of_moves (A : Matrix (Fin d) (Fin d) ℤ) (ha : A.det ≠ 0)
    (k : ℕ) (moves : List (Grid d))
    (ok : checkBoxes (k : ℤ) (moves.map A.mulVec) (fun _ => k + 1) = true) :
    GridCover (columns A) k := by
  apply gridCover_of_reduced (by rw [columns_index ha]; exact Int.natAbs_ne_zero.mpr ha)
  intro y hy hr
  let b : Grid d := fun _ => k + 1
  let u := y ⊓ b
  have hu : 0 ≤ u := le_inf hy (fun i => by change (0 : ℤ) ≤ k + 1; omega)
  have hur : Reduced (columns A) u :=
    fun w hw he => hr w hw (he.trans inf_le_left)
  have hm : ∀ w ∈ moves.map A.mulVec, w ∈ columns A := by
    intro w hw
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hw
    exact ⟨z, rfl⟩
  have hs := boxes_sound k _ u hu hur _ hm b inf_le_right ok
  have heq : y = u := by
    funext i
    have hle := (single_le_sum (s := univ) (f := u) (fun j _ => hu j) (mem_univ i)).trans hs
    change min (y i) (↑k + 1) ≤ ↑k at hle
    change y i = min (y i) (↑k + 1)
    omega
  rwa [heq]

def pentagonalBasis : Matrix (Fin 4) (Fin 4) ℤ :=
  !![ 7, -4, -1, -4;
      2,  7, -4, -1;
     -4,  2,  7, -4;
     -1, -4,  2,  7]

private def moves : List (Grid 4) :=
  [![-1, -1, 1, -1], ![2, 0, 1, 0], ![1, 0, 1, 2],
   ![1, 2, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 0],
   ![1, 0, 0, 0], ![0, -1, 0, -1], ![1, 0, 1, 1],
   ![1, 1, 0, 1], ![0, 0, 1, 1], ![0, 1, 1, 0],
   ![1, 1, 0, 0], ![2, 1, 2, 2], ![0, -1, 1, 1],
   ![0, 0, 1, -1], ![1, -1, 0, 0], ![1, 1, 1, 2],
   ![2, 2, 1, 1], ![0, -1, 1, -1], ![1, 1, 0, 2],
   ![2, 0, 1, 1], ![0, 0, 0, -1], ![1, 1, 1, 1],
   ![1, 0, 0, 1], ![1, 0, 1, 0], ![0, 1, 1, 1],
   ![1, 1, 1, 0], ![0, -1, 1, 0], ![1, 1, 2, 0],
   ![2, 1, 1, 1], ![1, -1, 1, 0], ![2, 1, 1, 2]]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem pentagonal_cover :
    (columns pentagonalBasis).index = 2255 ∧ GridCover (columns pentagonalBasis) 16 ∧
    SimplexCover (columns pentagonalBasis) 20 := by
  have hd : pentagonalBasis.det = 2255 := by decide +kernel
  have hn : pentagonalBasis.det ≠ 0 := by rw [hd]; decide
  have grid : GridCover (columns pentagonalBasis) 16 :=
    cover_of_moves pentagonalBasis hn 16 moves (by decide +kernel)
  exact ⟨by rw [columns_index hn, hd]; decide, grid, grid.real⟩

end TruthMines.Results.SimplexLatticeCoverings
