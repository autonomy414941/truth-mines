module

public import TruthMines.Results.PermutationArrays.Extension
import Mathlib.Data.Fin.VecNotation

/-!
# Residual arrays for 6 and 10 new symbols

These are inputs to the quadratic construction at the two non-prime-power
offsets appearing in the improvements below length 600. The 6-symbol array
was found by clique search. The 10-symbol array is the construction of
Janiszczak and Staszewski, *An improved Bound for Permutation Arrays of
length 10*, Theorem 5(1), expanded on the alphabet starting at zero.
-/

@[expose] public section

namespace TruthMines.Results.PermutationArrays

private theorem of_table {n m : ℕ} (hn : 2 ≤ n) (f : Fin m → Fin n → Fin n)
    (inj : ∀ i x y, f i x = f i y → x = y)
    (sep : ∀ i j, i ≠ j → (Finset.univ.filter fun x => f i x = f j x).card ≤ 1) :
    HasArray n m := by
  refine hasArray_of_rows (Fintype.card_fin n) (Fintype.card_fin m) hn f
    (fun i _ _ => inj i _ _) ?_
  intro i j h x y hx hy
  exact Finset.card_le_one.mp (sep i j h) x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
    y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)

private def rows6 : Fin 18 → Fin 6 → Fin 6 :=
  ![![0, 1, 2, 3, 4, 5],
    ![0, 2, 1, 4, 5, 3],
    ![0, 3, 4, 5, 1, 2],
    ![0, 4, 5, 2, 3, 1],
    ![1, 0, 2, 5, 3, 4],
    ![1, 3, 0, 4, 2, 5],
    ![1, 5, 3, 2, 4, 0],
    ![2, 0, 5, 1, 4, 3],
    ![2, 4, 3, 0, 1, 5],
    ![2, 5, 1, 3, 0, 4],
    ![3, 1, 0, 2, 5, 4],
    ![3, 2, 4, 1, 0, 5],
    ![3, 4, 1, 5, 2, 0],
    ![4, 2, 5, 3, 1, 0],
    ![4, 3, 2, 0, 5, 1],
    ![4, 5, 0, 1, 3, 2],
    ![5, 0, 4, 3, 2, 1],
    ![5, 1, 3, 4, 0, 2]]

theorem length6 : HasArray 6 18 :=
  of_table (by decide) rows6 (by decide +kernel) (by decide +kernel)

private def rows10 : Fin 49 → Fin 10 → Fin 10 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![1, 9, 5, 6, 2, 7, 4, 8, 0, 3],
    ![8, 4, 5, 1, 6, 3, 9, 0, 2, 7],
    ![3, 4, 0, 5, 2, 8, 7, 9, 6, 1],
    ![3, 7, 4, 1, 9, 6, 8, 2, 0, 5],
    ![6, 3, 0, 8, 5, 9, 1, 2, 4, 7],
    ![2, 7, 9, 4, 8, 0, 1, 5, 6, 3],
    ![6, 8, 3, 9, 7, 0, 4, 1, 2, 5],
    ![9, 2, 8, 6, 7, 3, 0, 5, 4, 1],
    ![1, 2, 6, 5, 4, 0, 8, 3, 9, 7],
    ![1, 5, 4, 3, 7, 9, 2, 0, 6, 8],
    ![4, 3, 2, 6, 8, 1, 7, 0, 9, 5],
    ![2, 1, 5, 9, 0, 6, 7, 3, 4, 8],
    ![0, 4, 8, 7, 5, 6, 2, 1, 9, 3],
    ![3, 9, 6, 4, 5, 1, 0, 7, 2, 8],
    ![8, 5, 3, 4, 0, 7, 6, 2, 9, 1],
    ![4, 2, 3, 7, 6, 5, 1, 9, 0, 8],
    ![3, 8, 9, 6, 0, 5, 2, 4, 1, 7],
    ![9, 8, 5, 7, 4, 1, 3, 2, 6, 0],
    ![9, 4, 6, 3, 0, 2, 1, 8, 7, 5],
    ![3, 5, 2, 7, 1, 0, 9, 8, 4, 6],
    ![4, 1, 6, 0, 7, 8, 9, 2, 5, 3],
    ![0, 5, 7, 6, 9, 8, 1, 3, 2, 4],
    ![4, 6, 5, 8, 9, 0, 2, 7, 3, 1],
    ![5, 4, 9, 8, 7, 1, 6, 3, 0, 2],
    ![2, 8, 7, 3, 5, 4, 9, 6, 0, 1],
    ![9, 6, 2, 4, 3, 8, 5, 1, 0, 7],
    ![5, 1, 3, 2, 9, 4, 0, 8, 6, 7],
    ![0, 2, 1, 8, 3, 7, 9, 4, 6, 5],
    ![1, 0, 9, 2, 6, 8, 3, 7, 4, 5],
    ![7, 8, 1, 5, 9, 2, 6, 0, 4, 3],
    ![9, 0, 4, 8, 1, 5, 7, 6, 2, 3],
    ![7, 3, 9, 0, 4, 6, 5, 8, 2, 1],
    ![1, 4, 7, 9, 8, 5, 0, 2, 3, 6],
    ![3, 6, 8, 9, 4, 7, 1, 0, 5, 2],
    ![5, 9, 8, 3, 6, 0, 7, 2, 1, 4],
    ![8, 9, 2, 5, 7, 6, 1, 4, 3, 0],
    ![8, 1, 4, 6, 5, 0, 3, 9, 7, 2],
    ![0, 3, 5, 4, 7, 2, 8, 9, 1, 6],
    ![2, 4, 3, 6, 1, 9, 8, 7, 5, 0],
    ![3, 2, 5, 0, 8, 9, 6, 1, 7, 4],
    ![3, 1, 7, 8, 6, 2, 4, 5, 9, 0],
    ![0, 6, 9, 5, 1, 3, 4, 2, 7, 8],
    ![5, 8, 4, 0, 2, 3, 1, 7, 9, 6],
    ![9, 3, 7, 1, 2, 0, 6, 4, 5, 8],
    ![2, 6, 0, 1, 7, 5, 3, 8, 9, 4],
    ![5, 7, 0, 6, 4, 2, 9, 1, 3, 8],
    ![6, 7, 5, 3, 1, 8, 0, 4, 9, 2],
    ![6, 4, 2, 0, 9, 7, 3, 5, 1, 8]]

theorem length10 : HasArray 10 49 :=
  of_table (by decide) rows10 (by decide +kernel) (by decide +kernel)

end TruthMines.Results.PermutationArrays
