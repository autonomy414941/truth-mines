module

public import TruthMines.Results.DiscreteCircle.Dual

/-! # A 41-square filling of twice the 14-cycle

The ordering of each quadruple specifies the orientation. After
subtracting two copies of the rim, the list of directed sides agrees
up to permutation with its reversal (each edge individually reversed).
-/

@[expose] public section

namespace TruthMines.Results.DiscreteCircle

private def solution : List Square :=
  [⟨32, 96, 64, 0⟩, ⟨4, 68, 64, 0⟩, ⟨0, 1, 33, 32⟩, ⟨0, 1, 5, 4⟩,
   ⟨96, 32, 48, 112⟩, ⟨96, 64, 68, 100⟩, ⟨96, 100, 116, 112⟩, ⟨56, 120, 112, 48⟩,
   ⟨32, 33, 49, 48⟩, ⟨48, 49, 57, 56⟩, ⟨120, 112, 116, 124⟩, ⟨56, 57, 121, 120⟩,
   ⟨120, 121, 125, 124⟩, ⟨4, 10, 74, 68⟩, ⟨68, 74, 102, 100⟩, ⟨116, 100, 102, 118⟩,
   ⟨116, 118, 126, 124⟩, ⟨10, 4, 5, 13⟩, ⟨10, 13, 29, 26⟩, ⟨26, 83, 74, 10⟩,
   ⟨110, 126, 118, 102⟩, ⟨74, 83, 103, 102⟩, ⟨102, 103, 111, 110⟩, ⟨124, 125, 127, 126⟩,
   ⟨110, 111, 127, 126⟩, ⟨1, 3, 35, 33⟩, ⟨35, 83, 49, 33⟩, ⟨26, 29, 61, 57⟩,
   ⟨61, 125, 121, 57⟩, ⟨57, 49, 83, 26⟩, ⟨5, 1, 3, 7⟩, ⟨5, 7, 15, 13⟩,
   ⟨13, 15, 31, 29⟩, ⟨31, 63, 61, 29⟩, ⟨125, 61, 63, 127⟩, ⟨3, 7, 39, 35⟩,
   ⟨35, 39, 103, 83⟩, ⟨7, 15, 47, 39⟩, ⟨39, 47, 111, 103⟩, ⟨31, 63, 47, 15⟩,
   ⟨111, 47, 63, 127⟩]

private abbrev Sides := List (ℕ × ℕ)

private def sides (q : Square) : Sides :=
  [(q.a, q.b), (q.b, q.c), (q.c, q.d), (q.d, q.a)]

private def boundary : Sides :=
  ((List.range 7).map fun i ↦ (rise i, rise (i+1))) ++
  ((List.range 7).map fun i ↦ (fall 7 i, fall 7 (i+1)))

private def residue : Sides :=
  solution.flatMap sides ++ (boundary ++ boundary).map Prod.swap

private theorem adjacency : solution.all (Square.check 7) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem cancellation : residue.Perm (residue.map Prod.swap) := by
  apply List.isPerm_iff.mp
  decide +kernel

private def integral (w : Weight) (L : Sides) : ℤ := (L.map fun e ↦ w e.1 e.2).sum

private theorem add (w : Weight) (L M : Sides) :
    integral w (L ++ M) = integral w L + integral w M := by
  simp [integral]

private theorem neg {w : Weight} (hw : Skew w) (L : Sides) :
    integral w (L.map Prod.swap) = -integral w L := by
  induction L with
  | nil => simp [integral]
  | cons e L ih =>
    rw [List.map_cons]
    change w e.2 e.1 + integral w (L.map Prod.swap) = -(w e.1 e.2 + integral w L)
    rw [ih, hw e.2 e.1]
    omega

private theorem expand (w : Weight) (Q : List Square) :
    integral w (Q.flatMap sides) = total w Q := by
  induction Q with
  | nil => rfl
  | cons q Q ih =>
    rw [List.flatMap_cons, add, ih]
    simp [integral, total, sides, Square.value, add_assoc]

private theorem integral_boundary (w : Weight) : integral w boundary = rim w 7 := by
  rw [boundary, add]
  simp [integral, rim, segment, Function.comp_def]

theorem double_seven : Possible 7 2 41 := by
  refine ⟨solution, ⟨fun q hq ↦ Square.check_iff.mp (List.all_eq_true.mp adjacency q hq),
    ?_⟩, rfl⟩
  intro w hw
  have he : integral w residue = integral w (residue.map Prod.swap) :=
    (cancellation.map (fun e : ℕ × ℕ ↦ w e.1 e.2)).sum_eq
  rw [neg hw, residue, add, expand, neg hw, add, integral_boundary] at he
  omega

end TruthMines.Results.DiscreteCircle
