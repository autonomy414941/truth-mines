module

public import TruthMines.Results.OpenSectionComparison.Statement


/-! Width and iterated derivatives on a filtered lattice. -/

public section

namespace TruthMines.Results.OpenSectionComparison

universe u

namespace Filtered

variable {w s : ℕ} (F : Filtered.{u} w s)

theorem iterate (l : List F.dir) (j : ℕ) (x : F.L) (hx : F.V j x) :
    F.V (j + l.length * s) (l.foldl (fun y i => F.D i y) x) := by
  induction l generalizing j x with
  | nil => simpa using hx
  | cons i l ih =>
    simp only [List.length_cons, List.foldl_cons]
    rw [Nat.succ_mul, ← Nat.add_assoc, Nat.add_right_comm]
    exact ih (j + s) (F.D i x) (F.shift i j x hx)

theorem descend (l : List F.dir) (x : F.L) :
    F.proj (l.foldl (fun y i => F.D i y) x) =
      l.foldl (fun y i => F.act i y) (F.proj x) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons]
    rw [ih, F.induced]

theorem annihilate (l : List F.dir) (h : w < l.length * s) (x : F.Q) :
    l.foldl (fun y i => F.act i y) x = 0 := by
  obtain ⟨y, rfl⟩ := F.onto x
  rw [← F.descend]
  exact F.bound (0 + l.length * s) _ (by omega) (F.iterate l 0 y (F.initial y))

end Filtered

end TruthMines.Results.OpenSectionComparison
