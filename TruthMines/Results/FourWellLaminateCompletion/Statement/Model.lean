module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Convex.Function

/-! Exact finite rank-one splitting in real two-row matrices, retaining the
mass at each prescribed well. Correcting leaves have first row zero, with no
bound on their mass, their number, or their second-row locations. -/
@[expose] public noncomputable section
namespace TruthMines.Results.FourWellLaminateCompletion

abbrev Row (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin 2) (Fin n) ℝ

def rows {n : ℕ} (p q : Row n) : Mat n := fun i j => if i = 0 then p j else q j

/-- The difference has rank at most one: its first row vanishes, or its
second row is a multiple of its first row. -/
def Compatible {n : ℕ} (A B : Mat n) : Prop :=
  A 0 = B 0 ∨ ∃ r : ℝ, A 1 - B 1 = r • (A 0 - B 0)

/-- All two-by-two minors, for a matrix whose rows are p and q. -/
def minor {n : ℕ} (p q : Row n) (i j : Fin n) : ℝ := p i*q j-p j*q i

/-- A finite binary splitting tree. The final index records the original
positive weights by label, even if a label occurs at several leaves. -/
inductive Split {k n : ℕ} (A : Fin k → Mat n) : ℝ → Mat n → (Fin k → ℝ) → Prop
  | well (i : Fin k) (u : ℝ) (hu : 0 < u) :
      Split A u (A i) (Pi.single i u)
  | plane (q : Row n) (u : ℝ) (hu : 0 < u) : Split A u (rows 0 q) 0
  | join {B C D : Mat n} {u v : ℝ} {m m' : Fin k → ℝ}
      (l : Split A u B m) (r : Split A v C m') (rankOne : Compatible B C)
      (centre : (u+v) • D = u • B + v • C) : Split A (u+v) D (m+m')

/-- The unconstrained second row at the root is nevertheless the prescribed
one; the correction alone must therefore preserve that same barycentre
whenever the input has the indicated mean. -/
def Completes {k n : ℕ} (A : Fin k → Mat n) (w : Fin k → ℝ) (q : Row n) : Prop :=
  ∃ M : ℝ, Split A M (rows 0 q) w

/-- The two oriented positive first-row rays can be collapsed onto the same
first row, or their affine second-row lines meet. Zero first rows are handled
separately in the merge criterion. -/
def Incident {n : ℕ} (p q p' q' : Row n) : Prop :=
  p = 0 ∨ p' = 0 ∨ (∃ t : ℝ, 0 < t ∧ p' = t • p) ∨
    ∃ r s : ℝ, q+r • p = q'+s • p'

end TruthMines.Results.FourWellLaminateCompletion
end
