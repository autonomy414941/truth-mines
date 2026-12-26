module

public import Mathlib.Combinatorics.Configuration
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Statement for the Unconditional Lower Bound on the p-Rank of Finite Projective Planes

Defines the point-by-line incidence matrix `incidence` and states `Claim.incidence_rank_bound`.
-/

@[expose] public noncomputable section

open Configuration Configuration.ProjectivePlane Matrix
open scoped Classical

namespace TruthMines.Results.PlaneRank

/-- The point-by-line incidence matrix over the given field. -/
def incidence (K P L : Type*) [Field K] [Membership P L] : Matrix P L K :=
  .of fun x l => if x ∈ l then 1 else 0

/-- For every finite projective plane and every field of characteristic dividing the order `n`,
the incidence rank `r` satisfies `(r - 1)² ≥ n³ + max (n.choose 2) ((m³ - m) / 4)` for each
natural `m` with `2m < n` and `m⁴ ≤ n³`. -/
def Claim.incidence_rank_bound.{u_1, u_2, u_3} : Prop :=
  ∀ (K : Type u_1) (P : Type u_2) (L : Type u_3) [Field K] [Membership P L]
    [Fintype P] [Fintype L] [ProjectivePlane P L],
    (order P L : K) = 0 →
    ∀ (m : ℕ), 2 * m < order P L → m ^ 4 ≤ (order P L) ^ 3 →
      let n := order P L
      4 * n ^ 3 + max (4 * n.choose 2) (m ^ 3 - m) ≤ 4 * ((incidence K P L).rank - 1) ^ 2

end TruthMines.Results.PlaneRank
