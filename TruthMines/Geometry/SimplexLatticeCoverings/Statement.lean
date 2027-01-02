module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.GroupTheory.Index
public import Mathlib.Basic.Real.Basic

/-!
# Statements for Thinner Lattice Coverings by Simplices

Declares integer grid and real simplex coverings (`Grid`, `GridCover`, `SimplexCover`),
zero-sum direction syndromes (`directions`, `Reaches`, `gridRadius`, `quotientOrder`),
density formulas (`density`, `centroidDensity`), the general quotient-lifting theorem
(`Claim.lift_cover`), the universal improvement for `d ≥ 5` (`Claim.improved_cover`),
and explicit dimension bounds (`Claim.bound_dim_4`, `Claim.bound_dim_5`,
`Claim.bound_dim_6`, `Claim.bound_dim_8`, `Claim.bound_dim_12`).
-/

@[expose] public section

open Finset

namespace TruthMines.Geometry.SimplexLatticeCoverings

abbrev Grid (d : ℕ) := Fin d → ℤ

/-- The translates of the integer simplex of radius `k` cover the grid. -/
def GridCover {d : ℕ} (L : AddSubgroup (Grid d)) (k : ℤ) : Prop :=
  ∀ x : Grid d, ∃ l ∈ L, l ≤ x ∧ ∑ i, (x i - l i) ≤ k

/-- The translates of the closed coordinate simplex of radius `r` cover real space. -/
def SimplexCover {d : ℕ} (L : AddSubgroup (Grid d)) (r : ℤ) : Prop :=
  ∀ x : Fin d → ℝ, ∃ l ∈ L, (∀ i, (l i : ℝ) ≤ x i) ∧ ∑ i, (x i - l i) ≤ (r : ℝ)

/-- The extra direction is the negative sum of the others. -/
def directions {d : ℕ} {G : Type*} [AddCommGroup G] (g : Fin d → G) : Option (Fin d) → G
  | none => -∑ i, g i
  | some i => g i

/-- Sums of at most `r` elements, with repetitions. -/
def Reaches {G : Type*} [AddCommGroup G] {ι : Type*} (a : ι → G) (r : ℕ) (x : G) : Prop :=
  ∃ l : List ι, l.length ≤ r ∧ (l.map a).sum = x

/-- The grid radius of the new cover. -/
def gridRadius (d r : ℕ) : ℤ := ↑(d * (d - 1) / 2 : ℕ) + ((d : ℤ) + 1) * r

/-- Order of the finite quotient used for one correction. -/
def quotientOrder (d : ℕ) := if d % 4 = 0 then d + 1 else d + 2

/-- The standard simplex volume / index expression for a full-rank grid lattice. -/
noncomputable def density {d : ℕ} (L : AddSubgroup (Grid d)) (R : ℤ) : ℝ :=
  (R : ℝ) ^ d / ((d.factorial : ℝ) * L.index)

/-- Density of the centroid construction, the reciprocal of its efficiency. -/
noncomputable def centroidDensity (d : ℕ) : ℝ :=
  ((d : ℝ) + 1) * (d : ℝ) ^ d / (2 ^ d * (d.factorial : ℝ))

/-- Lift a diameter bound for a zero-sum generating tuple in a finite abelian group to
a simplex covering, retaining the group order as an index factor. -/
def Claim.lift_cover.{u} : Prop :=
  ∀ {d : ℕ} {G : Type u} [AddCommGroup G] [Fintype G],
    0 < d → ∀ (r : ℕ) (g : Fin d → G),
      (∀ a, Reaches (directions g) r a) →
      ∃ L : AddSubgroup (Grid d), L.index = Fintype.card G * (d + 1) ^ (d - 1) ∧
        GridCover L (gridRadius d r) ∧ SimplexCover L (gridRadius d r + d)

/-- Explicit dimension-4 covering strictly improving the centroid bound and below 3. -/
def Claim.bound_dim_4 : Prop :=
  ∃ L : AddSubgroup (Grid 4), L.index = 2255 ∧ GridCover L 16 ∧ SimplexCover L 20 ∧
    density L 20 = 4000 / 1353 ∧ density L 20 < 3 ∧ density L 20 < centroidDensity 4

/-- Explicit dimension-5 covering with density 2401 / 640. -/
def Claim.bound_dim_5 : Prop :=
  ∃ L : AddSubgroup (Grid 5), L.index = 9072 ∧ GridCover L 16 ∧ SimplexCover L 21 ∧
    density L 21 = 2401 / 640

/-- Explicit dimension-6 covering with density 224 / 45. -/
def Claim.bound_dim_6 : Prop :=
  ∃ L : AddSubgroup (Grid 6), L.index = 134456 ∧ GridCover L 22 ∧ SimplexCover L 28 ∧
    density L 28 = 224 / 45

/-- An explicit covering strictly improving the centroid construction in every dimension
at least five. -/
def Claim.improved_cover : Prop :=
  ∀ {d : ℕ}, 5 ≤ d →
    ∃ L : AddSubgroup (Grid d), L.index = quotientOrder d * (d + 1) ^ (d - 1) ∧
      GridCover L (gridRadius d 1) ∧ SimplexCover L (gridRadius d 1 + d) ∧
      density L (gridRadius d 1 + d) =
        ((d : ℝ) + 1) * ((d : ℝ) + 2) ^ d / (2 ^ d * (d.factorial : ℝ) * quotientOrder d) ∧
      density L (gridRadius d 1 + d) < centroidDensity d

/-- Explicit dimension-8 two-correction covering with density 6561 / 700. -/
def Claim.bound_dim_8 : Prop :=
  ∃ L : AddSubgroup (Grid 8), L.index = 191318760 ∧ GridCover L 46 ∧ SimplexCover L 54 ∧
    density L 54 = 6561 / 700 ∧ density L 54 < 78125 / 8064

/-- Explicit dimension-12 two-correction covering with density 109051904 / 4209975. -/
def Claim.bound_dim_12 : Prop :=
  ∃ L : AddSubgroup (Grid 12), L.index = 129035548370664 ∧
    GridCover L 92 ∧ SimplexCover L 104 ∧
    density L 104 = 109051904 / 4209975 ∧ density L 104 < 1977326743 / 68428800

end TruthMines.Geometry.SimplexLatticeCoverings
