module

public import TruthMines.Core.LinearAlgebra.ArcMatrix
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Statements for Chowdhury Arc Matrices: Fixed-Field Separation and Fan's Interval Converse
-/

@[expose] public section

namespace TruthMines.Results.ChowdhuryArcMatrixRankSeparation

open Matrix TruthMines.Core.LinearAlgebra.ArcMatrix

/-- Projective change of ambient coordinates with an independent scaling of
each point representative. Points index the rows. -/
def changeRepresentatives {F : Type*} [Field F] {m k : ℕ} (v : Matrix (Fin m) (Fin k) F)
    (T : Matrix (Fin k) (Fin k) F) (a : Fin m → F) : Matrix (Fin m) (Fin k) F :=
  .of fun i j => a i * (v * T) i j

/-- Homogeneous representatives of distinct points on a normal rational curve,
allowing any invertible change of ambient coordinates. -/
def IsNormalRationalSubarc {F : Type*} [Field F] {m b : ℕ}
    (v : Matrix (Fin m) (Fin (b + 1)) F) : Prop :=
  ∃ x y : Fin m → F, DistinctParameters x y ∧
    ∃ (T : Matrix (Fin (b + 1)) (Fin (b + 1)) F) (a : Fin m → F),
      T.det ≠ 0 ∧ (∀ i, a i ≠ 0) ∧
        v = changeRepresentatives (rectVandermonde x y (b + 1)) T a

/-- Rank and number of standard coordinate vectors in the image of a matrix. -/
noncomputable def rankAndUnits {I J F : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [Field F] (M : Matrix I J F) : ℕ × ℕ :=
  (M.rank, Nat.card {i : I // Pi.single i 1 ∈ Set.range M.mulVec})

/-- The complete rank and coordinate-unit table at the exceptional field order. -/
def Claim.order9RankAndUnitCounts : Prop :=
  ∀ (F : Type) [Field F] [Finite F], Nat.card F = 9 → ∀ s : ℕ × ℕ,
    (∃ v : Matrix (Fin 8) (Fin 5) F, IsArc v ∧ rankAndUnits (chowdhury v 1) = s) ↔
      s = (70, 70) ∨ s = (69, 10)

/-- Theorem C. Every parameter choice outside Fan's interval fails even the
coordinate-unit test over some finite extension of the prime field. -/
def Claim.fanIntervalNecessaryForWeightOne : Prop :=
  ∀ (p m b e : ℕ) [Fact p.Prime], 1 ≤ b → b + 1 ≤ m →
    m ∉ Set.Icc (b + e) (b + e + min (b - 1) ((e + 1) * (p - 2))) →
    ∃ L : IntermediateField (ZMod p) (AlgebraicClosure (ZMod p)), Finite L ∧
      ∃ t : Fin m → L, Function.Injective t ∧ IsArc (rectVandermonde t 1 (b + 1)) ∧
        ∀ C : Row m b, Pi.single C 1 ∉ Set.range (chowdhury (rectVandermonde t 1 (b + 1)) e).mulVec

/-- Every normal rational subarc above Fan's interval has deficient rank, over
every field of the given characteristic, in every projective frame. -/
def Claim.normalRationalSubarcRankObstruction : Prop :=
  ∀ (F : Type) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] (m b e : ℕ)
    (v : Matrix (Fin m) (Fin (b + 1)) F), IsNormalRationalSubarc v → 1 ≤ b →
    b + e + min (b - 1) ((e + 1) * (p - 2)) < m → (chowdhury v e).rank < Fintype.card (Row m b)

/-- Over the field of order nine, every eight-point arc has a coordinate unit
in the column space and some eight-point arc has deficient rank. -/
def Claim.field9WeightOneSeparation : Prop :=
  ∀ (F : Type) [Field F] [Finite F], Nat.card F = 9 →
    (∀ v : Matrix (Fin 8) (Fin 5) F, IsArc v →
      ∃ C : Row 8 4, Pi.single C 1 ∈ Set.range (chowdhury v 1).mulVec) ∧
    (∃ v : Matrix (Fin 8) (Fin 5) F, IsArc v ∧
      (chowdhury v 1).rank < Fintype.card (Row 8 4))

/-- The full-row-rank and coordinate-unit tests for all eight-point arcs over
a fixed odd finite field of order at least seven. -/
def Claim.arc8OddFieldClassification : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p],
    Odd p → 7 ≤ Nat.card F →
    ((∀ v : Matrix (Fin 8) (Fin 5) F, IsArc v →
      (chowdhury v 1).rank = Fintype.card (Row 8 4)) ↔ 5 ≤ p) ∧
    ((∀ v : Matrix (Fin 8) (Fin 5) F, IsArc v →
      ∃ C : Row 8 4, Pi.single C 1 ∈ Set.range (chowdhury v 1).mulVec) ↔
      5 ≤ p ∨ Nat.card F = 9)

end TruthMines.Results.ChowdhuryArcMatrixRankSeparation
