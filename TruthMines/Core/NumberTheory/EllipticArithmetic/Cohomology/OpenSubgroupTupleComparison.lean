/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.OpenSubgroupRetract
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.EquivariantTupleHomotopy

@[expose] public noncomputable section

open CategoryTheory
open TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (S : OpenSubgroup G) (A : Rep.{u} k S)

/-- Restriction of the vertices to the open subgroup. -/
abbrev openSubgroupTupleRestriction :
    equivariantTupleComplex A G ⟶ equivariantTupleComplex A S :=
  equivariantTupleComplexMap A (fun s : S => (s : G)) continuous_subtype_val
    (fun _ _ => rfl)

/-- Pullback along the continuous equivariant retract. -/
abbrev openSubgroupTupleExtension :
    equivariantTupleComplex A S ⟶ equivariantTupleComplex A G :=
  equivariantTupleComplexMap A (openSubgroupRetract S) (openSubgroupRetract_continuous S)
    (fun s x => openSubgroupRetract_mul S s x)

/-- Restriction and extension are a genuine homotopy equivalence on
equivariant continuous tuple cochains. -/
def openSubgroupTupleHomotopyEquiv :
    HomotopyEquiv (equivariantTupleComplex A G) (equivariantTupleComplex A S) where
  hom := openSubgroupTupleRestriction S A
  inv := openSubgroupTupleExtension S A
  homotopyHomInvId := by
    unfold openSubgroupTupleRestriction openSubgroupTupleExtension
    rw [equivariantTupleComplexMap_comp]
    simpa only [equivariantTupleComplexMap_id] using
      (equivariantTupleComplexHomotopy A
        ((fun s : S => (s : G)) ∘ openSubgroupRetract S) id
        (continuous_subtype_val.comp (openSubgroupRetract_continuous S)) continuous_id
        (fun s x => by
          change (openSubgroupRetract S ((s : G)*x) : G) =
            (s : G)*(openSubgroupRetract S x : G)
          rw [openSubgroupRetract_mul]
          rfl)
        (fun _ _ => rfl))
  homotopyInvHomId := by
    have h : openSubgroupTupleExtension S A ≫ openSubgroupTupleRestriction S A =
        𝟙 _ := by
      unfold openSubgroupTupleRestriction openSubgroupTupleExtension
      rw [equivariantTupleComplexMap_comp]
      simp only [show openSubgroupRetract S ∘ (fun s : S => (s : G)) = id from
        funext fun s => openSubgroupRetract_subtype S s, equivariantTupleComplexMap_id]
    rw [h]

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
