module

public import TruthMines.ShortLinkReconstruction.Cycles
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi

/-!
# The finite local six-triangle bands

The 6 coordinates are ordered by the unique entry step of each label.
A coordinate in Fin 3 encodes a present run of length 2, 3, or 4.
-/

@[expose] public section

namespace TruthMines.ShortLinkReconstruction

/-- Triangles of a band given the present-run length of each entry label. -/
def bandFace (lengths : Fin 6 → Fin 3) (i : Fin 6) : Finset (Fin 6) :=
  Finset.univ.filter fun a => (i - a).val < 2 + (lengths a).val

def BandAdmissible (L : Fin 6 → Fin 3) : Prop :=
  (∀ i, (bandFace L i).card = 3) ∧
  (∀ i, (bandFace L i ∩ bandFace L (i + 1)).card = 2) ∧
  ∀ i j : Fin 6, i ≠ j → j ≠ i + 1 → j ≠ i - 1 →
    (bandFace L i ∩ bandFace L j).card ≤ 1

instance (L : Fin 6 → Fin 3) : Decidable (BandAdmissible L) := by
  unfold BandAdmissible
  infer_instance

def bandType (k : Fin 4) : Fin 6 → Fin 3 :=
  (![![1, 1, 1, 1, 1, 1], ![0, 1, 1, 1, 1, 2], ![0, 1, 1, 2, 0, 2],
    ![0, 2, 0, 2, 0, 2]] : Fin 4 → Fin 6 → Fin 3) k

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- The admissible bands give four cyclic types. This bounded calculation
is over six local triangle-run lengths, not over global triangulations. -/
theorem band_types : ∀ L : Fin 6 → Fin 3, BandAdmissible L →
    ∃ k : Fin 4, ∃ t : Fin 6, ∀ i : Fin 6, L (i + t) = bandType k i := by
  decide

def bandRidge (L : Fin 6 → Fin 3) (i : Fin 6) : Finset (Fin 6) :=
  bandFace L i ∩ bandFace L (i + 1)

def bandMiddle (L : Fin 6 → Fin 3) (i : Fin 6) : Finset (Fin 6) :=
  bandRidge L (i - 1) ∩ bandRidge L i

def bandPort (L : Fin 6 → Fin 3) (i : Fin 6) : Finset (Fin 6) :=
  bandFace L i \ bandMiddle L i

def bandEdges (L : Fin 6 → Fin 3) : Finset (Finset (Fin 6)) :=
  Finset.univ.biUnion fun i : Fin 6 => (bandFace L i).powersetCard 2

/-- The all-three run type has an active transition at every step. -/
theorem band_type_zero_productive :
    ∀ i : Fin 6, Disjoint (bandMiddle (bandType 0) i) (bandMiddle (bandType 0) (i + 1)) := by
  decide

/-- Two of the irregular bands have explicitly odd primal triangle tests. -/
theorem band_type_one_odd :
    let C : Finset (Fin 6) := {1, 3, 5}
    C.card = 3 ∧ C.powersetCard 2 ⊆ bandEdges (bandType 1) ∧
      (Finset.univ.filter fun i : Fin 6 => bandRidge (bandType 1) i ⊆ C).card = 1 := by
  decide

theorem band_type_three_odd :
    let C : Finset (Fin 6) := {1, 3, 5}
    C.card = 3 ∧ C.powersetCard 2 ⊆ bandEdges (bandType 3) ∧
      (Finset.univ.filter fun i : Fin 6 => bandRidge (bandType 3) i ⊆ C).card = 3 := by
  decide

/-- The remaining irregular band has a boundary triangle, but its ports
are attached to distinct bipartition classes of the six-cycle. -/
theorem band_type_two_bipartite_obstruction :
    let C : Finset (Fin 6) := {0, 1, 3}
    C.card = 3 ∧ C.powersetCard 2 ⊆ bandEdges (bandType 2) ∧
      (∀ i : Fin 6, ¬ bandRidge (bandType 2) i ⊆ C) ∧
      (Finset.univ.filter fun i : Fin 6 => bandPort (bandType 2) i ⊆ C) = {0, 1, 3} := by
  decide

#print axioms band_types
#print axioms band_type_zero_productive
#print axioms band_type_one_odd
#print axioms band_type_three_odd
#print axioms band_type_two_bipartite_obstruction

end TruthMines.ShortLinkReconstruction
