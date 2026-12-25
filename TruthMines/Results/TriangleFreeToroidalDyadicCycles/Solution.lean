module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.Statement
import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceToroidalProof
import TruthMines.Results.TriangleFreeToroidalDyadicCycles.NonvacuityWitness

/-!
# Verified Proofs for Triangle-Free Polyhedral Orientable Toroidal Dyadic Cycles

This module proves the three claims declared in
`TruthMines.Results.TriangleFreeToroidalDyadicCycles.Statement`:
1. `polyhedral_nonnegative_euler_has_dyadic`: every nonempty finite triangle-free
   simple graph of minimum degree at least 3 with a polyhedral orientable rotation
   system of nonnegative Euler characteristic contains a simple cycle of length
   4, 8, or 16.
2. `toroidal_target`: specialization to nonempty connected graphs on `Fin n` with a
   polyhedral orientable toroidal rotation system (`eulerCharacteristic = 0`).
3. `toroidal_polyhedral_nonvacuous`: non-vacuity witness via the 25-vertex
   4-regular triangle-free torus grid `C₅ □ C₅`.
-/

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles

/-- Every nonempty finite triangle-free simple graph of minimum degree at least 3
with a polyhedral orientable rotation system of nonnegative Euler characteristic
contains a 4-, 8-, or 16-cycle. -/
public theorem polyhedral_nonnegative_euler_has_dyadic :
    Claim.polyhedral_nonnegative_euler_has_dyadic := by
  intro V _ _ G _ R hne hR hMin hNo3 hEuler
  obtain ⟨v⟩ := hne
  have hDeg := hMin v
  have hPos : 0 < (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree]
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hPos
  exact R.polyhedral_nonnegative_euler_has_dyadic ⟨(v, w), (G.mem_neighborFinset v w).mp hw⟩
    hR hMin hNo3 hEuler

/-- Specialization of `polyhedral_nonnegative_euler_has_dyadic` to connected graphs
on `Fin n` with a polyhedral orientable toroidal rotation system. -/
public theorem toroidal_target : Claim.toroidal_target :=
  toroidal_target_theorem

/-- Non-vacuity witness via the 25-vertex 4-regular triangle-free torus grid `C₅ □ C₅`. -/
public theorem toroidal_polyhedral_nonvacuous : Claim.toroidal_polyhedral_nonvacuous :=
  toroidal_polyhedral_nonvacuous_proof

end TruthMines.Results.TriangleFreeToroidalDyadicCycles
