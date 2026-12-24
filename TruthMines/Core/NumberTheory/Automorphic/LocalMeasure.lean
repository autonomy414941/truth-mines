/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.LocalTopology
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Group.Measure

/-! # Borel structure on the actual local general linear group -/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic

open Matrix MeasureTheory Topology

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F] [ContinuousInv₀ F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

omit [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] in
/-- The actual general linear group has the matrix entry topology. -/
theorem generalLinearGroup_val_isEmbedding (n : ℕ) :
    IsEmbedding (fun g : GeneralLinearGroup (Fin n) F => (g : Matrix (Fin n) (Fin n) F)) := by
  refine Units.isEmbedding_val_mk' (f := Inv.inv) ?_ (fun u => (GeneralLinearGroup.coe_inv u).symm)
  intro A hA
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_matrix_inv
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp hA))

omit [MeasurableSpace F] [BorelSpace F] in
/-- Finite matrices yield a second-countable topology on the actual
general linear group. -/
theorem generalLinearGroup_secondCountable (n : ℕ) :
    SecondCountableTopology (GeneralLinearGroup (Fin n) F) := by
  let _ : SecondCountableTopology (Matrix (Fin n) (Fin n) F) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → F))
  exact (generalLinearGroup_val_isEmbedding (F := F) n).secondCountableTopology

omit [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] in
/-- The actual matrix general linear group is locally compact at every
locally compact Hausdorff topological field. -/
theorem generalLinearGroup_locallyCompact [LocallyCompactSpace F] [T2Space F] (n : ℕ) :
    LocallyCompactSpace (GeneralLinearGroup (Fin n) F) := by
  let : LocallyCompactSpace (Matrix (Fin n) (Fin n) F) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → F))
  have hE := generalLinearGroup_val_isEmbedding (F:=F) n
  have hR : Set.range (fun g : GeneralLinearGroup (Fin n) F => g.val) =
      {a : Matrix (Fin n) (Fin n) F | a.det ≠ 0} := by
    ext a
    constructor
    · rintro ⟨g,rfl⟩
      exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit)
    · intro ha
      have hU : IsUnit a := (Matrix.isUnit_iff_isUnit_det a).mpr (isUnit_iff_ne_zero.mpr ha)
      exact ⟨hU.unit,hU.unit_spec⟩
  have ho : IsOpen (Set.range (fun g : GeneralLinearGroup (Fin n) F => g.val)) := by
    rw [hR]
    exact isOpen_ne.preimage continuous_id.matrix_det
  exact (show Topology.IsOpenEmbedding (fun g : GeneralLinearGroup (Fin n) F => g.val) from ⟨hE,ho⟩).locallyCompactSpace

/-- The existing measurable space on matrix units is the Borel space
of the actual general linear group. -/
instance generalLinearGroupBorel (n : ℕ) : BorelSpace (GeneralLinearGroup (Fin n) F) := by
  constructor
  change MeasurableSpace.comap (fun g : GeneralLinearGroup (Fin n) F =>
    (g : Matrix (Fin n) (Fin n) F)) _ = borel _
  rw [BorelSpace.measurable_eq (α := Matrix (Fin n) (Fin n) F), ← borel_comap,
    ← (generalLinearGroup_val_isEmbedding (F := F) n).isInducing.eq_induced]

end TruthMines.Core.NumberTheory.Automorphic
