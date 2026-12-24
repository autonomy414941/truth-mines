/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.LocalMeasure

/-! # Local compactness for genuine matrix groups -/

@[expose] public section
set_option autoImplicit false
namespace TruthMines.Core.NumberTheory.Automorphic
open Matrix Topology
variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F] [ContinuousInv₀ F]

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

end TruthMines.Core.NumberTheory.Automorphic
