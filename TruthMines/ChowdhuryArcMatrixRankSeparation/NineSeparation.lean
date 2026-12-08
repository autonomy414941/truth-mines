module

public import TruthMines.ChowdhuryArcMatrixRankSeparation.SortedFrame
public import TruthMines.ChowdhuryArcMatrixRankSeparation.NineUnitWitnesses
public import TruthMines.ChowdhuryArcMatrixRankSeparation.CensusCoverage
public import TruthMines.ChowdhuryArcMatrixRankSeparation.OrbitChecks

/-! # Coordinate units for all eight-point arcs over the nine-element field -/

@[expose] public section

open Matrix TruthMines.ArcMatrix

namespace TruthMines.ChowdhuryArcMatrixRankSeparation

/-- Every arc has the rank and the coordinate-unit tests, up to a permutation of
the four-set labels, of one of two explicit representatives. -/
theorem nine_field_representatives (v : Matrix (Fin 8) (Fin 5) K9) (hv : IsArc v) :
    ∃ r : Fin 2, (chowdhury v 1).rank = (chowdhury (orbitFrame (orbitRep r)) 1).rank ∧
      ∃ σ : Equiv.Perm (Row 8 4), ∀ C, Pi.single C 1 ∈ Set.range (chowdhury v 1).mulVec ↔
        Pi.single (σ C) 1 ∈ Set.range (chowdhury (orbitFrame (orbitRep r)) 1).mulVec := by
  obtain ⟨L,hL,hl,σ,hσ⟩ := exists_census_frame v hv
  rw [nineCensus_eq_orbitKeys] at hL
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hL
  obtain ⟨hr,τ,hτ⟩ := orbitPasses_signature d (nineOrbits_checked d hd)
  refine ⟨d.representative, hl.symm.trans hr, σ.symm.trans τ, fun C ↦ ?_⟩
  simpa only [Equiv.apply_symm_apply, Equiv.trans_apply] using
    (hσ (σ.symm C)).symm.trans (hτ (σ.symm C))

/-- Every eight-point arc over the nine-element field supplies a standard coordinate vector
in the image of its determinant matrix. -/
theorem nine_field_weight_one (v : Matrix (Fin 8) (Fin 5) K9) (hv : IsArc v) :
    ∃ C : Row 8 4, Pi.single C 1 ∈ Set.range (chowdhury v 1).mulVec := by
  obtain ⟨r,_,σ,hσ⟩ := nine_field_representatives v hv
  obtain ⟨C,hC⟩ := orbitRep_has_unit r
  exact ⟨σ.symm C, (hσ _).mpr (by simpa using hC)⟩

end TruthMines.ChowdhuryArcMatrixRankSeparation
