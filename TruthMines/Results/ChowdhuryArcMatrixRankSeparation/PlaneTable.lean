module

public import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.Profiles
public import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.PlaneFrames
public import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.GaleFrame

/-! # The rank and coordinate-unit table for the framed plane arcs -/

@[expose] public section

open Matrix Finset TruthMines.Core.LinearAlgebra.ArcMatrix

namespace TruthMines.Results.ChowdhuryArcMatrixRankSeparation

/-- The homogeneous plane representatives give a basis matrix for the relations
among the eight points of the corresponding five-dimensional frame. -/
theorem orbitFrame_gale_range (L : List K9Point) :
    LinearMap.ker (orbitFrame L).transpose.mulVecLin =
      LinearMap.range (systematicGale (fun i => decodeK9 (L[i.val]!).1.val)
        (fun i => decodeK9 (L[i.val]!).2.val)).mulVecLin :=
  systematicGale_range _ _

/-- Each unordered plane arc counted in a row of the table has a Gale-dual
eight-point arc with exactly the stated rank and coordinate-unit count. -/
theorem framed_plane_profile {s : Finset K9Point} {r : Fin 2} (hs : s ∈ planeOrbitSets r) :
    ∃ L ∈ census9, L.toFinset = s ∧ IsArc (orbitFrame L) ∧
      rankAndUnits (chowdhury (orbitFrame L) 1) = if r = 0 then (70,70) else (69,10) := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
  obtain ⟨hd, hr⟩ := List.mem_filter.mp hd
  have he : d.representative = r := by simpa using hr
  refine ⟨d.key, ?_, rfl, ?_, ?_⟩
  · rw [census9_eq_orbitKeys]
    exact List.mem_map.mpr ⟨d, hd, rfl⟩
  · exact (orbitPasses_equivalent d (orbits9_checked d hd)).isArc_iff.mp (orbitRep_isArc _)
  · simpa only [he] using orbit_record_rankAndUnits d hd

end TruthMines.Results.ChowdhuryArcMatrixRankSeparation
