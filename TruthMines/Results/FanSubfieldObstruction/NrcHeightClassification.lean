module

public import TruthMines.Results.FanSubfieldObstruction.Statement
public import TruthMines.Results.FanSubfieldObstruction.HeightCompletion
public import TruthMines.Results.FanSubfieldObstruction.NrcConjugateClassification
public import TruthMines.Results.FanSubfieldObstruction.NrcHankelNonarc
public import TruthMines.Results.FanSubfieldObstruction.NrcHeightCremonaSyndrome
public import TruthMines.Results.FanSubfieldObstruction.NrcHeightDiagonal

/-!
# Rank and geometry of full normal 10-arc lifts

For every extension of the 9-element field the arbitrary-height NRC locus
is the rank-one Hankel locus. Every such height yields a nonzero parent.
The remaining direction of full normal height rigidity over GF(81) is exactly
the restriction of H4*(6) to these lifts.
-/

@[expose] public section

open TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open TruthMines.ArcMatrixKernelRigidity
variable {K : Type*} [Field K]

theorem normalLift_nrc_iff_hankel_rank_one (φ : F9 →+* K) (h : Fin 10 → K)
    (ha : IsArc (normalLift φ h)) :
    LiesOnNRC (normalLift φ h) ↔ (hankel φ h).rank = 1 :=
  (normalLift_nrc_iff_reciprocal φ h ha).trans (reciprocalClass_iff_hankel_rank_one φ h ha)

theorem fullNormalH4_iff_heightRigidity :
    FullNormalH4.Statement ↔ FullNormalHeightRigidity.Statement := by
  constructor
  · intro h4 φ h ha
    refine ⟨fun hy => (normalLift_nrc_iff_reciprocal φ h ha).mp (h4 φ h ha hy),fun hr => ?_⟩
    obtain ⟨y,hn,hy⟩ := (reciprocal_has_kernel φ h hr).2.2
    exact ⟨y,hy,hn⟩
  · intro hrig φ h ha hy
    exact (normalLift_nrc_iff_reciprocal φ h ha).mpr ((hrig φ h ha).mp hy)

end TruthMines.FanSubfieldObstruction.NrcSecant
