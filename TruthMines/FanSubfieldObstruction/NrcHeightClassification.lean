import TruthMines.FanSubfieldObstruction.HeightCompletion
import TruthMines.FanSubfieldObstruction.NrcConjugateClassification
import TruthMines.FanSubfieldObstruction.NrcHankelNonarc
import TruthMines.FanSubfieldObstruction.NrcHeightCremonaSyndrome
import TruthMines.FanSubfieldObstruction.NrcHeightDiagonal

/-!
# Rank and geometry of full normal ten-arc lifts

For every extension of the nine-element field the arbitrary-height NRC locus
is the rank-one Hankel locus. Every such height yields a nonzero parent.
The remaining direction of full normal height rigidity over GF(81) is exactly
the restriction of H4*(6) to these lifts.
-/

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open TruthMines.ArcMatrixKernelRigidity
variable {K : Type*} [Field K]

theorem normalLift_nrc_iff_hankel_rank_one (φ : F9 →+* K) (h : Fin 10 → K)
    (ha : IsArc (normalLift φ h)) :
    LiesOnNRC (normalLift φ h) ↔ (hankel φ h).rank = 1 :=
  (normalLift_nrc_iff_reciprocal φ h ha).trans (reciprocalClass_iff_hankel_rank_one φ h ha)

/-- H4*(6) on every GF(81) arc with the given full normal ten-arc projection. -/
def FullNormalH4.Statement : Prop :=
  ∀ (φ : F9 →+* GaloisField 3 4) (h : Fin 10 → GaloisField 3 4),
    IsArc (normalLift φ h) →
    (∃ y, InChowdhuryLeftKernel (normalLift φ h) 2 y ∧ ∃ C, C.card = 5 ∧ y C ≠ 0) →
    LiesOnNRC (normalLift φ h)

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
