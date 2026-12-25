module

public import TruthMines.Results.OnlineListEdgeColouring.Statement
import TruthMines.Results.OnlineListEdgeColouring.Choosability
import TruthMines.Results.OnlineListEdgeColouring.ListerCertificate
import TruthMines.Results.OnlineListEdgeColouring.KernelOrientation

/-!
# Proofs for `χ'(G8) = χ'_ℓ(G8) = 3 < 4 = χ'_P(G8)`
-/

namespace TruthMines.Results.OnlineListEdgeColouring

open SimpleGraph

public theorem G8_isRegularOfDegree : Claim.G8_isRegularOfDegree :=
  G8_isRegularOfDegree_proof

public theorem chromaticIndex_G8 : Claim.chromaticIndex_G8 :=
  chromaticIndex_G8_proof

public theorem isEdgeChoosable_G8_three : Claim.isEdgeChoosable_G8_three :=
  isChoosable_lineG8_three.of_iso lineIso

private theorem not_isEdgeChoosable_G8_two : ¬IsEdgeChoosable G8 2 := by
  intro h
  obtain ⟨c, -, hc⟩ := IsChoosable.of_iso lineIso.symm h (Fin 2) (fun _ => Finset.univ)
    fun _ => by simp
  have key : ∀ a b d : Fin 2, a ≠ b → a ≠ d → b ≠ d → False := by decide
  exact key _ _ _ (hc (show lineG8.Adj 0 1 by decide)) (hc (show lineG8.Adj 0 2 by decide))
    (hc (show lineG8.Adj 1 2 by decide))

public theorem listChromaticIndex_G8 : Claim.listChromaticIndex_G8 := by
  unfold Claim.listChromaticIndex_G8 listChromaticIndex listChromaticNumber
  refine le_antisymm (Nat.sInf_le isEdgeChoosable_G8_three) (le_csInf ⟨3, isEdgeChoosable_G8_three⟩
    fun k hk => ?_)
  by_contra hlt
  exact not_isEdgeChoosable_G8_two (IsChoosable.mono hk (by omega))

public theorem not_isEdgePaintable_G8_three : Claim.not_isEdgePaintable_G8_three :=
  fun h => not_isPaintable_lineG8_three (IsPaintable.of_iso lineIso.symm h)

public theorem isEdgePaintable_G8_four : Claim.isEdgePaintable_G8_four :=
  IsPaintable.of_iso lineIso isPaintable_lineG8_four

public theorem paintChromaticIndex_G8 : Claim.paintChromaticIndex_G8 := by
  unfold Claim.paintChromaticIndex_G8 paintChromaticIndex paintNumber
  refine le_antisymm (Nat.sInf_le isEdgePaintable_G8_four) (le_csInf ⟨4, isEdgePaintable_G8_four⟩
    fun k hk => ?_)
  by_contra hlt
  exact not_isEdgePaintable_G8_three (IsPaintable.mono hk (by omega))

public theorem not_onlineListEdgeColouringConjecture : Claim.not_onlineListEdgeColouringConjecture := by
  intro h
  have h8 := h (Fin 8) G8
  rw [paintChromaticIndex_G8, chromaticIndex_G8] at h8
  exact absurd h8 (by decide)

public theorem G8_separation : Claim.G8_separation :=
  ⟨G8_isRegularOfDegree, chromaticIndex_G8, listChromaticIndex_G8, paintChromaticIndex_G8⟩

public theorem edgeChoosableNotEdgePaintable : Claim.edgeChoosableNotEdgePaintable :=
  ⟨8, G8, inferInstance, G8_isRegularOfDegree, isEdgeChoosable_G8_three,
    not_isEdgePaintable_G8_three⟩

end TruthMines.Results.OnlineListEdgeColouring
