module

public import TruthMines.Results.FewDistances.ThreeDistance64.StrictMetric
public import TruthMines.Results.FewDistances.ThreeDistance64.ManyGroups
public import TruthMines.Results.FewDistances.ThreeDistance64.StrictScaledPacking
public import TruthMines.Results.FewDistances.ThreeDistance64.StrictSmallMiddle

/-! # The sharp cardinality bound for three distances in dimension three -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

universe u

/-- Every finite three-distance set in any three-dimensional real
normed space contains at most sixty-four points. -/
theorem threeDistance64 : ThreeDistance64Statement.{u} := by
  apply threeDistance64_of_strict_normalized
  intro V _ _ _ S b c hdim hb hc hPal
  by_contra! hbig
  obtain ⟨T,hTS,hT⟩ := Finset.exists_subset_card_eq (show 65≤S.card by omega)
  have h : StrictConfiguration T b c := ⟨hb,hc,fun x hx y hy => hPal x (hTS hx) y (hTS hy)⟩
  have hC : (distanceCells T b).card≤5 := by
    by_contra! hn
    have H := h.card_le48_of_six_groups hdim (show 6≤(distanceCells T b).card by omega)
    omega
  by_cases ht : (1:ℝ)/3≤b/c
  · exact h.false_of_large_middle_and_card65 hdim hT hC ht
  · exact h.false_of_small_middle_and_card65 hdim hT hC (lt_of_not_ge ht)

end TruthMines.FewDistances.ThreeDistance64
