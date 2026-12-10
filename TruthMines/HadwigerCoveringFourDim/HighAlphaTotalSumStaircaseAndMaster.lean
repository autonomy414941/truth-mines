import TruthMines.HadwigerCoveringFourDim.TotalSumContractionStaircase

/-!
# Upper-Third `1 / 34`, High-`alpha` Staircase up to `eps ≤ 1 / 15`, and Unified `3`-vs-`1` Master Theorem

Building on `TotalSumContractionStaircase.lean`, this module completes the seven-tier `3`-vs-`1`
total-sum staircase and combines all closed regimes into the unified `3`-vs-`1` master covering
theorem (`H_4 ≤ 91`):

- `0 < eps ≤ 1 / 34` across `2 / 3 ≤ alpha ≤ 1`;
- `0 < eps ≤ 1 / 21` across `31 / 32 ≤ alpha ≤ 1`;
- `0 < eps ≤ 1 / 16` across `63 / 64 ≤ alpha ≤ 1`;
- `0 < eps ≤ 1 / 15` across `127 / 128 ≤ alpha ≤ 1`;
- `coveredBySmallerHomothets_ninety_one_of_threeVsOne_totalSum_master`.
-/

set_option autoImplicit false

namespace TruthMines.HadwigerCoveringFourDim

open scoped BigOperators Matrix

noncomputable section

private lemma refute_tf_box_one
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (1/36 : ℝ) ≤ eps) (hepsHi : eps ≤ (1/34 : ℝ))
    (halphaLo : (2/3 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (17/24 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_totalSum_box hc
    (epsLo := 1/36) (epsMax := 1/34) (aLo := 2/3) (aHi := 17/24)
    (dPFin := 63/2000) (dQFin := 69/2000) (oFin := 267/4000) (sFin := 161/1000)
    (sched := [(1107/4000, 93/100), (61/400, 1347/4000), (101/1000, 161/800), (2/25, 341/2000), (143/2000, 653/4000), (273/4000, 323/2000), (267/4000, 161/1000)])
    (yAFirst := 0) (yASecond := 3467/10000) (yAThird := 1947/2500) (yAFourth := 87/500)
    (yAFifth := 0) (yASixth := 0) (yASeventh := 0)
    (yBFirst := 521/2500) (yBSecond := 643/1000) (yBThird := 1153/2500)
    (yBFourth := 397/400) (yBFifth := 0) (yBSixth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (by norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)

private lemma refute_tf_box_two
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (1/36 : ℝ) ≤ eps) (hepsHi : eps ≤ (1/34 : ℝ))
    (halphaLo : (17/24 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (3/4 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_totalSum_box hc
    (epsLo := 1/36) (epsMax := 1/34) (aLo := 17/24) (aHi := 3/4)
    (dPFin := 7/250) (dQFin := 31/1000) (oFin := 119/2000) (sFin := 567/4000)
    (sched := [(1111/4000, 187/200), (603/4000, 327/1000), (387/4000, 37/200), (29/400, 19/125), (257/4000, 577/4000), (61/1000, 569/4000), (119/2000, 567/4000)])
    (yAFirst := 0) (yASecond := 933/2500) (yAThird := 7353/10000) (yAFourth := 1867/10000)
    (yAFifth := 0) (yASixth := 0) (yASeventh := 0)
    (yBFirst := 2041/10000) (yBSecond := 6297/10000) (yBThird := 282/625)
    (yBFourth := 4931/5000) (yBFifth := 0) (yBSixth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (by norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)

private lemma refute_tf_box_three
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (1/36 : ℝ) ≤ eps) (hepsHi : eps ≤ (1/34 : ℝ))
    (halphaLo : (3/4 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (13/16 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_totalSum_box hc
    (epsLo := 1/36) (epsMax := 1/34) (aLo := 3/4) (aHi := 13/16)
    (dPFin := 49/2000) (dQFin := 109/4000) (oFin := 209/4000) (sFin := 49/400)
    (sched := [(1117/4000, 3769/4000), (299/2000, 1273/4000), (93/1000, 169/1000), (261/4000, 267/2000), (57/1000, 1/8), (107/2000, 123/1000), (209/4000, 49/400)])
    (yAFirst := 0) (yASecond := 3947/10000) (yAThird := 6983/10000) (yAFourth := 1967/10000)
    (yAFifth := 0) (yASixth := 0) (yASeventh := 0)
    (yBFirst := 1977/10000) (yBSecond := 61/100) (yBThird := 4391/10000)
    (yBFourth := 4909/5000) (yBFifth := 0) (yBSixth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (by norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)

private lemma refute_tf_box_four
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (1/36 : ℝ) ≤ eps) (hepsHi : eps ≤ (1/34 : ℝ))
    (halphaLo : (13/16 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (7/8 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_totalSum_box hc
    (epsLo := 1/36) (epsMax := 1/34) (aLo := 13/16) (aHi := 7/8)
    (dPFin := 19/1000) (dQFin := 17/800) (oFin := 81/2000) (sFin := 371/4000)
    (sched := [(281/1000, 3799/4000), (147/1000, 243/800), (347/4000, 18/125), (107/2000, 21/200), (9/200, 191/2000), (167/4000, 373/4000), (81/2000, 371/4000)])
    (yAFirst := 0) (yASecond := 843/2000) (yAThird := 13/20) (yAFourth := 2089/10000)
    (yAFifth := 0) (yASixth := 0) (yASeventh := 0)
    (yBFirst := 24/125) (yBSecond := 1481/2500) (yBThird := 4253/10000)
    (yBFourth := 4851/5000) (yBFifth := 0) (yBSixth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (by norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)

private lemma refute_to_box_full
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (1/26 : ℝ) ≤ eps) (hepsHi : eps ≤ (1/21 : ℝ))
    (halphaLo : (31/32 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (1 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_totalSum_box hc
    (epsLo := 1/26) (epsMax := 1/21) (aLo := 31/32) (aHi := 1)
    (dPFin := 41/4000) (dQFin := 49/4000) (oFin := 9/400) (sFin := 19/500)
    (sched := [(211/400, 7783/4000), (1807/4000, 127/125), (61/160, 21/40), (173/800, 1049/4000), (87/800, 541/4000), (117/2000, 39/500), (29/800, 53/1000), (53/2000, 17/400), (9/400, 19/500)])
    (yAFirst := 0) (yASecond := 4501/10000) (yAThird := 5653/10000) (yAFourth := 2187/10000)
    (yAFifth := 0) (yASixth := 0) (yASeventh := 0)
    (yBFirst := 117/625) (yBSecond := 5839/10000) (yBThird := 3607/10000)
    (yBFourth := 9071/10000) (yBFifth := 0) (yBSixth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi le_rfl (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (by norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)

private lemma refute_sx_box_full
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (1/21 : ℝ) ≤ eps) (hepsHi : eps ≤ (1/16 : ℝ))
    (halphaLo : (63/64 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (1 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_totalSum_box hc
    (epsLo := 1/21) (epsMax := 1/16) (aLo := 63/64) (aHi := 1)
    (dPFin := 33/2000) (dQFin := 41/2000) (oFin := 37/1000) (sFin := 203/4000)
    (sched := [(783/1000, 12479/4000), (783/1000, 5047/2000), (783/1000, 8177/4000), (783/1000, 3319/2000), (783/1000, 5403/4000), (783/1000, 1103/1000), (2607/4000, 683/800), (1947/4000, 2473/4000), (343/1000, 1697/4000), (37/160, 1127/4000), (61/400, 371/2000), (403/4000, 497/4000), (137/2000, 173/2000), (39/800, 8/125), (37/1000, 203/4000)])
    (yAFirst := 0) (yASecond := 2219/5000) (yAThird := 293/500) (yAFourth := 2149/10000)
    (yAFifth := 0) (yASixth := 0) (yASeventh := 0)
    (yBFirst := 1781/10000) (yBSecond := 5609/10000) (yBThird := 457/1250)
    (yBFourth := 939/1000) (yBFifth := 0) (yBSixth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi le_rfl (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (by norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)

private lemma refute_ft_box_full
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (1/16 : ℝ) ≤ eps) (hepsHi : eps ≤ (1/15 : ℝ))
    (halphaLo : (127/128 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (1 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_totalSum_box hc
    (epsLo := 1/16) (epsMax := 1/15) (aLo := 127/128) (aHi := 1)
    (dPFin := 1/100) (dQFin := 13/1000) (oFin := 23/1000) (sFin := 31/1000)
    (sched := [(3407/4000, 2799/800), (3407/4000, 6241/2000), (3407/4000, 2783/1000), (3407/4000, 2483/1000), (3407/4000, 4433/2000), (3407/4000, 7919/4000), (3407/4000, 7077/4000), (3407/4000, 6329/4000), (3407/4000, 1133/800), (3407/4000, 203/160), (1641/2000, 4491/4000), (2833/4000, 3791/4000), (2327/4000, 607/800), (907/2000, 461/800), (1347/4000, 1671/4000), (6/25, 117/400), (133/800, 803/4000), (91/800, 137/1000), (311/4000, 189/2000), (27/500, 267/4000), (31/800, 49/1000), (29/1000, 19/500), (23/1000, 31/1000)])
    (yAFirst := 0) (yASecond := 274/625) (yAThird := 1431/2500) (yAFourth := 519/2500)
    (yAFifth := 0) (yASixth := 0) (yASeventh := 0)
    (yBFirst := 877/5000) (yBSecond := 1403/2500) (yBThird := 1717/5000)
    (yBFourth := 1807/2000) (yBFifth := 0) (yBSixth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi le_rfl (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (by norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)

/-- Polar refutation on `0 < eps ≤ 1 / 34` across `2 / 3 ≤ alpha ≤ 1`. -/
theorem not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_upper_third_thirty_fourth
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 34 : ℝ))
    (halphaLo : (2 / 3 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  by_cases hThirtySixth : eps ≤ (1 / 36 : ℝ)
  · exact not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_upper_third_thirty_sixth hc
      hepsPos hThirtySixth halphaLo halphaHi
  · by_cases hSevenEighths : (7 / 8 : ℝ) ≤ alpha
    · exact not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_high_alpha_thirtieth hc
        hepsPos (by linarith only [hepsHi]) hSevenEighths halphaHi
    · by_cases hSplitA : alpha ≤ (17 / 24 : ℝ)
      · exact refute_tf_box_one hc hepsPos (le_of_not_ge hThirtySixth) hepsHi halphaLo hSplitA
      · by_cases hSplitB : alpha ≤ (3 / 4 : ℝ)
        · exact refute_tf_box_two hc hepsPos (le_of_not_ge hThirtySixth) hepsHi (le_of_not_ge hSplitA) hSplitB
        · by_cases hSplitC : alpha ≤ (13 / 16 : ℝ)
          · exact refute_tf_box_three hc hepsPos (le_of_not_ge hThirtySixth) hepsHi (le_of_not_ge hSplitB) hSplitC
          · exact refute_tf_box_four hc hepsPos (le_of_not_ge hThirtySixth) hepsHi
              (le_of_not_ge hSplitC) (le_of_not_ge hSevenEighths)

/-- Unconditional `H_4 ≤ 91` on `0 < eps ≤ 1 / 34` across `2 / 3 ≤ alpha ≤ 1`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_upper_third_thirty_fourth
    {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hMaxDet : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ} {eps alpha : ℝ}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 34 : ℝ))
    (halphaLo : (2 / 3 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
    (fun hSym => not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_upper_third_thirty_fourth hc
      hepsPos hepsHi halphaLo halphaHi
      (hasSubcaseTwoBPolarCertificate_of_symmetricGroup hSym))

/-- Polar refutation on `0 < eps ≤ 1 / 21` across `31 / 32 ≤ alpha ≤ 1`. -/
theorem not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_near_top_twenty_first
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 21 : ℝ))
    (halphaLo : (31 / 32 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  by_cases hTwentySixth : eps ≤ (1 / 26 : ℝ)
  · exact not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_top_alpha_twenty_sixth hc
      hepsPos hTwentySixth (by linarith only [halphaLo]) halphaHi
  · exact refute_to_box_full hc hepsPos (le_of_not_ge hTwentySixth) hepsHi halphaLo halphaHi

/-- Unconditional `H_4 ≤ 91` on `0 < eps ≤ 1 / 21` across `31 / 32 ≤ alpha ≤ 1`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_near_top_twenty_first
    {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hMaxDet : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ} {eps alpha : ℝ}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 21 : ℝ))
    (halphaLo : (31 / 32 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
    (fun hSym => not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_near_top_twenty_first hc
      hepsPos hepsHi halphaLo halphaHi
      (hasSubcaseTwoBPolarCertificate_of_symmetricGroup hSym))

/-- Polar refutation on `0 < eps ≤ 1 / 16` across `63 / 64 ≤ alpha ≤ 1`. -/
theorem not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_very_high_alpha_sixteenth
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 16 : ℝ))
    (halphaLo : (63 / 64 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  by_cases hTwentyFirst : eps ≤ (1 / 21 : ℝ)
  · exact not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_near_top_twenty_first hc
      hepsPos hTwentyFirst (by linarith only [halphaLo]) halphaHi
  · exact refute_sx_box_full hc hepsPos (le_of_not_ge hTwentyFirst) hepsHi halphaLo halphaHi

/-- Unconditional `H_4 ≤ 91` on `0 < eps ≤ 1 / 16` across `63 / 64 ≤ alpha ≤ 1`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_very_high_alpha_sixteenth
    {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hMaxDet : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ} {eps alpha : ℝ}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 16 : ℝ))
    (halphaLo : (63 / 64 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
    (fun hSym => not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_very_high_alpha_sixteenth hc
      hepsPos hepsHi halphaLo halphaHi
      (hasSubcaseTwoBPolarCertificate_of_symmetricGroup hSym))

/-- Polar refutation on `0 < eps ≤ 1 / 15` across `127 / 128 ≤ alpha ≤ 1`. -/
theorem not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_extreme_alpha_fifteenth
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 15 : ℝ))
    (halphaLo : (127 / 128 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  by_cases hSixteenth : eps ≤ (1 / 16 : ℝ)
  · exact not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_very_high_alpha_sixteenth hc
      hepsPos hSixteenth (by linarith only [halphaLo]) halphaHi
  · exact refute_ft_box_full hc hepsPos (le_of_not_ge hSixteenth) hepsHi halphaLo halphaHi

/-- Unconditional `H_4 ≤ 91` on `0 < eps ≤ 1 / 15` across `127 / 128 ≤ alpha ≤ 1`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_extreme_alpha_fifteenth
    {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hMaxDet : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ} {eps alpha : ℝ}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 15 : ℝ))
    (halphaLo : (127 / 128 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
    (fun hSym => not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_extreme_alpha_fifteenth hc
      hepsPos hepsHi halphaLo halphaHi
      (hasSubcaseTwoBPolarCertificate_of_symmetricGroup hSym))

/-- **Unified `3`-vs-`1` Seven-Tier Total-Sum Staircase & Interior-Strip Master Theorem**:
Establishes `CoveredBySmallerHomothets K 91` across all seven total-sum staircase tiers
(`1 / 44` universal, `1 / 34` on `[2 / 3, 1]`, `1 / 30` on `[7 / 8, 1]`, `1 / 26` on
`[15 / 16, 1]`, `1 / 21` on `[31 / 32, 1]`, `1 / 16` on `[63 / 64, 1]`, `1 / 15` on
`[127 / 128, 1]`), the `2`-dimensional interior critical `diagFace` strip
`255 / 2048 ≤ eps ≤ 1 / 8, 1 ≤ alpha * (3 - 12 * eps) ≤ 1 + 1 / 1048576`, the universal
near-eighth band `(1 / 8 - 1 / 2147483648, 1 / 8] × [0, 1]`, and the full exterior `eps ≥ 1 / 8`,
`alpha * (3 - 12 * eps) < 1`, and `1 < 6 * eps + 4 * alpha * eps * (1 - 2 * eps)`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_totalSum_master
    {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hMaxDet : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ} {eps alpha : ℝ}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps) (hepsHi : eps < (1 / 2 : ℝ))
    (halphaLo : 0 ≤ alpha) (halphaHi : alpha ≤ 1)
    (hRegime :
      eps ≤ (1 / 44 : ℝ) ∨
      (eps ≤ (1 / 34 : ℝ) ∧ (2 / 3 : ℝ) ≤ alpha) ∨
      (eps ≤ (1 / 30 : ℝ) ∧ (7 / 8 : ℝ) ≤ alpha) ∨
      (eps ≤ (1 / 26 : ℝ) ∧ (15 / 16 : ℝ) ≤ alpha) ∨
      (eps ≤ (1 / 21 : ℝ) ∧ (31 / 32 : ℝ) ≤ alpha) ∨
      (eps ≤ (1 / 16 : ℝ) ∧ (63 / 64 : ℝ) ≤ alpha) ∨
      (eps ≤ (1 / 15 : ℝ) ∧ (127 / 128 : ℝ) ≤ alpha) ∨
      ((255 / 2048 : ℝ) ≤ eps ∧ eps ≤ (1 / 8 : ℝ) ∧
        1 ≤ alpha * (3 - 12 * eps) ∧ alpha * (3 - 12 * eps) ≤ 1 + (1 / 1048576 : ℝ)) ∨
      ((1 / 8 : ℝ) - (1 / 2147483648 : ℝ) < eps ∧ eps ≤ (1 / 8 : ℝ)) ∨
      (1 / 8 : ℝ) ≤ eps ∨
      alpha * (3 - 12 * eps) < 1 ∨
      1 < 6 * eps + 4 * alpha * eps * (1 - 2 * eps)) :
    CoveredBySmallerHomothets K 91 := by
  rcases hRegime with hFF | ⟨hTF, hA⟩ | ⟨hTh, hA⟩ | ⟨hTS, hA⟩ | ⟨hTO, hA⟩ | ⟨hSX, hA⟩ |
      ⟨hFT, hA⟩ | ⟨hBLo, hBHi, hCLo, hCHi⟩ | ⟨hNLo, hNHi⟩ | hGeEighth | hDF | hAF
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_le_forty_fourth
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hFF halphaLo halphaHi
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_upper_third_thirty_fourth
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hTF hA halphaHi
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_high_alpha_thirtieth
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hTh hA halphaHi
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_top_alpha_twenty_sixth
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hTS hA halphaHi
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_near_top_twenty_first
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hTO hA halphaHi
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_very_high_alpha_sixteenth
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hSX hA halphaHi
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_extreme_alpha_fifteenth
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hFT hA halphaHi
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_critical_diagFace_band
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hBLo hBHi hCLo hCHi
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_near_eighth_band
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hNLo hNHi halphaLo halphaHi
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_outside_window
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hepsHi halphaLo halphaHi (Or.inr (Or.inl hGeEighth))
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_outside_window
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hepsHi halphaLo halphaHi (Or.inr (Or.inr (Or.inl hDF)))
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_outside_window
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hepsHi halphaLo halphaHi (Or.inr (Or.inr (Or.inr (Or.inl hAF))))

end

end TruthMines.HadwigerCoveringFourDim
