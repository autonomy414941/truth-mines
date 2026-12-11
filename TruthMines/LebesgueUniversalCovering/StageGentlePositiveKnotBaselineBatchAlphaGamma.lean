import TruthMines.LebesgueUniversalCovering.WarpTreeCert
import TruthMines.LebesgueUniversalCovering.StageGentlePositiveKnotContext
set_option autoImplicit false
namespace TruthMines.LebesgueUniversalCovering

def stageGentlePositiveKnot_b0_r0_1_29_segsT : SegsT := mkPairSegsT stageGentlePositiveKnot_r0_sQi_29 stageGentlePositiveKnot_sYm_1
private noncomputable def stageGentlePositiveKnot_b0_r0_1_29_rb : BlitzNode := (.empty [(.diam (nat_lit 1) (nat_lit 0) (Int.ofNat (nat_lit 4705882352)) (Int.negSucc (nat_lit 8823529410)) (Int.ofNat (nat_lit 9999999999))), (.diam (nat_lit 2) (nat_lit 1) (Int.negSucc (nat_lit 8419470023)) (Int.ofNat (nat_lit 5395602330)) (Int.ofNat (nat_lit 10000000000))), (.diam (nat_lit 3) (nat_lit 2) (Int.ofNat (nat_lit 9956151035)) (Int.ofNat (nat_lit 935444579)) (Int.ofNat (nat_lit 10000000000)))])
noncomputable def stageGentlePositiveKnot_b0_r0_1_29_r : FastNode := stageGentlePositiveKnot_b0_r0_1_29_rb.toFastNode
private theorem stageGentlePositiveKnot_b0_r0_1_29_rb_ok : verifyWarpNode false stageGentlePositiveKnot_b0_r0_1_29_segsT stageGentlePositiveKnotSideTable stageGentlePositiveKnot_baseB0_0_pt initBoxT PTree.empty 0 stageGentlePositiveKnot_b0_r0_1_29_rb = true := by decide +kernel
theorem stageGentlePositiveKnot_b0_r0_1_29_r_ok : verifyHyperNode false stageGentlePositiveKnot_b0_r0_1_29_segsT stageGentlePositiveKnotSideTable stageGentlePositiveKnot_baseB0_0_pt initBoxT PTree.empty 0 stageGentlePositiveKnot_b0_r0_1_29_r = true := hyperNode_of_warp stageGentlePositiveKnot_b0_r0_1_29_rb_ok
noncomputable def stageGentlePositiveKnot_b0_r0_1_29_job : PairJobCert PlacementCert := ⟨mkPairSegs stageGentlePositiveKnot_r0_sQi_29 stageGentlePositiveKnot_sYm_1, stageGentlePositiveKnot_b0_r0_1_29_r.toCertNode⟩
theorem stageGentlePositiveKnot_b0_r0_1_29_job_ok : verifyOnePairJob (((qmk (-7727345491790228577604932479) 175800986699287736209812103535), (qmk 191894870127488320957018880877 351601973398575472419624207070)), ((qmk (-29828497713771449382141689575) 477339329190879748139803463567), (qmk 256788999336229021689589146218 477339329190879748139803463567))) (((qmk (-11895929492538455058169416640) 123778462263635963275063695829), (qmk 64501937940661179849177693873 123778462263635963275063695829)), ((qmk (-38216454751486161448574124978) 384845707052228044622561484131), (qmk 199891476104884415460958496656 384845707052228044622561484131))) false stageGentlePositiveKnot_baseB0_0 (leafPlacementFn stageGentlePositiveKnotSideTable stageGentlePositiveKnot_baseB0_0) stageGentlePositiveKnot_b0_r0_1_29_job = true :=
  pairJobHyper_intro stageGentlePositiveKnot_r0_sQi_29_ok stageGentlePositiveKnot_sYm_1_ok stageGentlePositiveKnotSideTable_ord stageGentlePositiveKnot_baseB0_0_pt_eq stageGentlePositiveKnot_baseB0_0_len_ok stageGentlePositiveKnot_b0_r0_1_29_r_ok

end TruthMines.LebesgueUniversalCovering
