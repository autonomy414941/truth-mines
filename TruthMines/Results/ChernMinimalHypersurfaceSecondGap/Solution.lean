module

public import TruthMines.Results.ChernMinimalHypersurfaceSecondGap.Statement
import TruthMines.Results.ChernMinimalHypersurfaceSecondGap.QuarticOmoriYauCascadeAndSecondGap

/-!
# Solution for Chern's Second Gap Conjecture Pinching Records

Proves all 28 settled `Claim.*` theorems declared in
`TruthMines.Results.ChernMinimalHypersurfaceSecondGap.Statement` from the pure-kernel
harmonic-projection and 4D Cayley–Hamilton cascade theorems in
`QuarticOmoriYauCascadeAndSecondGap`.
-/

set_option autoImplicit false

namespace TruthMines.Results.ChernMinimalHypersurfaceSecondGap

open TruthMines.ChernMinimalHypersurfaceSecondGap

/-- **All-Dimensions Harmonic Second Pinching Bound (`S > (18 / 11) n` for all `n ≥ 4`)**:
every complete CSC minimal hypersurface model `M : CompleteCSCMinimalHypersurfaceModel n S` of
dimension `n ≥ 4` with `S > n` satisfies `(18 / 11) n < S`. -/
public theorem chernSecondGapGt18Div11AllDim_proved : Claim.chernSecondGapGt18Div11AllDim_proved :=
fun _ _ hn M hnS => second_gap_gt_18_div_11 hn M hnS

/-- **General-Orthonormal-Frame 5-Jet All-Dimensions Pinching Bound (`S > (18 / 11) n`, `n ≥ 4`)**. -/
public theorem chernGaussCodazziSecondGapGt18Div11AllDim_proved : Claim.chernGaussCodazziSecondGapGt18Div11AllDim_proved :=
fun _ _ hn M hnS => gauss_codazzi_second_gap_gt_18_div_11 hn M hnS

/-- **Medium-Dimension Second Pinching Bound (`S > (5 / 3) n` for `4 ≤ n ≤ 20`)**. -/
public theorem chernSecondGapGt5Div3Le20_proved : Claim.chernSecondGapGt5Div3Le20_proved :=
fun _ _ hn4 hn20 M hnS => second_gap_gt_5_div_3_of_le_20 hn4 hn20 M hnS

/-- **General-Frame Medium-Dimension Pinching Bound (`S > (5 / 3) n` for `4 ≤ n ≤ 20`)**. -/
public theorem chernGaussCodazziSecondGapGt5Div3Le20_proved : Claim.chernGaussCodazziSecondGapGt5Div3Le20_proved :=
fun _ _ hn4 hn20 M hnS => gauss_codazzi_second_gap_gt_5_div_3_of_le_20 hn4 hn20 M hnS

/-- **Dimensions `4 ≤ n ≤ 10` Second Pinching Bound (`S > (17 / 10) n`)**. -/
public theorem chernSecondGapGt17Div10Le10_proved : Claim.chernSecondGapGt17Div10Le10_proved :=
fun _ _ hn4 hn10 M hnS => second_gap_gt_17_div_10_of_le_10 hn4 hn10 M hnS

/-- **General-Frame `4 ≤ n ≤ 10` Pinching Bound (`S > (17 / 10) n`)**. -/
public theorem chernGaussCodazziSecondGapGt17Div10Le10_proved : Claim.chernGaussCodazziSecondGapGt17Div10Le10_proved :=
fun _ _ hn4 hn10 M hnS => gauss_codazzi_second_gap_gt_17_div_10_of_le_10 hn4 hn10 M hnS

/-- **Dimensions `4 ≤ n ≤ 8` Second Pinching Bound (`S > (12 / 7) n`)**. -/
public theorem chernSecondGapGt12Div7Le8_proved : Claim.chernSecondGapGt12Div7Le8_proved :=
fun _ _ hn4 hn8 M hnS => second_gap_gt_12_div_7_of_le_8 hn4 hn8 M hnS

/-- **General-Frame `4 ≤ n ≤ 8` Pinching Bound (`S > (12 / 7) n`)**. -/
public theorem chernGaussCodazziSecondGapGt12Div7Le8_proved : Claim.chernGaussCodazziSecondGapGt12Div7Le8_proved :=
fun _ _ hn4 hn8 M hnS => gauss_codazzi_second_gap_gt_12_div_7_of_le_8 hn4 hn8 M hnS

/-- **Dimensions `4 ≤ n ≤ 7` Second Pinching Bound (`S > (40 / 23) n`)**. -/
public theorem chernSecondGapGt40Div23Le7_proved : Claim.chernSecondGapGt40Div23Le7_proved :=
fun _ _ hn4 hn7 M hnS => second_gap_gt_40_div_23_of_le_7 hn4 hn7 M hnS

/-- **General-Frame `4 ≤ n ≤ 7` Pinching Bound (`S > (40 / 23) n`)**. -/
public theorem chernGaussCodazziSecondGapGt40Div23Le7_proved : Claim.chernGaussCodazziSecondGapGt40Div23Le7_proved :=
fun _ _ hn4 hn7 M hnS => gauss_codazzi_second_gap_gt_40_div_23_of_le_7 hn4 hn7 M hnS

/-- **Dimensions `4 ≤ n ≤ 6` Second Pinching Bound (`S > (7 / 4) n`)**. -/
public theorem chernSecondGapGt7Div4Le6_proved : Claim.chernSecondGapGt7Div4Le6_proved :=
fun _ _ hn4 hn6 M hnS => second_gap_gt_7_div_4_of_le_6 hn4 hn6 M hnS

/-- **General-Frame `4 ≤ n ≤ 6` Pinching Bound (`S > (7 / 4) n`)**. -/
public theorem chernGaussCodazziSecondGapGt7Div4Le6_proved : Claim.chernGaussCodazziSecondGapGt7Div4Le6_proved :=
fun _ _ hn4 hn6 M hnS => gauss_codazzi_second_gap_gt_7_div_4_of_le_6 hn4 hn6 M hnS

/-- **Dimensions `4 ≤ n ≤ 5` Second Pinching Bound (`S > (25 / 14) n`)**. -/
public theorem chernSecondGapGt25Div14Le5_proved : Claim.chernSecondGapGt25Div14Le5_proved :=
fun _ _ hn4 hn5 M hnS => second_gap_gt_25_div_14_of_le_5 hn4 hn5 M hnS

/-- **General-Frame `4 ≤ n ≤ 5` Pinching Bound (`S > (25 / 14) n`)**. -/
public theorem chernGaussCodazziSecondGapGt25Div14Le5_proved : Claim.chernGaussCodazziSecondGapGt25Div14Le5_proved :=
fun _ _ hn4 hn5 M hnS => gauss_codazzi_second_gap_gt_25_div_14_of_le_5 hn4 hn5 M hnS

/-- **Four-Dimensional Pinching Record (`S > (50 / 27) * 4 = 200 / 27` for `n = 4`)**:
surpasses `S > 7` and Cheng–Li–Wei (`arXiv:2610.05276v1`, `S > (50000 / 29609) n`). -/
public theorem chernSecondGapGt50Div27Dim4_proved : Claim.chernSecondGapGt50Div27Dim4_proved :=
fun _ M hnS => second_gap_gt_50_div_27_dim_4 M hnS

/-- **General-Frame Four-Dimensional Pinching Record (`S > (50 / 27) * 4 = 200 / 27` for `n = 4`)**. -/
public theorem chernGaussCodazziSecondGapGt50Div27Dim4_proved : Claim.chernGaussCodazziSecondGapGt50Div27Dim4_proved :=
fun _ M hnS => gauss_codazzi_second_gap_gt_50_div_27_dim_4 M hnS

/-- **All-Dimensions Improved Second Pinching Bound (`S > (13 / 8) n` for all `n ≥ 4`)**. -/
public theorem chernSecondGapGt13Div8AllDim_proved : Claim.chernSecondGapGt13Div8AllDim_proved :=
fun _ _ hn M hnS => second_gap_gt_13_div_8 hn M hnS

/-- **General-Orthonormal-Frame 5-Jet All-Dimensions Pinching Bound (`S > (13 / 8) n`, `n ≥ 4`)**. -/
public theorem chernGaussCodazziSecondGapGt13Div8AllDim_proved : Claim.chernGaussCodazziSecondGapGt13Div8AllDim_proved :=
fun _ _ hn M hnS => gauss_codazzi_second_gap_gt_13_div_8 hn M hnS

/-- **Medium-Dimension Improved Second Pinching Bound (`S > (5 / 3) n` for `4 ≤ n ≤ 14`)**. -/
public theorem chernSecondGapGt5Div3Le14_proved : Claim.chernSecondGapGt5Div3Le14_proved :=
fun _ _ hn4 hn14 M hnS => second_gap_gt_5_div_3_of_le_14 hn4 hn14 M hnS

/-- **General-Frame Medium-Dimension Pinching Bound (`S > (5 / 3) n` for `4 ≤ n ≤ 14`)**. -/
public theorem chernGaussCodazziSecondGapGt5Div3Le14_proved : Claim.chernGaussCodazziSecondGapGt5Div3Le14_proved :=
fun _ _ hn4 hn14 M hnS => gauss_codazzi_second_gap_gt_5_div_3_of_le_14 hn4 hn14 M hnS

/-- **Low-Dimension Improved Second Pinching Bound (`S > (17 / 10) n` for `4 ≤ n ≤ 7`)**. -/
public theorem chernSecondGapGt17Div10Le7_proved : Claim.chernSecondGapGt17Div10Le7_proved :=
fun _ _ hn4 hn7 M hnS => second_gap_gt_17_div_10_of_le_7 hn4 hn7 M hnS

/-- **General-Frame Low-Dimension Pinching Bound (`S > (17 / 10) n` for `4 ≤ n ≤ 7`)**. -/
public theorem chernGaussCodazziSecondGapGt17Div10Le7_proved : Claim.chernGaussCodazziSecondGapGt17Div10Le7_proved :=
fun _ _ hn4 hn7 M hnS => gauss_codazzi_second_gap_gt_17_div_10_of_le_7 hn4 hn7 M hnS

/-- **Four-Dimensional Improved Second Pinching Bound (`S > (7 / 4) * 4 = 7` for `n = 4`)**. -/
public theorem chernSecondGapGt7Div4Dim4_proved : Claim.chernSecondGapGt7Div4Dim4_proved :=
fun _ M hnS => second_gap_gt_7_div_4_dim_4 M hnS

/-- **General-Frame Four-Dimensional Pinching Bound (`S > (7 / 4) * 4 = 7` for `n = 4`)**. -/
public theorem chernGaussCodazziSecondGapGt7Div4Dim4_proved : Claim.chernGaussCodazziSecondGapGt7Div4Dim4_proved :=
fun _ M hnS => gauss_codazzi_second_gap_gt_7_div_4_dim_4 M hnS

/-- **All-Dimensions Improved Second Pinching Bound (`S > (21 / 13) n` for all `n ≥ 4`)**. -/
public theorem chernSecondGapGt21Div13AllDim_proved : Claim.chernSecondGapGt21Div13AllDim_proved :=
fun _ _ hn M hnS => second_gap_gt_21_div_13 hn M hnS

/-- **Closed CSC Minimal Hypersurface All-Dimensions Pinching Bound (`S > (21 / 13) n`, `n ≥ 4`)**. -/
public theorem chernCompactSecondGapGt21Div13AllDim_proved : Claim.chernCompactSecondGapGt21Div13AllDim_proved :=
fun _ _ hn M hnS => compact_second_gap_gt_21_div_13 hn M hnS

/-- **Low-Dimension Improved Second Pinching Bound (`S > (5 / 3) n` for `4 ≤ n ≤ 8`)**. -/
public theorem chernSecondGapGt5Div3LowDim_proved : Claim.chernSecondGapGt5Div3LowDim_proved :=
fun _ _ hn4 hn8 M hnS => second_gap_gt_5_div_3_of_le_8 hn4 hn8 M hnS

/-- **Closed Low-Dimension Improved Second Pinching Bound (`S > (5 / 3) n` for `4 ≤ n ≤ 8`)**. -/
public theorem chernCompactSecondGapGt5Div3LowDim_proved : Claim.chernCompactSecondGapGt5Div3LowDim_proved :=
fun _ _ hn4 hn8 M hnS => compact_second_gap_gt_5_div_3_of_le_8 hn4 hn8 M hnS

end TruthMines.Results.ChernMinimalHypersurfaceSecondGap
