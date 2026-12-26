/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.SymmetricDesign81163.Order13Pair1_13Row5

@[expose] public section

set_option autoImplicit false

/-!
# Pure-Kernel Row-`4` and Orbit Join Refutations for Pair `(1, 13)`

Row-`4` candidate certificates and joint orbit refutations for `(p₁, p₂) = (1, 13)`.
-/

namespace TruthMines.SymmetricDesign81163.KernelEngine.Pair1_13

open TruthMines.SymmetricDesign81163.KernelEngine

def allowR4_4_2 : List Nat := [104582446703, 130352250479, 181866993843, 10531461678, 79250938414, 20540948166, 72080555718, 30337484011, 64697222379, 21885453458, 73425061010, 116932264613, 125522199205, 31423587347, 65783325715, 151968313390, 152752904717]
theorem r4_4_2 : verifyR4 table 4 2 allowR4_4_2 = true := by decide +kernel

def allowR4_4_8 : List Nat := [163910113930, 10360822517, 79080299253, 11069383218, 79788859954, 150218000526, 159210581130, 176390450314, 107644861154, 133414664930, 21906939089, 73446546641, 22309599929, 73849207481, 48862198399, 31838738582, 66198476950]
theorem r4_4_8 : verifyR4 table 4 8 allowR4_4_8 = true := by decide +kernel

def allowR4_4_21 : List Nat := [155189126355, 172368995539, 155322038423, 172501907607, 44859533458, 182451469841, 96526969511, 139476642471, 106206372910, 131976176686, 99193807902, 142143480862, 50093380748]
theorem r4_4_21 : verifyR4 table 4 21 allowR4_4_21 = true := by decide +kernel

def allowR4_6_2 : List Nat := [155298165895, 172478035079, 156392796804, 173572665988, 113572174970, 122162109562, 97847226589, 140796899549, 159195151483, 176375020667, 185627864224, 185624516333, 168585628317, 151948151311, 151939216945, 48882646138, 6333275338]
theorem r4_6_2 : verifyR4 table 6 2 allowR4_6_2 = true := by decide +kernel

def allowR4_6_8 : List Nat := [112135825041, 120725759633, 112081115354, 120671049946, 18035321615, 69574929167, 27315712138, 61675450506, 105249529072, 131019332848, 114110096510, 122700031102, 150197789315, 13298951380, 82018428116, 151832539696, 23362043556, 74901651108]
theorem r4_6_8 : verifyR4 table 6 8 allowR4_6_8 = true := by decide +kernel

def allowR4_6_21 : List Nat := [155165520005, 172345389189, 104301987529, 130071791305, 10080887458, 78800364194, 114094595690, 122684530282, 105504615066, 131274418842, 114782727196, 123372661788]
theorem r4_6_21 : verifyR4 table 6 21 allowR4_6_21 = true := by decide +kernel

def allowR4_12_2 : List Nat := [181869824087, 27297596077, 61657334445, 96126729839, 139076402799, 87786295552, 36817355419, 53997224603, 11952560384, 80672037120, 40409063023, 57588932207]
theorem r4_12_2 : verifyR4 table 12 2 allowR4_12_2 = true := by decide +kernel

def allowR4_12_8 : List Nat := [36247782042, 53427651226, 88324217079, 166594710037, 116262258718, 124852193310, 116933344870, 125523279462, 14290543161, 83010019897, 14251582553, 82971059289, 110256217091, 136026020867]
theorem r4_12_8 : verifyR4 table 12 8 allowR4_12_8 = true := by decide +kernel

def allowR4_13_2 : List Nat := [113443422758, 122033357350, 113424024176, 122013958768, 12544211500, 81263688236, 12493880044, 81213356780, 98679475743, 141629148703, 98658242160, 141607915120, 23947424797, 75487032349, 23898404056, 75438011608]
theorem r4_13_2 : verifyR4 table 13 2 allowR4_13_2 = true := by decide +kernel

def allowR4_13_3 : List Nat := [44361370259, 44330437385, 99217398380, 142167071340, 99215301236, 142164974196, 91198105187, 91159832309, 117314990621, 125904925213, 117313942049, 125903876641, 14289515106, 83008991842, 14252815086, 82972291822, 23370220570, 74909828122, 40561886244, 57741755428, 23360783422, 74900390974, 23381230673, 74920838225, 23375201384, 74914808936, 40543274091, 57723143275]
theorem r4_13_3 : verifyR4 table 13 3 allowR4_13_3 = true := by decide +kernel

def allowR4_13_7 : List Nat := [113072976419, 121662911011, 147424326235, 147394966219, 44354790104, 113020547819, 121610482411, 44348498672, 182030283345, 113307398750, 121897333342, 113304515177, 121894449769, 182020584054, 96524408880, 139474081840, 96528865332, 139478538292, 96515233875, 139464906835, 96516282468, 139465955428, 185370748440, 116647863845, 125237798437, 116644980272, 125234914864, 185361049149, 151440618539, 117106308208, 125696242800, 151408899236, 117067248901, 125657183493, 93042805852, 93037038706]
theorem r4_13_7 : verifyR4 table 13 7 allowR4_13_7 = true := by decide +kernel

def allowR4_13_8 : List Nat := [4757010647, 4754127074, 13752957483, 82472434219, 13701577455, 82421054191, 49151354391, 49129858665, 40563482219, 57743351403, 40561909361, 57741778545]
theorem r4_13_8 : verifyR4 table 13 8 allowR4_13_8 = true := by decide +kernel

def allowR4_13_18 : List Nat := [113073498661, 121663433253, 147424848477, 147395488461, 113021070061, 121611004653, 105290428968, 131060232744, 105237213939, 131007017715, 116798095388, 125388029980, 116776861805, 125366796397, 5174818022, 5160662300, 151441140781, 117106830450, 125696765042, 151409421478, 117067771143, 125657705735]
theorem r4_13_18 : verifyR4 table 13 18 allowR4_13_18 = true := by decide +kernel

def allowR4_13_20 : List Nat := [156389690386, 173569559570, 10378679344, 79098156080, 156368456803, 173548325987, 10347484327, 79066961063, 96933878351, 139883551311, 96926014061, 139875687021, 97857439762, 140807112722, 97849575472, 140799248432, 3965549789, 3950345495, 21380546152, 72920153704, 21367963288, 72907570840, 116799139359, 125389073951, 116777643633, 125367578225]
theorem r4_13_20 : verifyR4 table 13 20 allowR4_13_20 = true := by decide +kernel

def allowR4_14_2 : List Nat := [98657979502, 141607652462, 116242071150, 124832005742, 40066402433, 57246271617, 160682766867, 177862636051, 160663384105, 177843253289]
theorem r4_14_2 : verifyR4 table 14 2 allowR4_14_2 = true := by decide +kernel

def allowR4_14_3 : List Nat := [87437914209, 104582177389, 130351981165, 96514163279, 139463836239, 105103783568, 130873587344, 185388016853, 108342114911, 134111918687, 160287993903, 177467863087, 160683567637, 177863436821, 14698437199, 83417913935, 14691117669, 83410594405, 109261389424, 135031193200, 101366398049, 144316071009]
theorem r4_14_3 : verifyR4 table 14 3 allowR4_14_3 = true := by decide +kernel

def allowR4_14_7 : List Nat := [27414100646, 61773839014, 10345880334, 79065357070, 105298046509, 131067850285, 36577581666, 53757450850, 114828016146, 123417950738, 91195747936, 108340011116, 134109814892, 151668162838, 14698465845, 83417942581, 109281049710, 135050853486]
theorem r4_14_7 : verifyR4 table 14 7 allowR4_14_7 = true := by decide +kernel

def allowR4_14_8 : List Nat := [9201069300, 77920546036, 9333714182, 78053190918, 3415881945, 186085048328, 40432094469, 57611963653, 40563985436, 57743854620, 169922138216]
theorem r4_14_8 : verifyR4 table 14 8 allowR4_14_8 = true := by decide +kernel

def allowR4_14_18 : List Nat := [94899633928, 137849306888, 95364668454, 138314341414, 95452217092, 138401890052, 112802426646, 121392361238, 105243350057, 131013153833, 36550858849, 53730728033, 91148389934, 101471621687, 144421294647]
theorem r4_14_18 : verifyR4 table 14 18 allowR4_14_18 = true := by decide +kernel

def allowR4_14_20 : List Nat := [94963065885, 137912738845, 155188866257, 172368735441, 95193807596, 138143480556, 155475639931, 172655509115, 44345198113, 104852191858, 130621995634, 105251987543, 131021791319, 36520432881, 53700302065, 30365574858, 64725313226, 91160435279, 23232285915, 74771893467, 32078159052, 66437897420]
theorem r4_14_20 : verifyR4 table 14 20 allowR4_14_20 = true := by decide +kernel

def allowR4_15_2 : List Nat := [95231288849, 138180961809, 103889377019, 129659180795, 155987251349, 173167120533, 87439989335, 10361848046, 79081324782, 156521814651, 173701683835, 114117974118, 122707908710, 106438983201, 132208786977, 99211943952, 142161616912, 30501315310, 64861053678, 40543034476, 57722903660]
theorem r4_15_2 : verifyR4 table 15 2 allowR4_15_2 = true := by decide +kernel

def allowR4_15_8 : List Nat := [44354790036, 157059736191, 174239605375, 48382106257, 40432967777, 57612836961, 49129338996]
theorem r4_15_8 : verifyR4 table 15 8 allowR4_15_8 = true := by decide +kernel

theorem join_4_15_21 : verifyOrbitJoin 4 1 13 15 21 allowR4_4_21 allowR5_4_15 = true := by decide +kernel
theorem refuted_4_15_21 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 4 1 13 15 21 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_4_15 r4_4_21 join_4_15_21 c

theorem join_4_23_21 : verifyOrbitJoin 4 1 13 23 21 allowR4_4_21 allowR5_4_23 = true := by decide +kernel
theorem refuted_4_23_21 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 4 1 13 23 21 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_4_23 r4_4_21 join_4_23_21 c

theorem join_4_48_2 : verifyOrbitJoin 4 1 13 48 2 allowR4_4_2 allowR5_4_48 = true := by decide +kernel
theorem refuted_4_48_2 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 4 1 13 48 2 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_4_48 r4_4_2 join_4_48_2 c

theorem join_4_48_8 : verifyOrbitJoin 4 1 13 48 8 allowR4_4_8 allowR5_4_48 = true := by decide +kernel
theorem refuted_4_48_8 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 4 1 13 48 8 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_4_48 r4_4_8 join_4_48_8 c

theorem join_4_52_2 : verifyOrbitJoin 4 1 13 52 2 allowR4_4_2 allowR5_4_52 = true := by decide +kernel
theorem refuted_4_52_2 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 4 1 13 52 2 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_4_52 r4_4_2 join_4_52_2 c

theorem join_4_52_8 : verifyOrbitJoin 4 1 13 52 8 allowR4_4_8 allowR5_4_52 = true := by decide +kernel
theorem refuted_4_52_8 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 4 1 13 52 8 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_4_52 r4_4_8 join_4_52_8 c

theorem join_6_15_21 : verifyOrbitJoin 6 1 13 15 21 allowR4_6_21 allowR5_6_15 = true := by decide +kernel
theorem refuted_6_15_21 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 6 1 13 15 21 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_6_15 r4_6_21 join_6_15_21 c

theorem join_6_23_21 : verifyOrbitJoin 6 1 13 23 21 allowR4_6_21 allowR5_6_23 = true := by decide +kernel
theorem refuted_6_23_21 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 6 1 13 23 21 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_6_23 r4_6_21 join_6_23_21 c

theorem join_6_48_2 : verifyOrbitJoin 6 1 13 48 2 allowR4_6_2 allowR5_6_48 = true := by decide +kernel
theorem refuted_6_48_2 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 6 1 13 48 2 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_6_48 r4_6_2 join_6_48_2 c

theorem join_6_48_8 : verifyOrbitJoin 6 1 13 48 8 allowR4_6_8 allowR5_6_48 = true := by decide +kernel
theorem refuted_6_48_8 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 6 1 13 48 8 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_6_48 r4_6_8 join_6_48_8 c

theorem join_6_52_2 : verifyOrbitJoin 6 1 13 52 2 allowR4_6_2 allowR5_6_52 = true := by decide +kernel
theorem refuted_6_52_2 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 6 1 13 52 2 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_6_52 r4_6_2 join_6_52_2 c

theorem join_6_52_8 : verifyOrbitJoin 6 1 13 52 8 allowR4_6_8 allowR5_6_52 = true := by decide +kernel
theorem refuted_6_52_8 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 6 1 13 52 8 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_6_52 r4_6_8 join_6_52_8 c

theorem join_12_26_2 : verifyOrbitJoin 12 1 13 26 2 allowR4_12_2 allowR5_12_26 = true := by decide +kernel
theorem refuted_12_26_2 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 12 1 13 26 2 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_12_26 r4_12_2 join_12_26_2 c

theorem join_12_26_8 : verifyOrbitJoin 12 1 13 26 8 allowR4_12_8 allowR5_12_26 = true := by decide +kernel
theorem refuted_12_26_8 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 12 1 13 26 8 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_12_26 r4_12_8 join_12_26_8 c

theorem join_12_32_2 : verifyOrbitJoin 12 1 13 32 2 allowR4_12_2 allowR5_12_32 = true := by decide +kernel
theorem refuted_12_32_2 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 12 1 13 32 2 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_12_32 r4_12_2 join_12_32_2 c

theorem join_12_32_8 : verifyOrbitJoin 12 1 13 32 8 allowR4_12_8 allowR5_12_32 = true := by decide +kernel
theorem refuted_12_32_8 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 12 1 13 32 8 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_12_32 r4_12_8 join_12_32_8 c

theorem join_13_17_18 : verifyOrbitJoin 13 1 13 17 18 allowR4_13_18 allowR5_13_17 = true := by decide +kernel
theorem refuted_13_17_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 1 13 17 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_17 r4_13_18 join_13_17_18 c

theorem join_13_17_20 : verifyOrbitJoin 13 1 13 17 20 allowR4_13_20 allowR5_13_17 = true := by decide +kernel
theorem refuted_13_17_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 1 13 17 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_17 r4_13_20 join_13_17_20 c

theorem join_13_20_2 : verifyOrbitJoin 13 1 13 20 2 allowR4_13_2 allowR5_13_20 = true := by decide +kernel
theorem refuted_13_20_2 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 1 13 20 2 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_20 r4_13_2 join_13_20_2 c

theorem join_13_20_8 : verifyOrbitJoin 13 1 13 20 8 allowR4_13_8 allowR5_13_20 = true := by decide +kernel
theorem refuted_13_20_8 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 1 13 20 8 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_20 r4_13_8 join_13_20_8 c

theorem join_13_22_3 : verifyOrbitJoin 13 1 13 22 3 allowR4_13_3 allowR5_13_22 = true := by decide +kernel
theorem refuted_13_22_3 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 1 13 22 3 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_22 r4_13_3 join_13_22_3 c

theorem join_13_22_7 : verifyOrbitJoin 13 1 13 22 7 allowR4_13_7 allowR5_13_22 = true := by decide +kernel
theorem refuted_13_22_7 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 1 13 22 7 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_22 r4_13_7 join_13_22_7 c

theorem join_13_33_2 : verifyOrbitJoin 13 1 13 33 2 allowR4_13_2 allowR5_13_33 = true := by decide +kernel
theorem refuted_13_33_2 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 1 13 33 2 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_33 r4_13_2 join_13_33_2 c

theorem join_13_33_8 : verifyOrbitJoin 13 1 13 33 8 allowR4_13_8 allowR5_13_33 = true := by decide +kernel
theorem refuted_13_33_8 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 1 13 33 8 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_33 r4_13_8 join_13_33_8 c

theorem join_14_17_18 : verifyOrbitJoin 14 1 13 17 18 allowR4_14_18 allowR5_14_17 = true := by decide +kernel
theorem refuted_14_17_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 1 13 17 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_17 r4_14_18 join_14_17_18 c

theorem join_14_17_20 : verifyOrbitJoin 14 1 13 17 20 allowR4_14_20 allowR5_14_17 = true := by decide +kernel
theorem refuted_14_17_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 1 13 17 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_17 r4_14_20 join_14_17_20 c

theorem join_14_20_2 : verifyOrbitJoin 14 1 13 20 2 allowR4_14_2 allowR5_14_20 = true := by decide +kernel
theorem refuted_14_20_2 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 1 13 20 2 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_20 r4_14_2 join_14_20_2 c

theorem join_14_20_8 : verifyOrbitJoin 14 1 13 20 8 allowR4_14_8 allowR5_14_20 = true := by decide +kernel
theorem refuted_14_20_8 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 1 13 20 8 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_20 r4_14_8 join_14_20_8 c

theorem join_14_22_3 : verifyOrbitJoin 14 1 13 22 3 allowR4_14_3 allowR5_14_22 = true := by decide +kernel
theorem refuted_14_22_3 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 1 13 22 3 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_22 r4_14_3 join_14_22_3 c

theorem join_14_22_7 : verifyOrbitJoin 14 1 13 22 7 allowR4_14_7 allowR5_14_22 = true := by decide +kernel
theorem refuted_14_22_7 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 1 13 22 7 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_22 r4_14_7 join_14_22_7 c

theorem join_14_33_2 : verifyOrbitJoin 14 1 13 33 2 allowR4_14_2 allowR5_14_33 = true := by decide +kernel
theorem refuted_14_33_2 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 1 13 33 2 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_33 r4_14_2 join_14_33_2 c

theorem join_14_33_8 : verifyOrbitJoin 14 1 13 33 8 allowR4_14_8 allowR5_14_33 = true := by decide +kernel
theorem refuted_14_33_8 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 1 13 33 8 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_33 r4_14_8 join_14_33_8 c

theorem join_15_26_2 : verifyOrbitJoin 15 1 13 26 2 allowR4_15_2 allowR5_15_26 = true := by decide +kernel
theorem refuted_15_26_2 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 1 13 26 2 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_26 r4_15_2 join_15_26_2 c

theorem join_15_26_8 : verifyOrbitJoin 15 1 13 26 8 allowR4_15_8 allowR5_15_26 = true := by decide +kernel
theorem refuted_15_26_8 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 1 13 26 8 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_26 r4_15_8 join_15_26_8 c

theorem join_15_32_2 : verifyOrbitJoin 15 1 13 32 2 allowR4_15_2 allowR5_15_32 = true := by decide +kernel
theorem refuted_15_32_2 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 1 13 32 2 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_32 r4_15_2 join_15_32_2 c

theorem join_15_32_8 : verifyOrbitJoin 15 1 13 32 8 allowR4_15_8 allowR5_15_32 = true := by decide +kernel
theorem refuted_15_32_8 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 1 13 32 8 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_32 r4_15_8 join_15_32_8 c

def orbitsTree : BTree (Nat × Nat × Nat) :=
  (BTree.branch (BTree.branch (BTree.branch (BTree.branch (BTree.branch (BTree.leaf (4, 15, 21)) (BTree.leaf (4, 23, 21))) (BTree.branch (BTree.leaf (4, 48, 2)) (BTree.leaf (4, 48, 8)))) (BTree.branch (BTree.branch (BTree.leaf (4, 52, 2)) (BTree.leaf (4, 52, 8))) (BTree.branch (BTree.leaf (6, 15, 21)) (BTree.branch (BTree.leaf (6, 23, 21)) (BTree.leaf (6, 48, 2)))))) (BTree.branch (BTree.branch (BTree.branch (BTree.leaf (6, 48, 8)) (BTree.leaf (6, 52, 2))) (BTree.branch (BTree.leaf (6, 52, 8)) (BTree.leaf (12, 26, 2)))) (BTree.branch (BTree.branch (BTree.leaf (12, 26, 8)) (BTree.leaf (12, 32, 2))) (BTree.branch (BTree.leaf (12, 32, 8)) (BTree.branch (BTree.leaf (13, 17, 18)) (BTree.leaf (13, 17, 20))))))) (BTree.branch (BTree.branch (BTree.branch (BTree.branch (BTree.leaf (13, 20, 2)) (BTree.leaf (13, 20, 8))) (BTree.branch (BTree.leaf (13, 22, 3)) (BTree.leaf (13, 22, 7)))) (BTree.branch (BTree.branch (BTree.leaf (13, 33, 2)) (BTree.leaf (13, 33, 8))) (BTree.branch (BTree.leaf (14, 17, 18)) (BTree.branch (BTree.leaf (14, 17, 20)) (BTree.leaf (14, 20, 2)))))) (BTree.branch (BTree.branch (BTree.branch (BTree.leaf (14, 20, 8)) (BTree.leaf (14, 22, 3))) (BTree.branch (BTree.leaf (14, 22, 7)) (BTree.leaf (14, 33, 2)))) (BTree.branch (BTree.branch (BTree.leaf (14, 33, 8)) (BTree.leaf (15, 26, 2))) (BTree.branch (BTree.leaf (15, 26, 8)) (BTree.branch (BTree.leaf (15, 32, 2)) (BTree.leaf (15, 32, 8))))))))

/-- Refutes every canonical Row-`3` orbit assigned to column pair `(1, 13)`. -/
theorem pair_refuted {i0 j3 i4 : Nat}
    (hm : orbitsTree.Mem (i0, j3, i4))
    (c : OrbitCompletion) : ¬ ValidOrbitCompletion i0 1 13 j3 i4 c :=
  (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_4_15_21 c) (fun h => by cases h; exact refuted_4_23_21 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_4_48_2 c) (fun h => by cases h; exact refuted_4_48_8 c))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_4_52_2 c) (fun h => by cases h; exact refuted_4_52_8 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_6_15_21 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_6_23_21 c) (fun h => by cases h; exact refuted_6_48_2 c))))) (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_6_48_8 c) (fun h => by cases h; exact refuted_6_52_2 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_6_52_8 c) (fun h => by cases h; exact refuted_12_26_2 c))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_12_26_8 c) (fun h => by cases h; exact refuted_12_32_2 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_12_32_8 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_13_17_18 c) (fun h => by cases h; exact refuted_13_17_20 c)))))) (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_13_20_2 c) (fun h => by cases h; exact refuted_13_20_8 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_13_22_3 c) (fun h => by cases h; exact refuted_13_22_7 c))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_13_33_2 c) (fun h => by cases h; exact refuted_13_33_8 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_14_17_18 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_14_17_20 c) (fun h => by cases h; exact refuted_14_20_2 c))))) (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_14_20_8 c) (fun h => by cases h; exact refuted_14_22_3 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_14_22_7 c) (fun h => by cases h; exact refuted_14_33_2 c))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_14_33_8 c) (fun h => by cases h; exact refuted_15_26_2 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_15_26_8 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_15_32_2 c) (fun h => by cases h; exact refuted_15_32_8 c))))))) hm

end TruthMines.SymmetricDesign81163.KernelEngine.Pair1_13
