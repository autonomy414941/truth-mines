/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.SymmetricDesign81163.Order13Pair0_18Row5Part1
public import TruthMines.Results.SymmetricDesign81163.Order13Pair0_18Row5Part2
public import TruthMines.Results.SymmetricDesign81163.Order13Pair0_18Row4Part1

@[expose] public section

set_option autoImplicit false

/-!
# Row-`4` Candidate Certificates (Part 2) and Orbit Join Refutations for Pair `(0, 18)`

Part 2 of Row-`4` completion certificates and complete orbit join refutations for `(p₁, p₂) = (0, 18)`.
-/

namespace TruthMines.SymmetricDesign81163.KernelEngine.Pair0_18

open TruthMines.SymmetricDesign81163.KernelEngine

def allowR4_13_11 : List Nat := [155071882856, 172251752040, 11051079726, 79770556462, 89806455336, 115585702523, 124175637115, 106973492997, 132743296773, 3945658122, 21525249153, 73064856705, 30522084370, 64881822738, 30777932409, 65137670777, 13736480862, 82455957598, 32796687369, 67156425737, 32749477088, 67109215456]
theorem r4_13_11 : verifyR4 table 13 11 allowR4_13_11 = true := by decide +kernel

def allowR4_13_16 : List Nat := [155067952235, 172247821419, 155195159167, 172375028351, 155470604907, 172650474091, 104066303075, 129836106851, 146994731196, 27423802494, 61783540862, 27696174102, 62055912470, 36276377711, 53456246895, 113996850304, 122586784896, 11053702756, 79773179492, 182807788777, 30741756062, 65101494430, 22337917015, 73877524567, 108181452531, 133951256307, 101471358524, 144421031484, 101469788732, 144419461692]
theorem r4_13_16 : verifyR4 table 13 16 allowR4_13_16 = true := by decide +kernel

def allowR4_13_21 : List Nat := [86503189617, 103950179854, 129719983630, 103951230994, 129721034770, 181915999746, 181867730158, 46899014670, 46879076383, 90485156465, 13165529248, 81885005984, 108050903091, 133820706867, 185668068869, 108337178638, 134106982414]
theorem r4_13_21 : verifyR4 table 13 21 allowR4_13_21 = true := by decide +kernel

def allowR4_14_11 : List Nat := [112513637403, 121103571995, 27796783249, 62156521617, 157102196227, 174282065411, 114087831775, 122677766367, 12530604641, 81250081377, 30784203379, 65143941747, 6055143648, 6457530076]
theorem r4_14_11 : verifyR4 table 14 11 allowR4_14_11 = true := by decide +kernel

def allowR4_14_16 : List Nat := [111963883747, 120553818339, 9184614681, 77904091417, 95342434335, 138292107295, 27430073451, 61789811819, 113550698212, 122140632804, 182435535933, 2723815084, 106572158674, 132341962450, 106571112146, 132340915922, 99212988543, 142162661503, 99198308991, 142147981951, 13567654603, 82287131339, 6463035547, 32213394147, 66573132515]
theorem r4_14_16 : verifyR4 table 14 16 allowR4_14_16 = true := by decide +kernel

def allowR4_14_21 : List Nat := [154773878982, 171953748166, 155325693978, 172505563162, 10226630812, 78946107548, 115585965582, 124175900174, 159206707222, 176386576406, 168180419118, 185668077573, 185623468785, 185623469317]
theorem r4_14_21 : verifyR4 table 14 21 allowR4_14_21 = true := by decide +kernel

def allowR4_15_3 : List Nat := [18838792743, 70378400295, 182938851988, 97597888041, 140547561001, 4880476816, 40275658255, 57455527439]
theorem r4_15_3 : verifyR4 table 15 3 allowR4_15_3 = true := by decide +kernel

def allowR4_15_7 : List Nat := [155573393046, 172753262230, 113031911539, 121621846131, 1788750050, 88873970769, 183481491006, 150729009307, 116646325875, 125236260467, 40804668634, 57984537818, 23891139841, 75430747393]
theorem r4_15_7 : verifyR4 table 15 7 allowR4_15_7 = true := by decide +kernel

def allowR4_15_11 : List Nat := [103547265146, 129317068922, 113304741410, 121894676002, 19113525301, 70653132853, 27822472250, 62182210618, 20580215334, 72119822886, 115031484019, 123621418611, 107524498963, 133294302739, 98924313690, 141873986650, 6994663633]
theorem r4_15_11 : verifyR4 table 15 11 allowR4_15_11 = true := by decide +kernel

def allowR4_15_16 : List Nat := [19096486487, 70636094039, 97856129149, 140805802109, 185375730190, 7000169104]
theorem r4_15_16 : verifyR4 table 15 16 allowR4_15_16 = true := by decide +kernel

def allowR4_15_19 : List Nat := [86503188077, 147148910162, 104167497464, 129937301240, 27027445954, 61387184322, 13300533973, 82020010709, 48888674341]
theorem r4_15_19 : verifyR4 table 15 19 allowR4_15_19 = true := by decide +kernel

def allowR4_16_4 : List Nat := [146342517290, 35482354449, 52662223633, 105114086447, 130883890223, 156789718061, 173969587245, 28218582766, 62578321134]
theorem r4_16_4 : verifyR4 table 16 4 allowR4_16_4 = true := by decide +kernel

def allowR4_16_6 : List Nat := [18042159368, 69581766920, 19244089386, 70783696938, 182435283511, 114761808471, 123351743063, 108181976821, 133951780597, 151422845015, 14253156411, 82972633147]
theorem r4_16_6 : verifyR4 table 16 6 allowR4_16_6 = true := by decide +kernel

def allowR4_16_12 : List Nat := [35337932961, 52517802145, 27126515358, 61486253726, 36294728220, 53474597404, 27804903077, 62164641445, 10619287324, 79338764060, 149835061762, 150592635165, 99883013702, 142832686662]
theorem r4_16_12 : verifyR4 table 16 12 allowR4_16_12 = true := by decide +kernel

def allowR4_16_13 : List Nat := [34560885491, 51740754675, 86235028036, 155078193777, 172258062961, 181240975890, 155479801965, 172659671149, 26758202565, 61117940933, 147151530040, 27022713019, 61382451387, 20317295660, 71856903212, 28892590665, 63252329033, 3529903264, 12522497604, 81241974340, 22562829579, 74102437131]
theorem r4_16_13 : verifyR4 table 16 13 allowR4_16_13 = true := by decide +kernel

def allowR4_16_14 : List Nat := [181867514557, 181865683133, 114358841890, 122948776482, 28870781094, 63230519462, 90362474565, 185625598146, 5281536277, 7035545172]
theorem r4_16_14 : verifyR4 table 16 14 allowR4_16_14 = true := by decide +kernel

def allowR4_16_15 : List Nat := [111824455444, 120414390036, 112635265701, 121225200293, 27520535755, 61880274123, 21922426918, 73462034470, 99187540761, 142137213721, 91156767327, 32079695086, 66439433454, 32886308595, 67246046963]
theorem r4_16_15 : verifyR4 table 16 15 allowR4_16_15 = true := by decide +kernel

def allowR4_18_3 : List Nat := [151179377157, 48106977809, 151130618559, 48054549209, 14247648306, 82967125042, 14240308302, 82959785038, 153020097541, 153009611821]
theorem r4_18_3 : verifyR4 table 18 3 allowR4_18_3 = true := by decide +kernel

def allowR4_18_7 : List Nat := [96525981223, 139475654183, 96512874073, 139462547033, 3018146999, 3000845561, 13340901407, 82060378143, 13329629296, 82049106032, 13317046432, 82036523168, 13295812811, 82015289547]
theorem r4_18_7 : verifyR4 table 18 7 allowR4_18_7 = true := by decide +kernel

def allowR4_19_2 : List Nat := [94918526110, 137868199070, 20540948636, 72080556188, 3958718706, 90477827613, 21909338272, 73448945824, 6200616175, 6187522290]
theorem r4_19_2 : verifyR4 table 19 2 allowR4_19_2 = true := by decide +kernel

def allowR4_19_8 : List Nat := [94904895648, 137854568608, 95318557857, 138268230817, 146844528845, 1945213169, 38658497672, 55838366856, 107809472543, 133579276319, 23116250182, 74655857734]
theorem r4_19_8 : verifyR4 table 19 8 allowR4_19_8 = true := by decide +kernel

def allowR4_19_12 : List Nat := [34684657356, 51864526540, 155463283747, 172643152931, 35355483336, 52535352520, 87661075485, 44885751932, 97981435043, 140931108003, 97979865251, 140929538211, 149835038720, 39626614982, 56806484166]
theorem r4_19_12 : verifyR4 table 19 12 allowR4_19_12 = true := by decide +kernel

def allowR4_19_15 : List Nat := [104568808045, 130338611821, 147776221382, 36519665318, 53699534502, 27931023087, 62290761455, 149788385997, 115970752036, 124560686628, 39774444146, 56954313330]
theorem r4_19_15 : verifyR4 table 19 15 allowR4_19_15 = true := by decide +kernel

def allowR4_20_7 : List Nat := [112008455201, 120598389793, 104045332153, 129815135929, 87399733823, 87388462143, 164832843288, 18829633124, 70369240676, 36280840809, 53460709993, 156789741104, 173969610288, 11053963825, 79773440561, 11958094485, 80677571221, 13738841697, 82458318433, 13701864639, 82421341375, 185671212548, 185671211526, 185625613493, 185625090229, 6499213370, 152471690341]
theorem r4_20_7 : verifyR4 table 20 7 allowR4_20_7 = true := by decide +kernel

def allowR4_21_13 : List Nat := [86233716810, 17495365306, 69034972858, 18030648531, 69570256083, 26763680481, 61123418849, 104702801025, 130472604801, 156946234488, 174126103672, 11030369972, 79749846708, 157304585939, 174484455123, 12493133504, 81212610240, 3938854625]
theorem r4_21_13 : verifyR4 table 21 13 allowR4_21_13 = true := by decide +kernel

def allowR4_21_14 : List Nat := [45669810297, 114761543248, 123351477840, 12506502323, 81225979059, 13055422539, 81774899275]
theorem r4_21_14 : verifyR4 table 21 14 allowR4_21_14 = true := by decide +kernel

theorem join_2_50_19 : verifyOrbitJoin 2 0 18 50 19 allowR4_2_19 allowR5_2_50 = true := by decide +kernel
theorem refuted_2_50_19 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 2 0 18 50 19 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_2_50 r4_2_19 join_2_50_19 c

theorem join_3_46_18 : verifyOrbitJoin 3 0 18 46 18 allowR4_3_18 allowR5_3_46 = true := by decide +kernel
theorem refuted_3_46_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 3 0 18 46 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_3_46 r4_3_18 join_3_46_18 c

theorem join_3_46_20 : verifyOrbitJoin 3 0 18 46 20 allowR4_3_20 allowR5_3_46 = true := by decide +kernel
theorem refuted_3_46_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 3 0 18 46 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_3_46 r4_3_20 join_3_46_20 c

theorem join_3_47_12 : verifyOrbitJoin 3 0 18 47 12 allowR4_3_12 allowR5_3_47 = true := by decide +kernel
theorem refuted_3_47_12 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 3 0 18 47 12 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_3_47 r4_3_12 join_3_47_12 c

theorem join_3_47_15 : verifyOrbitJoin 3 0 18 47 15 allowR4_3_15 allowR5_3_47 = true := by decide +kernel
theorem refuted_3_47_15 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 3 0 18 47 15 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_3_47 r4_3_15 join_3_47_15 c

theorem join_3_53_12 : verifyOrbitJoin 3 0 18 53 12 allowR4_3_12 allowR5_3_53 = true := by decide +kernel
theorem refuted_3_53_12 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 3 0 18 53 12 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_3_53 r4_3_12 join_3_53_12 c

theorem join_3_53_15 : verifyOrbitJoin 3 0 18 53 15 allowR4_3_15 allowR5_3_53 = true := by decide +kernel
theorem refuted_3_53_15 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 3 0 18 53 15 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_3_53 r4_3_15 join_3_53_15 c

theorem join_4_48_11 : verifyOrbitJoin 4 0 18 48 11 allowR4_4_11 allowR5_4_48 = true := by decide +kernel
theorem refuted_4_48_11 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 4 0 18 48 11 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_4_48 r4_4_11 join_4_48_11 c

theorem join_4_48_16 : verifyOrbitJoin 4 0 18 48 16 allowR4_4_16 allowR5_4_48 = true := by decide +kernel
theorem refuted_4_48_16 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 4 0 18 48 16 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_4_48 r4_4_16 join_4_48_16 c

theorem join_4_52_11 : verifyOrbitJoin 4 0 18 52 11 allowR4_4_11 allowR5_4_52 = true := by decide +kernel
theorem refuted_4_52_11 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 4 0 18 52 11 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_4_52 r4_4_11 join_4_52_11 c

theorem join_4_52_16 : verifyOrbitJoin 4 0 18 52 16 allowR4_4_16 allowR5_4_52 = true := by decide +kernel
theorem refuted_4_52_16 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 4 0 18 52 16 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_4_52 r4_4_16 join_4_52_16 c

theorem join_6_48_11 : verifyOrbitJoin 6 0 18 48 11 allowR4_6_11 allowR5_6_48 = true := by decide +kernel
theorem refuted_6_48_11 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 6 0 18 48 11 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_6_48 r4_6_11 join_6_48_11 c

theorem join_6_48_16 : verifyOrbitJoin 6 0 18 48 16 allowR4_6_16 allowR5_6_48 = true := by decide +kernel
theorem refuted_6_48_16 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 6 0 18 48 16 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_6_48 r4_6_16 join_6_48_16 c

theorem join_6_52_11 : verifyOrbitJoin 6 0 18 52 11 allowR4_6_11 allowR5_6_52 = true := by decide +kernel
theorem refuted_6_52_11 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 6 0 18 52 11 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_6_52 r4_6_11 join_6_52_11 c

theorem join_6_52_16 : verifyOrbitJoin 6 0 18 52 16 allowR4_6_16 allowR5_6_52 = true := by decide +kernel
theorem refuted_6_52_16 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 6 0 18 52 16 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_6_52 r4_6_16 join_6_52_16 c

theorem join_7_46_18 : verifyOrbitJoin 7 0 18 46 18 allowR4_7_18 allowR5_7_46 = true := by decide +kernel
theorem refuted_7_46_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 7 0 18 46 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_7_46 r4_7_18 join_7_46_18 c

theorem join_7_46_20 : verifyOrbitJoin 7 0 18 46 20 allowR4_7_20 allowR5_7_46 = true := by decide +kernel
theorem refuted_7_46_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 7 0 18 46 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_7_46 r4_7_20 join_7_46_20 c

theorem join_7_47_12 : verifyOrbitJoin 7 0 18 47 12 allowR4_7_12 allowR5_7_47 = true := by decide +kernel
theorem refuted_7_47_12 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 7 0 18 47 12 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_7_47 r4_7_12 join_7_47_12 c

theorem join_7_47_15 : verifyOrbitJoin 7 0 18 47 15 allowR4_7_15 allowR5_7_47 = true := by decide +kernel
theorem refuted_7_47_15 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 7 0 18 47 15 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_7_47 r4_7_15 join_7_47_15 c

theorem join_7_53_12 : verifyOrbitJoin 7 0 18 53 12 allowR4_7_12 allowR5_7_53 = true := by decide +kernel
theorem refuted_7_53_12 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 7 0 18 53 12 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_7_53 r4_7_12 join_7_53_12 c

theorem join_7_53_15 : verifyOrbitJoin 7 0 18 53 15 allowR4_7_15 allowR5_7_53 = true := by decide +kernel
theorem refuted_7_53_15 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 7 0 18 53 15 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_7_53 r4_7_15 join_7_53_15 c

theorem join_8_50_19 : verifyOrbitJoin 8 0 18 50 19 allowR4_8_19 allowR5_8_50 = true := by decide +kernel
theorem refuted_8_50_19 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 8 0 18 50 19 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_8_50 r4_8_19 join_8_50_19 c

theorem join_11_20_13 : verifyOrbitJoin 11 0 18 20 13 allowR4_11_13 allowR5_11_20 = true := by decide +kernel
theorem refuted_11_20_13 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 11 0 18 20 13 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_11_20 r4_11_13 join_11_20_13 c

theorem join_11_20_14 : verifyOrbitJoin 11 0 18 20 14 allowR4_11_14 allowR5_11_20 = true := by decide +kernel
theorem refuted_11_20_14 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 11 0 18 20 14 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_11_20 r4_11_14 join_11_20_14 c

theorem join_11_26_12 : verifyOrbitJoin 11 0 18 26 12 allowR4_11_12 allowR5_11_26 = true := by decide +kernel
theorem refuted_11_26_12 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 11 0 18 26 12 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_11_26 r4_11_12 join_11_26_12 c

theorem join_11_26_15 : verifyOrbitJoin 11 0 18 26 15 allowR4_11_15 allowR5_11_26 = true := by decide +kernel
theorem refuted_11_26_15 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 11 0 18 26 15 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_11_26 r4_11_15 join_11_26_15 c

theorem join_11_32_12 : verifyOrbitJoin 11 0 18 32 12 allowR4_11_12 allowR5_11_32 = true := by decide +kernel
theorem refuted_11_32_12 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 11 0 18 32 12 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_11_32 r4_11_12 join_11_32_12 c

theorem join_11_32_15 : verifyOrbitJoin 11 0 18 32 15 allowR4_11_15 allowR5_11_32 = true := by decide +kernel
theorem refuted_11_32_15 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 11 0 18 32 15 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_11_32 r4_11_15 join_11_32_15 c

theorem join_11_33_13 : verifyOrbitJoin 11 0 18 33 13 allowR4_11_13 allowR5_11_33 = true := by decide +kernel
theorem refuted_11_33_13 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 11 0 18 33 13 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_11_33 r4_11_13 join_11_33_13 c

theorem join_11_33_14 : verifyOrbitJoin 11 0 18 33 14 allowR4_11_14 allowR5_11_33 = true := by decide +kernel
theorem refuted_11_33_14 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 11 0 18 33 14 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_11_33 r4_11_14 join_11_33_14 c

theorem join_11_48_4 : verifyOrbitJoin 11 0 18 48 4 allowR4_11_4 allowR5_11_48 = true := by decide +kernel
theorem refuted_11_48_4 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 11 0 18 48 4 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_11_48 r4_11_4 join_11_48_4 c

theorem join_11_48_6 : verifyOrbitJoin 11 0 18 48 6 allowR4_11_6 allowR5_11_48 = true := by decide +kernel
theorem refuted_11_48_6 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 11 0 18 48 6 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_11_48 r4_11_6 join_11_48_6 c

theorem join_11_52_4 : verifyOrbitJoin 11 0 18 52 4 allowR4_11_4 allowR5_11_52 = true := by decide +kernel
theorem refuted_11_52_4 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 11 0 18 52 4 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_11_52 r4_11_4 join_11_52_4 c

theorem join_11_52_6 : verifyOrbitJoin 11 0 18 52 6 allowR4_11_6 allowR5_11_52 = true := by decide +kernel
theorem refuted_11_52_6 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 11 0 18 52 6 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_11_52 r4_11_6 join_11_52_6 c

theorem join_12_14_19 : verifyOrbitJoin 12 0 18 14 19 allowR4_12_19 allowR5_12_14 = true := by decide +kernel
theorem refuted_12_14_19 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 12 0 18 14 19 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_12_14 r4_12_19 join_12_14_19 c

theorem join_12_18_19 : verifyOrbitJoin 12 0 18 18 19 allowR4_12_19 allowR5_12_18 = true := by decide +kernel
theorem refuted_12_18_19 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 12 0 18 18 19 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_12_18 r4_12_19 join_12_18_19 c

theorem join_12_26_11 : verifyOrbitJoin 12 0 18 26 11 allowR4_12_11 allowR5_12_26 = true := by decide +kernel
theorem refuted_12_26_11 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 12 0 18 26 11 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_12_26 r4_12_11 join_12_26_11 c

theorem join_12_26_16 : verifyOrbitJoin 12 0 18 26 16 allowR4_12_16 allowR5_12_26 = true := by decide +kernel
theorem refuted_12_26_16 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 12 0 18 26 16 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_12_26 r4_12_16 join_12_26_16 c

theorem join_12_29_19 : verifyOrbitJoin 12 0 18 29 19 allowR4_12_19 allowR5_12_29 = true := by decide +kernel
theorem refuted_12_29_19 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 12 0 18 29 19 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_12_29 r4_12_19 join_12_29_19 c

theorem join_12_32_11 : verifyOrbitJoin 12 0 18 32 11 allowR4_12_11 allowR5_12_32 = true := by decide +kernel
theorem refuted_12_32_11 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 12 0 18 32 11 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_12_32 r4_12_11 join_12_32_11 c

theorem join_12_32_16 : verifyOrbitJoin 12 0 18 32 16 allowR4_12_16 allowR5_12_32 = true := by decide +kernel
theorem refuted_12_32_16 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 12 0 18 32 16 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_12_32 r4_12_16 join_12_32_16 c

theorem join_12_38_19 : verifyOrbitJoin 12 0 18 38 19 allowR4_12_19 allowR5_12_38 = true := by decide +kernel
theorem refuted_12_38_19 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 12 0 18 38 19 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_12_38 r4_12_19 join_12_38_19 c

theorem join_12_47_3 : verifyOrbitJoin 12 0 18 47 3 allowR4_12_3 allowR5_12_47 = true := by decide +kernel
theorem refuted_12_47_3 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 12 0 18 47 3 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_12_47 r4_12_3 join_12_47_3 c

theorem join_12_47_7 : verifyOrbitJoin 12 0 18 47 7 allowR4_12_7 allowR5_12_47 = true := by decide +kernel
theorem refuted_12_47_7 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 12 0 18 47 7 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_12_47 r4_12_7 join_12_47_7 c

theorem join_12_53_3 : verifyOrbitJoin 12 0 18 53 3 allowR4_12_3 allowR5_12_53 = true := by decide +kernel
theorem refuted_12_53_3 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 12 0 18 53 3 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_12_53 r4_12_3 join_12_53_3 c

theorem join_12_53_7 : verifyOrbitJoin 12 0 18 53 7 allowR4_12_7 allowR5_12_53 = true := by decide +kernel
theorem refuted_12_53_7 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 12 0 18 53 7 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_12_53 r4_12_7 join_12_53_7 c

theorem join_13_11_21 : verifyOrbitJoin 13 0 18 11 21 allowR4_13_21 allowR5_13_11 = true := by decide +kernel
theorem refuted_13_11_21 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 0 18 11 21 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_11 r4_13_21 join_13_11_21 c

theorem join_13_20_11 : verifyOrbitJoin 13 0 18 20 11 allowR4_13_11 allowR5_13_20 = true := by decide +kernel
theorem refuted_13_20_11 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 0 18 20 11 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_20 r4_13_11 join_13_20_11 c

theorem join_13_20_16 : verifyOrbitJoin 13 0 18 20 16 allowR4_13_16 allowR5_13_20 = true := by decide +kernel
theorem refuted_13_20_16 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 0 18 20 16 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_20 r4_13_16 join_13_20_16 c

theorem join_13_33_11 : verifyOrbitJoin 13 0 18 33 11 allowR4_13_11 allowR5_13_33 = true := by decide +kernel
theorem refuted_13_33_11 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 0 18 33 11 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_33 r4_13_11 join_13_33_11 c

theorem join_13_33_16 : verifyOrbitJoin 13 0 18 33 16 allowR4_13_16 allowR5_13_33 = true := by decide +kernel
theorem refuted_13_33_16 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 0 18 33 16 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_33 r4_13_16 join_13_33_16 c

theorem join_13_39_21 : verifyOrbitJoin 13 0 18 39 21 allowR4_13_21 allowR5_13_39 = true := by decide +kernel
theorem refuted_13_39_21 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 0 18 39 21 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_39 r4_13_21 join_13_39_21 c

theorem join_14_11_21 : verifyOrbitJoin 14 0 18 11 21 allowR4_14_21 allowR5_14_11 = true := by decide +kernel
theorem refuted_14_11_21 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 0 18 11 21 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_11 r4_14_21 join_14_11_21 c

theorem join_14_20_11 : verifyOrbitJoin 14 0 18 20 11 allowR4_14_11 allowR5_14_20 = true := by decide +kernel
theorem refuted_14_20_11 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 0 18 20 11 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_20 r4_14_11 join_14_20_11 c

theorem join_14_20_16 : verifyOrbitJoin 14 0 18 20 16 allowR4_14_16 allowR5_14_20 = true := by decide +kernel
theorem refuted_14_20_16 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 0 18 20 16 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_20 r4_14_16 join_14_20_16 c

theorem join_14_33_11 : verifyOrbitJoin 14 0 18 33 11 allowR4_14_11 allowR5_14_33 = true := by decide +kernel
theorem refuted_14_33_11 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 0 18 33 11 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_33 r4_14_11 join_14_33_11 c

theorem join_14_33_16 : verifyOrbitJoin 14 0 18 33 16 allowR4_14_16 allowR5_14_33 = true := by decide +kernel
theorem refuted_14_33_16 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 0 18 33 16 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_33 r4_14_16 join_14_33_16 c

theorem join_14_39_21 : verifyOrbitJoin 14 0 18 39 21 allowR4_14_21 allowR5_14_39 = true := by decide +kernel
theorem refuted_14_39_21 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 0 18 39 21 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_39 r4_14_21 join_14_39_21 c

theorem join_15_14_19 : verifyOrbitJoin 15 0 18 14 19 allowR4_15_19 allowR5_15_14 = true := by decide +kernel
theorem refuted_15_14_19 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 0 18 14 19 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_14 r4_15_19 join_15_14_19 c

theorem join_15_18_19 : verifyOrbitJoin 15 0 18 18 19 allowR4_15_19 allowR5_15_18 = true := by decide +kernel
theorem refuted_15_18_19 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 0 18 18 19 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_18 r4_15_19 join_15_18_19 c

theorem join_15_26_11 : verifyOrbitJoin 15 0 18 26 11 allowR4_15_11 allowR5_15_26 = true := by decide +kernel
theorem refuted_15_26_11 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 0 18 26 11 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_26 r4_15_11 join_15_26_11 c

theorem join_15_26_16 : verifyOrbitJoin 15 0 18 26 16 allowR4_15_16 allowR5_15_26 = true := by decide +kernel
theorem refuted_15_26_16 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 0 18 26 16 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_26 r4_15_16 join_15_26_16 c

theorem join_15_29_19 : verifyOrbitJoin 15 0 18 29 19 allowR4_15_19 allowR5_15_29 = true := by decide +kernel
theorem refuted_15_29_19 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 0 18 29 19 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_29 r4_15_19 join_15_29_19 c

theorem join_15_32_11 : verifyOrbitJoin 15 0 18 32 11 allowR4_15_11 allowR5_15_32 = true := by decide +kernel
theorem refuted_15_32_11 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 0 18 32 11 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_32 r4_15_11 join_15_32_11 c

theorem join_15_32_16 : verifyOrbitJoin 15 0 18 32 16 allowR4_15_16 allowR5_15_32 = true := by decide +kernel
theorem refuted_15_32_16 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 0 18 32 16 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_32 r4_15_16 join_15_32_16 c

theorem join_15_38_19 : verifyOrbitJoin 15 0 18 38 19 allowR4_15_19 allowR5_15_38 = true := by decide +kernel
theorem refuted_15_38_19 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 0 18 38 19 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_38 r4_15_19 join_15_38_19 c

theorem join_15_47_3 : verifyOrbitJoin 15 0 18 47 3 allowR4_15_3 allowR5_15_47 = true := by decide +kernel
theorem refuted_15_47_3 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 0 18 47 3 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_47 r4_15_3 join_15_47_3 c

theorem join_15_47_7 : verifyOrbitJoin 15 0 18 47 7 allowR4_15_7 allowR5_15_47 = true := by decide +kernel
theorem refuted_15_47_7 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 0 18 47 7 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_47 r4_15_7 join_15_47_7 c

theorem join_15_53_3 : verifyOrbitJoin 15 0 18 53 3 allowR4_15_3 allowR5_15_53 = true := by decide +kernel
theorem refuted_15_53_3 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 0 18 53 3 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_53 r4_15_3 join_15_53_3 c

theorem join_15_53_7 : verifyOrbitJoin 15 0 18 53 7 allowR4_15_7 allowR5_15_53 = true := by decide +kernel
theorem refuted_15_53_7 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 0 18 53 7 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_53 r4_15_7 join_15_53_7 c

theorem join_16_20_13 : verifyOrbitJoin 16 0 18 20 13 allowR4_16_13 allowR5_16_20 = true := by decide +kernel
theorem refuted_16_20_13 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 16 0 18 20 13 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_16_20 r4_16_13 join_16_20_13 c

theorem join_16_20_14 : verifyOrbitJoin 16 0 18 20 14 allowR4_16_14 allowR5_16_20 = true := by decide +kernel
theorem refuted_16_20_14 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 16 0 18 20 14 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_16_20 r4_16_14 join_16_20_14 c

theorem join_16_26_12 : verifyOrbitJoin 16 0 18 26 12 allowR4_16_12 allowR5_16_26 = true := by decide +kernel
theorem refuted_16_26_12 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 16 0 18 26 12 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_16_26 r4_16_12 join_16_26_12 c

theorem join_16_26_15 : verifyOrbitJoin 16 0 18 26 15 allowR4_16_15 allowR5_16_26 = true := by decide +kernel
theorem refuted_16_26_15 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 16 0 18 26 15 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_16_26 r4_16_15 join_16_26_15 c

theorem join_16_32_12 : verifyOrbitJoin 16 0 18 32 12 allowR4_16_12 allowR5_16_32 = true := by decide +kernel
theorem refuted_16_32_12 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 16 0 18 32 12 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_16_32 r4_16_12 join_16_32_12 c

theorem join_16_32_15 : verifyOrbitJoin 16 0 18 32 15 allowR4_16_15 allowR5_16_32 = true := by decide +kernel
theorem refuted_16_32_15 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 16 0 18 32 15 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_16_32 r4_16_15 join_16_32_15 c

theorem join_16_33_13 : verifyOrbitJoin 16 0 18 33 13 allowR4_16_13 allowR5_16_33 = true := by decide +kernel
theorem refuted_16_33_13 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 16 0 18 33 13 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_16_33 r4_16_13 join_16_33_13 c

theorem join_16_33_14 : verifyOrbitJoin 16 0 18 33 14 allowR4_16_14 allowR5_16_33 = true := by decide +kernel
theorem refuted_16_33_14 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 16 0 18 33 14 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_16_33 r4_16_14 join_16_33_14 c

theorem join_16_48_4 : verifyOrbitJoin 16 0 18 48 4 allowR4_16_4 allowR5_16_48 = true := by decide +kernel
theorem refuted_16_48_4 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 16 0 18 48 4 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_16_48 r4_16_4 join_16_48_4 c

theorem join_16_48_6 : verifyOrbitJoin 16 0 18 48 6 allowR4_16_6 allowR5_16_48 = true := by decide +kernel
theorem refuted_16_48_6 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 16 0 18 48 6 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_16_48 r4_16_6 join_16_48_6 c

theorem join_16_52_4 : verifyOrbitJoin 16 0 18 52 4 allowR4_16_4 allowR5_16_52 = true := by decide +kernel
theorem refuted_16_52_4 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 16 0 18 52 4 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_16_52 r4_16_4 join_16_52_4 c

theorem join_16_52_6 : verifyOrbitJoin 16 0 18 52 6 allowR4_16_6 allowR5_16_52 = true := by decide +kernel
theorem refuted_16_52_6 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 16 0 18 52 6 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_16_52 r4_16_6 join_16_52_6 c

theorem join_18_46_3 : verifyOrbitJoin 18 0 18 46 3 allowR4_18_3 allowR5_18_46 = true := by decide +kernel
theorem refuted_18_46_3 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 18 0 18 46 3 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_18_46 r4_18_3 join_18_46_3 c

theorem join_18_46_7 : verifyOrbitJoin 18 0 18 46 7 allowR4_18_7 allowR5_18_46 = true := by decide +kernel
theorem refuted_18_46_7 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 18 0 18 46 7 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_18_46 r4_18_7 join_18_46_7 c

theorem join_19_14_12 : verifyOrbitJoin 19 0 18 14 12 allowR4_19_12 allowR5_19_14 = true := by decide +kernel
theorem refuted_19_14_12 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 19 0 18 14 12 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_19_14 r4_19_12 join_19_14_12 c

theorem join_19_14_15 : verifyOrbitJoin 19 0 18 14 15 allowR4_19_15 allowR5_19_14 = true := by decide +kernel
theorem refuted_19_14_15 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 19 0 18 14 15 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_19_14 r4_19_15 join_19_14_15 c

theorem join_19_18_12 : verifyOrbitJoin 19 0 18 18 12 allowR4_19_12 allowR5_19_18 = true := by decide +kernel
theorem refuted_19_18_12 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 19 0 18 18 12 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_19_18 r4_19_12 join_19_18_12 c

theorem join_19_18_15 : verifyOrbitJoin 19 0 18 18 15 allowR4_19_15 allowR5_19_18 = true := by decide +kernel
theorem refuted_19_18_15 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 19 0 18 18 15 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_19_18 r4_19_15 join_19_18_15 c

theorem join_19_29_12 : verifyOrbitJoin 19 0 18 29 12 allowR4_19_12 allowR5_19_29 = true := by decide +kernel
theorem refuted_19_29_12 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 19 0 18 29 12 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_19_29 r4_19_12 join_19_29_12 c

theorem join_19_29_15 : verifyOrbitJoin 19 0 18 29 15 allowR4_19_15 allowR5_19_29 = true := by decide +kernel
theorem refuted_19_29_15 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 19 0 18 29 15 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_19_29 r4_19_15 join_19_29_15 c

theorem join_19_38_12 : verifyOrbitJoin 19 0 18 38 12 allowR4_19_12 allowR5_19_38 = true := by decide +kernel
theorem refuted_19_38_12 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 19 0 18 38 12 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_19_38 r4_19_12 join_19_38_12 c

theorem join_19_38_15 : verifyOrbitJoin 19 0 18 38 15 allowR4_19_15 allowR5_19_38 = true := by decide +kernel
theorem refuted_19_38_15 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 19 0 18 38 15 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_19_38 r4_19_15 join_19_38_15 c

theorem join_19_50_2 : verifyOrbitJoin 19 0 18 50 2 allowR4_19_2 allowR5_19_50 = true := by decide +kernel
theorem refuted_19_50_2 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 19 0 18 50 2 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_19_50 r4_19_2 join_19_50_2 c

theorem join_19_50_8 : verifyOrbitJoin 19 0 18 50 8 allowR4_19_8 allowR5_19_50 = true := by decide +kernel
theorem refuted_19_50_8 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 19 0 18 50 8 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_19_50 r4_19_8 join_19_50_8 c

theorem join_20_46_7 : verifyOrbitJoin 20 0 18 46 7 allowR4_20_7 allowR5_20_46 = true := by decide +kernel
theorem refuted_20_46_7 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 20 0 18 46 7 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_20_46 r4_20_7 join_20_46_7 c

theorem join_21_11_13 : verifyOrbitJoin 21 0 18 11 13 allowR4_21_13 allowR5_21_11 = true := by decide +kernel
theorem refuted_21_11_13 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 21 0 18 11 13 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_21_11 r4_21_13 join_21_11_13 c

theorem join_21_11_14 : verifyOrbitJoin 21 0 18 11 14 allowR4_21_14 allowR5_21_11 = true := by decide +kernel
theorem refuted_21_11_14 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 21 0 18 11 14 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_21_11 r4_21_14 join_21_11_14 c

theorem join_21_39_13 : verifyOrbitJoin 21 0 18 39 13 allowR4_21_13 allowR5_21_39 = true := by decide +kernel
theorem refuted_21_39_13 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 21 0 18 39 13 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_21_39 r4_21_13 join_21_39_13 c

theorem join_21_39_14 : verifyOrbitJoin 21 0 18 39 14 allowR4_21_14 allowR5_21_39 = true := by decide +kernel
theorem refuted_21_39_14 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 21 0 18 39 14 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_21_39 r4_21_14 join_21_39_14 c

def orbitsTree : BTree (Nat × Nat × Nat) :=
  (BTree.branch (BTree.branch (BTree.branch (BTree.branch (BTree.branch (BTree.branch (BTree.leaf (2, 50, 19)) (BTree.branch (BTree.leaf (3, 46, 18)) (BTree.leaf (3, 46, 20)))) (BTree.branch (BTree.leaf (3, 47, 12)) (BTree.branch (BTree.leaf (3, 47, 15)) (BTree.leaf (3, 53, 12))))) (BTree.branch (BTree.branch (BTree.leaf (3, 53, 15)) (BTree.branch (BTree.leaf (4, 48, 11)) (BTree.leaf (4, 48, 16)))) (BTree.branch (BTree.leaf (4, 52, 11)) (BTree.branch (BTree.leaf (4, 52, 16)) (BTree.leaf (6, 48, 11)))))) (BTree.branch (BTree.branch (BTree.branch (BTree.leaf (6, 48, 16)) (BTree.branch (BTree.leaf (6, 52, 11)) (BTree.leaf (6, 52, 16)))) (BTree.branch (BTree.leaf (7, 46, 18)) (BTree.branch (BTree.leaf (7, 46, 20)) (BTree.leaf (7, 47, 12))))) (BTree.branch (BTree.branch (BTree.leaf (7, 47, 15)) (BTree.branch (BTree.leaf (7, 53, 12)) (BTree.leaf (7, 53, 15)))) (BTree.branch (BTree.leaf (8, 50, 19)) (BTree.branch (BTree.leaf (11, 20, 13)) (BTree.leaf (11, 20, 14))))))) (BTree.branch (BTree.branch (BTree.branch (BTree.branch (BTree.leaf (11, 26, 12)) (BTree.branch (BTree.leaf (11, 26, 15)) (BTree.leaf (11, 32, 12)))) (BTree.branch (BTree.leaf (11, 32, 15)) (BTree.branch (BTree.leaf (11, 33, 13)) (BTree.leaf (11, 33, 14))))) (BTree.branch (BTree.branch (BTree.leaf (11, 48, 4)) (BTree.branch (BTree.leaf (11, 48, 6)) (BTree.leaf (11, 52, 4)))) (BTree.branch (BTree.leaf (11, 52, 6)) (BTree.branch (BTree.leaf (12, 14, 19)) (BTree.leaf (12, 18, 19)))))) (BTree.branch (BTree.branch (BTree.branch (BTree.leaf (12, 26, 11)) (BTree.branch (BTree.leaf (12, 26, 16)) (BTree.leaf (12, 29, 19)))) (BTree.branch (BTree.leaf (12, 32, 11)) (BTree.branch (BTree.leaf (12, 32, 16)) (BTree.leaf (12, 38, 19))))) (BTree.branch (BTree.branch (BTree.leaf (12, 47, 3)) (BTree.branch (BTree.leaf (12, 47, 7)) (BTree.leaf (12, 53, 3)))) (BTree.branch (BTree.branch (BTree.leaf (12, 53, 7)) (BTree.leaf (13, 11, 21))) (BTree.branch (BTree.leaf (13, 20, 11)) (BTree.leaf (13, 20, 16)))))))) (BTree.branch (BTree.branch (BTree.branch (BTree.branch (BTree.branch (BTree.leaf (13, 33, 11)) (BTree.branch (BTree.leaf (13, 33, 16)) (BTree.leaf (13, 39, 21)))) (BTree.branch (BTree.leaf (14, 11, 21)) (BTree.branch (BTree.leaf (14, 20, 11)) (BTree.leaf (14, 20, 16))))) (BTree.branch (BTree.branch (BTree.leaf (14, 33, 11)) (BTree.branch (BTree.leaf (14, 33, 16)) (BTree.leaf (14, 39, 21)))) (BTree.branch (BTree.leaf (15, 14, 19)) (BTree.branch (BTree.leaf (15, 18, 19)) (BTree.leaf (15, 26, 11)))))) (BTree.branch (BTree.branch (BTree.branch (BTree.leaf (15, 26, 16)) (BTree.branch (BTree.leaf (15, 29, 19)) (BTree.leaf (15, 32, 11)))) (BTree.branch (BTree.leaf (15, 32, 16)) (BTree.branch (BTree.leaf (15, 38, 19)) (BTree.leaf (15, 47, 3))))) (BTree.branch (BTree.branch (BTree.leaf (15, 47, 7)) (BTree.branch (BTree.leaf (15, 53, 3)) (BTree.leaf (15, 53, 7)))) (BTree.branch (BTree.branch (BTree.leaf (16, 20, 13)) (BTree.leaf (16, 20, 14))) (BTree.branch (BTree.leaf (16, 26, 12)) (BTree.leaf (16, 26, 15))))))) (BTree.branch (BTree.branch (BTree.branch (BTree.branch (BTree.leaf (16, 32, 12)) (BTree.branch (BTree.leaf (16, 32, 15)) (BTree.leaf (16, 33, 13)))) (BTree.branch (BTree.leaf (16, 33, 14)) (BTree.branch (BTree.leaf (16, 48, 4)) (BTree.leaf (16, 48, 6))))) (BTree.branch (BTree.branch (BTree.leaf (16, 52, 4)) (BTree.branch (BTree.leaf (16, 52, 6)) (BTree.leaf (18, 46, 3)))) (BTree.branch (BTree.leaf (18, 46, 7)) (BTree.branch (BTree.leaf (19, 14, 12)) (BTree.leaf (19, 14, 15)))))) (BTree.branch (BTree.branch (BTree.branch (BTree.leaf (19, 18, 12)) (BTree.branch (BTree.leaf (19, 18, 15)) (BTree.leaf (19, 29, 12)))) (BTree.branch (BTree.leaf (19, 29, 15)) (BTree.branch (BTree.leaf (19, 38, 12)) (BTree.leaf (19, 38, 15))))) (BTree.branch (BTree.branch (BTree.leaf (19, 50, 2)) (BTree.branch (BTree.leaf (19, 50, 8)) (BTree.leaf (20, 46, 7)))) (BTree.branch (BTree.branch (BTree.leaf (21, 11, 13)) (BTree.leaf (21, 11, 14))) (BTree.branch (BTree.leaf (21, 39, 13)) (BTree.leaf (21, 39, 14)))))))))

/-- Refutes every canonical Row-`3` orbit assigned to column pair `(0, 18)`. -/
theorem pair_refuted {i0 j3 i4 : Nat}
    (hm : orbitsTree.Mem (i0, j3, i4))
    (c : OrbitCompletion) : ¬ ValidOrbitCompletion i0 0 18 j3 i4 c :=
  (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_2_50_19 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_3_46_18 c) (fun h => by cases h; exact refuted_3_46_20 c))) (fun h => Or.elim h (fun h => by cases h; exact refuted_3_47_12 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_3_47_15 c) (fun h => by cases h; exact refuted_3_53_12 c)))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_3_53_15 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_4_48_11 c) (fun h => by cases h; exact refuted_4_48_16 c))) (fun h => Or.elim h (fun h => by cases h; exact refuted_4_52_11 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_4_52_16 c) (fun h => by cases h; exact refuted_6_48_11 c))))) (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_6_48_16 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_6_52_11 c) (fun h => by cases h; exact refuted_6_52_16 c))) (fun h => Or.elim h (fun h => by cases h; exact refuted_7_46_18 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_7_46_20 c) (fun h => by cases h; exact refuted_7_47_12 c)))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_7_47_15 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_7_53_12 c) (fun h => by cases h; exact refuted_7_53_15 c))) (fun h => Or.elim h (fun h => by cases h; exact refuted_8_50_19 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_11_20_13 c) (fun h => by cases h; exact refuted_11_20_14 c)))))) (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_11_26_12 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_11_26_15 c) (fun h => by cases h; exact refuted_11_32_12 c))) (fun h => Or.elim h (fun h => by cases h; exact refuted_11_32_15 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_11_33_13 c) (fun h => by cases h; exact refuted_11_33_14 c)))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_11_48_4 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_11_48_6 c) (fun h => by cases h; exact refuted_11_52_4 c))) (fun h => Or.elim h (fun h => by cases h; exact refuted_11_52_6 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_12_14_19 c) (fun h => by cases h; exact refuted_12_18_19 c))))) (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_12_26_11 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_12_26_16 c) (fun h => by cases h; exact refuted_12_29_19 c))) (fun h => Or.elim h (fun h => by cases h; exact refuted_12_32_11 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_12_32_16 c) (fun h => by cases h; exact refuted_12_38_19 c)))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_12_47_3 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_12_47_7 c) (fun h => by cases h; exact refuted_12_53_3 c))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_12_53_7 c) (fun h => by cases h; exact refuted_13_11_21 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_13_20_11 c) (fun h => by cases h; exact refuted_13_20_16 c))))))) (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_13_33_11 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_13_33_16 c) (fun h => by cases h; exact refuted_13_39_21 c))) (fun h => Or.elim h (fun h => by cases h; exact refuted_14_11_21 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_14_20_11 c) (fun h => by cases h; exact refuted_14_20_16 c)))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_14_33_11 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_14_33_16 c) (fun h => by cases h; exact refuted_14_39_21 c))) (fun h => Or.elim h (fun h => by cases h; exact refuted_15_14_19 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_15_18_19 c) (fun h => by cases h; exact refuted_15_26_11 c))))) (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_15_26_16 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_15_29_19 c) (fun h => by cases h; exact refuted_15_32_11 c))) (fun h => Or.elim h (fun h => by cases h; exact refuted_15_32_16 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_15_38_19 c) (fun h => by cases h; exact refuted_15_47_3 c)))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_15_47_7 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_15_53_3 c) (fun h => by cases h; exact refuted_15_53_7 c))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_16_20_13 c) (fun h => by cases h; exact refuted_16_20_14 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_16_26_12 c) (fun h => by cases h; exact refuted_16_26_15 c)))))) (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_16_32_12 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_16_32_15 c) (fun h => by cases h; exact refuted_16_33_13 c))) (fun h => Or.elim h (fun h => by cases h; exact refuted_16_33_14 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_16_48_4 c) (fun h => by cases h; exact refuted_16_48_6 c)))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_16_52_4 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_16_52_6 c) (fun h => by cases h; exact refuted_18_46_3 c))) (fun h => Or.elim h (fun h => by cases h; exact refuted_18_46_7 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_19_14_12 c) (fun h => by cases h; exact refuted_19_14_15 c))))) (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_19_18_12 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_19_18_15 c) (fun h => by cases h; exact refuted_19_29_12 c))) (fun h => Or.elim h (fun h => by cases h; exact refuted_19_29_15 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_19_38_12 c) (fun h => by cases h; exact refuted_19_38_15 c)))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_19_50_2 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_19_50_8 c) (fun h => by cases h; exact refuted_20_46_7 c))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_21_11_13 c) (fun h => by cases h; exact refuted_21_11_14 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_21_39_13 c) (fun h => by cases h; exact refuted_21_39_14 c)))))))) hm

end TruthMines.SymmetricDesign81163.KernelEngine.Pair0_18
