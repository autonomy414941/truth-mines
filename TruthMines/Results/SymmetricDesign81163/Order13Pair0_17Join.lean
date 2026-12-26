/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.SymmetricDesign81163.Order13Pair0_17Table

@[expose] public section

set_option autoImplicit false

/-!
# Pure-Kernel Row-`4` and Orbit Join Refutations for Pair `(0, 17)`

Row-`4` candidate certificates and joint orbit refutations for `(p₁, p₂) = (0, 17)`.
-/

namespace TruthMines.SymmetricDesign81163.KernelEngine.Pair0_17

open TruthMines.SymmetricDesign81163.KernelEngine

def allowR4_6_21 : List Nat := [95100476536, 138050149496, 17752524019, 69292131571, 44206013142, 87390559786, 87391346270, 181866423535, 36384098002, 53563967186, 27932090564, 62291828932, 39666945044, 56846814228, 91156253229]
theorem r4_6_21 : verifyR4 table 6 21 allowR4_6_21 = true := by decide +kernel

def allowR4_11_21 : List Nat := [96513639991, 139463312951, 10624574128, 79344050864, 105237845055, 131007648831, 36519415491, 53699284675, 2468479215, 28893113924, 63252852292, 5284182772, 32079222991, 66438961359]
theorem r4_11_21 : verifyR4 table 11 21 allowR4_11_21 = true := by decide +kernel

def allowR4_14_3 : List Nat := [36041992216, 53221861400, 18838827047, 70378434599, 36140870687, 53320739871, 27932836111, 62292574479, 90741482585, 5307200748]
theorem r4_14_3 : verifyR4 table 14 3 allowR4_14_3 = true := by decide +kernel

def allowR4_14_7 : List Nat := [18826789950, 70366397502, 156779496503, 173959365687, 156778448953, 173958318137, 40010124414, 57189993598]
theorem r4_14_7 : verifyR4 table 14 7 allowR4_14_7 = true := by decide +kernel

def allowR4_14_12 : List Nat := [103364040404, 129133844180, 43924976911, 44317354740, 104836491899, 130606295675, 27799956647, 62159695015, 114663748615, 123253683207, 38958917228, 56138786412, 159928119301, 177107988485, 108325335586, 134095139362, 91154929760, 108324549744, 134094353520]
theorem r4_14_12 : verifyR4 table 14 12 allowR4_14_12 = true := by decide +kernel

def allowR4_14_15 : List Nat := [104069186653, 129838990429, 156169763338, 173349632522, 27299766821, 61659505189, 156792625718, 173972494902, 2467167978, 158537710710, 175717579894, 47281677348, 47279091236, 12921197630, 81640674366, 13899219536, 82618696272, 39740097732, 56919966916, 6186732273]
theorem r4_14_15 : verifyR4 table 14 15 allowR4_14_15 = true := by decide +kernel

def allowR4_14_21 : List Nat := [95099685394, 138049358354, 155327264285, 172507133469, 104167242503, 129937046279, 87391341101, 156776632895, 173956502079, 37493287437, 54673156621, 37494073976, 54673943160, 185624264433, 6199581933]
theorem r4_14_21 : verifyR4 table 14 21 allowR4_14_21 = true := by decide +kernel

def allowR4_15_13 : List Nat := [9035707661, 77755184397, 104168551663, 129938355439, 156524445710, 173704314894, 27697486864, 62057225232, 44999247455, 19646473324, 71186080876, 182939909848, 12530079276, 81249556012, 40804944528, 57984813712, 6465381019]
theorem r4_15_13 : verifyR4 table 15 13 allowR4_15_13 = true := by decide +kernel

def allowR4_15_14 : List Nat := [146908741648, 95445401843, 138395074803, 44304815833, 18816794320, 70356401872, 37095583256, 54275452440, 157304585946, 174484455130, 21122605675, 72662213227, 47415947386, 116100303510, 124690238102, 98920687799, 141870360759, 159050454748, 176230323932, 159049678556, 176229547740, 159745408525, 176925277709, 30918449679, 65278188047, 185672263172]
theorem r4_15_14 : verifyR4 table 15 14 allowR4_15_14 = true := by decide +kernel

def allowR4_15_21 : List Nat := [34547298031, 51727167215]
theorem r4_15_21 : verifyR4 table 15 21 allowR4_15_21 = true := by decide +kernel

def allowR4_21_12 : List Nat := [156524967037, 173704836221, 114663750153, 123253684745, 38689168406, 55869037590, 38691015802, 55870884986]
theorem r4_21_12 : verifyR4 table 21 12 allowR4_21_12 = true := by decide +kernel

def allowR4_21_13 : List Nat := [146322856128, 112619504355, 121209438947, 164843831414, 19094700614, 70634308166, 113559330433, 122149265025, 113705625211, 122295559803, 114109584917, 122699519509, 19632353859, 71171961411, 2732988631, 183490673681, 89410099737, 116100294799, 124690229391, 116795771929, 125385706521, 48330837650]
theorem r4_21_13 : verifyR4 table 21 13 allowR4_21_13 = true := by decide +kernel

def allowR4_21_14 : List Nat := [111962330854, 120552265446, 146981863602, 44318188754, 182425574007, 114097514108, 122687448700, 114355997397, 122945931989, 114771765773, 123361700365, 115585717268, 124175651860, 21108486210, 72648093762, 90208606332, 4473608858, 168185665042, 22315663429, 73855270981, 116780293248, 125370227840]
theorem r4_21_14 : verifyR4 table 21 14 allowR4_21_14 = true := by decide +kernel

def allowR4_21_15 : List Nat := [114673186825, 123263121417, 37885175310, 55065044494, 37883614847, 55063484031, 158522761752, 175702630936]
theorem r4_21_15 : verifyR4 table 21 15 allowR4_21_15 = true := by decide +kernel

theorem join_6_42_21 : verifyOrbitJoin 6 0 17 42 21 allowR4_6_21 allowR5_6_42 = true := by decide +kernel
theorem refuted_6_42_21 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 6 0 17 42 21 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_6_42 r4_6_21 join_6_42_21 c

theorem join_6_45_21 : verifyOrbitJoin 6 0 17 45 21 allowR4_6_21 allowR5_6_45 = true := by decide +kernel
theorem refuted_6_45_21 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 6 0 17 45 21 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_6_45 r4_6_21 join_6_45_21 c

theorem join_11_25_21 : verifyOrbitJoin 11 0 17 25 21 allowR4_11_21 allowR5_11_25 = true := by decide +kernel
theorem refuted_11_25_21 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 11 0 17 25 21 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_11_25 r4_11_21 join_11_25_21 c

theorem join_11_35_21 : verifyOrbitJoin 11 0 17 35 21 allowR4_11_21 allowR5_11_35 = true := by decide +kernel
theorem refuted_11_35_21 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 11 0 17 35 21 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_11_35 r4_11_21 join_11_35_21 c

theorem join_14_14_21 : verifyOrbitJoin 14 0 17 14 21 allowR4_14_21 allowR5_14_14 = true := by decide +kernel
theorem refuted_14_14_21 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 0 17 14 21 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_14 r4_14_21 join_14_14_21 c

theorem join_14_18_21 : verifyOrbitJoin 14 0 17 18 21 allowR4_14_21 allowR5_14_18 = true := by decide +kernel
theorem refuted_14_18_21 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 0 17 18 21 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_18 r4_14_21 join_14_18_21 c

theorem join_14_21_12 : verifyOrbitJoin 14 0 17 21 12 allowR4_14_12 allowR5_14_21 = true := by decide +kernel
theorem refuted_14_21_12 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 0 17 21 12 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_21 r4_14_12 join_14_21_12 c

theorem join_14_21_15 : verifyOrbitJoin 14 0 17 21 15 allowR4_14_15 allowR5_14_21 = true := by decide +kernel
theorem refuted_14_21_15 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 0 17 21 15 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_21 r4_14_15 join_14_21_15 c

theorem join_14_28_12 : verifyOrbitJoin 14 0 17 28 12 allowR4_14_12 allowR5_14_28 = true := by decide +kernel
theorem refuted_14_28_12 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 0 17 28 12 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_28 r4_14_12 join_14_28_12 c

theorem join_14_28_15 : verifyOrbitJoin 14 0 17 28 15 allowR4_14_15 allowR5_14_28 = true := by decide +kernel
theorem refuted_14_28_15 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 0 17 28 15 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_28 r4_14_15 join_14_28_15 c

theorem join_14_29_21 : verifyOrbitJoin 14 0 17 29 21 allowR4_14_21 allowR5_14_29 = true := by decide +kernel
theorem refuted_14_29_21 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 0 17 29 21 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_29 r4_14_21 join_14_29_21 c

theorem join_14_38_21 : verifyOrbitJoin 14 0 17 38 21 allowR4_14_21 allowR5_14_38 = true := by decide +kernel
theorem refuted_14_38_21 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 0 17 38 21 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_38 r4_14_21 join_14_38_21 c

theorem join_14_48_3 : verifyOrbitJoin 14 0 17 48 3 allowR4_14_3 allowR5_14_48 = true := by decide +kernel
theorem refuted_14_48_3 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 0 17 48 3 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_48 r4_14_3 join_14_48_3 c

theorem join_14_48_7 : verifyOrbitJoin 14 0 17 48 7 allowR4_14_7 allowR5_14_48 = true := by decide +kernel
theorem refuted_14_48_7 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 0 17 48 7 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_48 r4_14_7 join_14_48_7 c

theorem join_14_52_3 : verifyOrbitJoin 14 0 17 52 3 allowR4_14_3 allowR5_14_52 = true := by decide +kernel
theorem refuted_14_52_3 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 0 17 52 3 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_52 r4_14_3 join_14_52_3 c

theorem join_14_52_7 : verifyOrbitJoin 14 0 17 52 7 allowR4_14_7 allowR5_14_52 = true := by decide +kernel
theorem refuted_14_52_7 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 0 17 52 7 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_52 r4_14_7 join_14_52_7 c

theorem join_15_13_21 : verifyOrbitJoin 15 0 17 13 21 allowR4_15_21 allowR5_15_13 = true := by decide +kernel
theorem refuted_15_13_21 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 0 17 13 21 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_13 r4_15_21 join_15_13_21 c

theorem join_15_21_13 : verifyOrbitJoin 15 0 17 21 13 allowR4_15_13 allowR5_15_21 = true := by decide +kernel
theorem refuted_15_21_13 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 0 17 21 13 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_21 r4_15_13 join_15_21_13 c

theorem join_15_21_14 : verifyOrbitJoin 15 0 17 21 14 allowR4_15_14 allowR5_15_21 = true := by decide +kernel
theorem refuted_15_21_14 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 0 17 21 14 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_21 r4_15_14 join_15_21_14 c

theorem join_15_28_13 : verifyOrbitJoin 15 0 17 28 13 allowR4_15_13 allowR5_15_28 = true := by decide +kernel
theorem refuted_15_28_13 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 0 17 28 13 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_28 r4_15_13 join_15_28_13 c

theorem join_15_28_14 : verifyOrbitJoin 15 0 17 28 14 allowR4_15_14 allowR5_15_28 = true := by decide +kernel
theorem refuted_15_28_14 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 0 17 28 14 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_28 r4_15_14 join_15_28_14 c

theorem join_15_34_21 : verifyOrbitJoin 15 0 17 34 21 allowR4_15_21 allowR5_15_34 = true := by decide +kernel
theorem refuted_15_34_21 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 0 17 34 21 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_34 r4_15_21 join_15_34_21 c

theorem join_21_29_13 : verifyOrbitJoin 21 0 17 29 13 allowR4_21_13 allowR5_21_29 = true := by decide +kernel
theorem refuted_21_29_13 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 21 0 17 29 13 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_21_29 r4_21_13 join_21_29_13 c

theorem join_21_29_14 : verifyOrbitJoin 21 0 17 29 14 allowR4_21_14 allowR5_21_29 = true := by decide +kernel
theorem refuted_21_29_14 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 21 0 17 29 14 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_21_29 r4_21_14 join_21_29_14 c

theorem join_21_34_12 : verifyOrbitJoin 21 0 17 34 12 allowR4_21_12 allowR5_21_34 = true := by decide +kernel
theorem refuted_21_34_12 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 21 0 17 34 12 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_21_34 r4_21_12 join_21_34_12 c

theorem join_21_34_15 : verifyOrbitJoin 21 0 17 34 15 allowR4_21_15 allowR5_21_34 = true := by decide +kernel
theorem refuted_21_34_15 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 21 0 17 34 15 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_21_34 r4_21_15 join_21_34_15 c

theorem join_21_38_13 : verifyOrbitJoin 21 0 17 38 13 allowR4_21_13 allowR5_21_38 = true := by decide +kernel
theorem refuted_21_38_13 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 21 0 17 38 13 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_21_38 r4_21_13 join_21_38_13 c

theorem join_21_38_14 : verifyOrbitJoin 21 0 17 38 14 allowR4_21_14 allowR5_21_38 = true := by decide +kernel
theorem refuted_21_38_14 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 21 0 17 38 14 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_21_38 r4_21_14 join_21_38_14 c

def orbitsTree : BTree (Nat × Nat × Nat) :=
  (BTree.branch (BTree.branch (BTree.branch (BTree.branch (BTree.leaf (6, 42, 21)) (BTree.branch (BTree.leaf (6, 45, 21)) (BTree.leaf (11, 25, 21)))) (BTree.branch (BTree.branch (BTree.leaf (11, 35, 21)) (BTree.leaf (14, 14, 21))) (BTree.branch (BTree.leaf (14, 18, 21)) (BTree.leaf (14, 21, 12))))) (BTree.branch (BTree.branch (BTree.leaf (14, 21, 15)) (BTree.branch (BTree.leaf (14, 28, 12)) (BTree.leaf (14, 28, 15)))) (BTree.branch (BTree.branch (BTree.leaf (14, 29, 21)) (BTree.leaf (14, 38, 21))) (BTree.branch (BTree.leaf (14, 48, 3)) (BTree.leaf (14, 48, 7)))))) (BTree.branch (BTree.branch (BTree.branch (BTree.leaf (14, 52, 3)) (BTree.branch (BTree.leaf (14, 52, 7)) (BTree.leaf (15, 13, 21)))) (BTree.branch (BTree.branch (BTree.leaf (15, 21, 13)) (BTree.leaf (15, 21, 14))) (BTree.branch (BTree.leaf (15, 28, 13)) (BTree.leaf (15, 28, 14))))) (BTree.branch (BTree.branch (BTree.leaf (15, 34, 21)) (BTree.branch (BTree.leaf (21, 29, 13)) (BTree.leaf (21, 29, 14)))) (BTree.branch (BTree.branch (BTree.leaf (21, 34, 12)) (BTree.leaf (21, 34, 15))) (BTree.branch (BTree.leaf (21, 38, 13)) (BTree.leaf (21, 38, 14)))))))

/-- Refutes every canonical Row-`3` orbit assigned to column pair `(0, 17)`. -/
theorem pair_refuted {i0 j3 i4 : Nat}
    (hm : orbitsTree.Mem (i0, j3, i4))
    (c : OrbitCompletion) : ¬ ValidOrbitCompletion i0 0 17 j3 i4 c :=
  (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_6_42_21 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_6_45_21 c) (fun h => by cases h; exact refuted_11_25_21 c))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_11_35_21 c) (fun h => by cases h; exact refuted_14_14_21 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_14_18_21 c) (fun h => by cases h; exact refuted_14_21_12 c)))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_14_21_15 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_14_28_12 c) (fun h => by cases h; exact refuted_14_28_15 c))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_14_29_21 c) (fun h => by cases h; exact refuted_14_38_21 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_14_48_3 c) (fun h => by cases h; exact refuted_14_48_7 c))))) (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_14_52_3 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_14_52_7 c) (fun h => by cases h; exact refuted_15_13_21 c))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_15_21_13 c) (fun h => by cases h; exact refuted_15_21_14 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_15_28_13 c) (fun h => by cases h; exact refuted_15_28_14 c)))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_15_34_21 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_21_29_13 c) (fun h => by cases h; exact refuted_21_29_14 c))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_21_34_12 c) (fun h => by cases h; exact refuted_21_34_15 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_21_38_13 c) (fun h => by cases h; exact refuted_21_38_14 c)))))) hm

end TruthMines.SymmetricDesign81163.KernelEngine.Pair0_17
