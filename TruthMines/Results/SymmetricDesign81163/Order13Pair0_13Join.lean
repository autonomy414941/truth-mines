/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.SymmetricDesign81163.Order13Pair0_13Table

@[expose] public section

set_option autoImplicit false

/-!
# Pure-Kernel Row-`4` and Orbit Join Refutations for Pair `(0, 13)`

Row-`4` candidate certificates and joint orbit refutations for `(p₁, p₂) = (0, 13)`.
-/

namespace TruthMines.SymmetricDesign81163.KernelEngine.Pair0_13

open TruthMines.SymmetricDesign81163.KernelEngine

def allowR4_3_17 : List Nat := [94774104737, 137723777697, 94899934387, 137849607347, 94905384675, 137855057635, 95302571712, 138252244672, 35495737032, 52675606216, 157897018386, 175076887570, 97716137163, 140665810123, 184553690134, 40289551994, 57469421178]
theorem r4_3_17 : verifyR4 table 3 17 allowR4_3_17 = true := by decide +kernel

def allowR4_7_17 : List Nat := [94922216121, 137871889081, 112079802584, 120669737176, 155428717726, 172608586910, 181224954590, 103911107301, 129680911077, 95305155304, 138254828264, 35710165176, 52890034360, 12755022063, 81474498799, 48731123835, 40142748798, 57322617982]
theorem r4_7_17 : verifyR4 table 7 17 allowR4_7_17 = true := by decide +kernel

def allowR4_11_18 : List Nat := [9051977405, 77771454141, 164305408245, 104451144260, 130220948036, 184555018873, 184952669896, 117066819128, 125656753720, 160002302060, 177182171244]
theorem r4_11_18 : verifyR4 table 11 18 allowR4_11_18 = true := by decide +kernel

def allowR4_11_20 : List Nat := [111987527796, 120577462388, 95858073672, 138807746632, 159207734808, 176387603992]
theorem r4_11_20 : verifyR4 table 11 20 allowR4_11_20 = true := by decide +kernel

def allowR4_11_21 : List Nat := [181869561911, 18668148390, 70207755942, 1805791905, 36518617799, 53698486983, 184582528632, 185625826542, 23360782414, 74900389966]
theorem r4_11_21 : verifyR4 table 11 21 allowR4_11_21 = true := by decide +kernel

def allowR4_12_17 : List Nat := [155050669208, 172230538392, 103948614161, 129718417937, 35351287445, 52531156629, 26750337209, 61110075577, 106332035733, 132101839509, 184281291491, 167934248057, 22838081139, 74377688691, 48754460191, 48725881460]
theorem r4_12_17 : verifyR4 table 12 17 allowR4_12_17 = true := by decide +kernel

def allowR4_12_19 : List Nat := [180958911119, 103916378877, 129686182653, 164346282036, 44348855344, 44331833440, 164845408277, 113688061010, 122277995602, 27806481560, 62166219928, 48054280856, 6875338497]
theorem r4_12_19 : verifyR4 table 12 19 allowR4_12_19 = true := by decide +kernel

def allowR4_15_17 : List Nat := [112080575643, 120670510235, 146845569175, 112504460500, 121094395092, 26761347254, 61121085622, 182268813544, 106369494551, 132139298327, 116376578675, 124966513267, 31563038742, 65922777110]
theorem r4_15_17 : verifyR4 table 15 17 allowR4_15_17 = true := by decide +kernel

def allowR4_15_19 : List Nat := [180958923477, 95234942586, 138184615546, 181091821203, 86577912570, 44348869218, 96108117596, 139057790556, 104722723430, 130492527206, 90894367807, 108057986169, 133827789945, 22159129298, 73698736850]
theorem r4_15_19 : verifyR4 table 15 19 allowR4_15_19 = true := by decide +kernel

def allowR4_16_18 : List Nat := [95356026988, 138305699948, 95364678252, 138314351212, 185012426753, 30402235001, 64761973369, 13317046952, 82036523688]
theorem r4_16_18 : verifyR4 table 16 18 allowR4_16_18 = true := by decide +kernel

def allowR4_16_20 : List Nat := [94954417776, 137904090736, 94963069040, 137912742000, 3963220170, 90490658871, 116394632226, 124984566818, 117065768503, 125655703095, 39772077155, 56951946339, 160795074087, 177974943271]
theorem r4_16_20 : verifyR4 table 16 20 allowR4_16_20 = true := by decide +kernel

def allowR4_16_21 : List Nat := [44348874847, 104582446106, 130352249882, 104567766554, 130337570330, 181866423557, 99487196732, 142436869692, 116928910885, 125518845477, 22596948028, 74136555580]
theorem r4_16_21 : verifyR4 table 16 21 allowR4_16_21 = true := by decide +kernel

def allowR4_19_2 : List Nat := [163616233739, 35714352289, 52894221473, 27547277480, 61907015848, 36783598789, 53963467973, 184582540824, 12821342840, 81540819576, 158784172672, 175964041856, 13165008069, 81884484805, 31838023746, 66197762114, 160805806597, 177985675781, 169928157705, 6720452356]
theorem r4_19_2 : verifyR4 table 19 2 allowR4_19_2 = true := by decide +kernel

def allowR4_19_8 : List Nat := [155984966725, 173164835909, 164559952971, 156390758521, 173570627705, 36267209380, 53447078564, 20568993484, 72108601036, 115163876383, 123753810975, 115967869476, 124557804068, 21751489185, 73291096737, 13179427529, 81898904265, 160805284362, 177985153546]
theorem r4_19_8 : verifyR4 table 19 8 allowR4_19_8 = true := by decide +kernel

def allowR4_19_12 : List Nat := [180841726478, 181242806389, 10481399023, 79200875759, 27680661261, 62040399629, 36532771533, 53712640717, 97744181956, 140693854916, 20701865159, 72241472711, 21505858252, 73045465804]
theorem r4_19_12 : verifyR4 table 19 12 allowR4_19_12 = true := by decide +kernel

def allowR4_19_15 : List Nat := [111961818784, 120551753376, 17778998922, 69318606474, 104852717091, 130622520867, 18939255944, 70478863496, 147776218780, 10347732163, 79067208899, 182544589382, 20701865156, 72241472708, 115427361485, 124017296077, 150667105793, 150594528412]
theorem r4_19_15 : verifyR4 table 19 15 allowR4_19_15 = true := by decide +kernel

theorem join_3_48_17 : verifyOrbitJoin 3 0 13 48 17 allowR4_3_17 allowR5_3_48 = true := by decide +kernel
theorem refuted_3_48_17 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 3 0 13 48 17 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_3_48 r4_3_17 join_3_48_17 c

theorem join_3_52_17 : verifyOrbitJoin 3 0 13 52 17 allowR4_3_17 allowR5_3_52 = true := by decide +kernel
theorem refuted_3_52_17 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 3 0 13 52 17 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_3_52 r4_3_17 join_3_52_17 c

theorem join_7_48_17 : verifyOrbitJoin 7 0 13 48 17 allowR4_7_17 allowR5_7_48 = true := by decide +kernel
theorem refuted_7_48_17 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 7 0 13 48 17 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_7_48 r4_7_17 join_7_48_17 c

theorem join_7_52_17 : verifyOrbitJoin 7 0 13 52 17 allowR4_7_17 allowR5_7_52 = true := by decide +kernel
theorem refuted_7_52_17 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 7 0 13 52 17 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_7_52 r4_7_17 join_7_52_17 c

theorem join_11_19_21 : verifyOrbitJoin 11 0 13 19 21 allowR4_11_21 allowR5_11_19 = true := by decide +kernel
theorem refuted_11_19_21 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 11 0 13 19 21 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_11_19 r4_11_21 join_11_19_21 c

theorem join_11_20_18 : verifyOrbitJoin 11 0 13 20 18 allowR4_11_18 allowR5_11_20 = true := by decide +kernel
theorem refuted_11_20_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 11 0 13 20 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_11_20 r4_11_18 join_11_20_18 c

theorem join_11_20_20 : verifyOrbitJoin 11 0 13 20 20 allowR4_11_20 allowR5_11_20 = true := by decide +kernel
theorem refuted_11_20_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 11 0 13 20 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_11_20 r4_11_20 join_11_20_20 c

theorem join_11_33_18 : verifyOrbitJoin 11 0 13 33 18 allowR4_11_18 allowR5_11_33 = true := by decide +kernel
theorem refuted_11_33_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 11 0 13 33 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_11_33 r4_11_18 join_11_33_18 c

theorem join_11_33_20 : verifyOrbitJoin 11 0 13 33 20 allowR4_11_20 allowR5_11_33 = true := by decide +kernel
theorem refuted_11_33_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 11 0 13 33 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_11_33 r4_11_20 join_11_33_20 c

theorem join_11_36_21 : verifyOrbitJoin 11 0 13 36 21 allowR4_11_21 allowR5_11_36 = true := by decide +kernel
theorem refuted_11_36_21 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 11 0 13 36 21 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_11_36 r4_11_21 join_11_36_21 c

theorem join_12_21_17 : verifyOrbitJoin 12 0 13 21 17 allowR4_12_17 allowR5_12_21 = true := by decide +kernel
theorem refuted_12_21_17 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 12 0 13 21 17 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_12_21 r4_12_17 join_12_21_17 c

theorem join_12_22_19 : verifyOrbitJoin 12 0 13 22 19 allowR4_12_19 allowR5_12_22 = true := by decide +kernel
theorem refuted_12_22_19 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 12 0 13 22 19 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_12_22 r4_12_19 join_12_22_19 c

theorem join_12_28_17 : verifyOrbitJoin 12 0 13 28 17 allowR4_12_17 allowR5_12_28 = true := by decide +kernel
theorem refuted_12_28_17 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 12 0 13 28 17 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_12_28 r4_12_17 join_12_28_17 c

theorem join_15_21_17 : verifyOrbitJoin 15 0 13 21 17 allowR4_15_17 allowR5_15_21 = true := by decide +kernel
theorem refuted_15_21_17 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 0 13 21 17 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_21 r4_15_17 join_15_21_17 c

theorem join_15_22_19 : verifyOrbitJoin 15 0 13 22 19 allowR4_15_19 allowR5_15_22 = true := by decide +kernel
theorem refuted_15_22_19 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 0 13 22 19 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_22 r4_15_19 join_15_22_19 c

theorem join_15_28_17 : verifyOrbitJoin 15 0 13 28 17 allowR4_15_17 allowR5_15_28 = true := by decide +kernel
theorem refuted_15_28_17 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 0 13 28 17 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_28 r4_15_17 join_15_28_17 c

theorem join_16_19_21 : verifyOrbitJoin 16 0 13 19 21 allowR4_16_21 allowR5_16_19 = true := by decide +kernel
theorem refuted_16_19_21 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 16 0 13 19 21 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_16_19 r4_16_21 join_16_19_21 c

theorem join_16_20_18 : verifyOrbitJoin 16 0 13 20 18 allowR4_16_18 allowR5_16_20 = true := by decide +kernel
theorem refuted_16_20_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 16 0 13 20 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_16_20 r4_16_18 join_16_20_18 c

theorem join_16_20_20 : verifyOrbitJoin 16 0 13 20 20 allowR4_16_20 allowR5_16_20 = true := by decide +kernel
theorem refuted_16_20_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 16 0 13 20 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_16_20 r4_16_20 join_16_20_20 c

theorem join_16_33_18 : verifyOrbitJoin 16 0 13 33 18 allowR4_16_18 allowR5_16_33 = true := by decide +kernel
theorem refuted_16_33_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 16 0 13 33 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_16_33 r4_16_18 join_16_33_18 c

theorem join_16_33_20 : verifyOrbitJoin 16 0 13 33 20 allowR4_16_20 allowR5_16_33 = true := by decide +kernel
theorem refuted_16_33_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 16 0 13 33 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_16_33 r4_16_20 join_16_33_20 c

theorem join_16_36_21 : verifyOrbitJoin 16 0 13 36 21 allowR4_16_21 allowR5_16_36 = true := by decide +kernel
theorem refuted_16_36_21 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 16 0 13 36 21 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_16_36 r4_16_21 join_16_36_21 c

theorem join_19_22_12 : verifyOrbitJoin 19 0 13 22 12 allowR4_19_12 allowR5_19_22 = true := by decide +kernel
theorem refuted_19_22_12 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 19 0 13 22 12 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_19_22 r4_19_12 join_19_22_12 c

theorem join_19_22_15 : verifyOrbitJoin 19 0 13 22 15 allowR4_19_15 allowR5_19_22 = true := by decide +kernel
theorem refuted_19_22_15 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 19 0 13 22 15 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_19_22 r4_19_15 join_19_22_15 c

theorem join_19_51_2 : verifyOrbitJoin 19 0 13 51 2 allowR4_19_2 allowR5_19_51 = true := by decide +kernel
theorem refuted_19_51_2 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 19 0 13 51 2 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_19_51 r4_19_2 join_19_51_2 c

theorem join_19_51_8 : verifyOrbitJoin 19 0 13 51 8 allowR4_19_8 allowR5_19_51 = true := by decide +kernel
theorem refuted_19_51_8 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 19 0 13 51 8 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_19_51 r4_19_8 join_19_51_8 c

def orbitsTree : BTree (Nat × Nat × Nat) :=
  (BTree.branch (BTree.branch (BTree.branch (BTree.branch (BTree.leaf (3, 48, 17)) (BTree.branch (BTree.leaf (3, 52, 17)) (BTree.leaf (7, 48, 17)))) (BTree.branch (BTree.leaf (7, 52, 17)) (BTree.branch (BTree.leaf (11, 19, 21)) (BTree.leaf (11, 20, 18))))) (BTree.branch (BTree.branch (BTree.leaf (11, 20, 20)) (BTree.branch (BTree.leaf (11, 33, 18)) (BTree.leaf (11, 33, 20)))) (BTree.branch (BTree.branch (BTree.leaf (11, 36, 21)) (BTree.leaf (12, 21, 17))) (BTree.branch (BTree.leaf (12, 22, 19)) (BTree.leaf (12, 28, 17)))))) (BTree.branch (BTree.branch (BTree.branch (BTree.leaf (15, 21, 17)) (BTree.branch (BTree.leaf (15, 22, 19)) (BTree.leaf (15, 28, 17)))) (BTree.branch (BTree.leaf (16, 19, 21)) (BTree.branch (BTree.leaf (16, 20, 18)) (BTree.leaf (16, 20, 20))))) (BTree.branch (BTree.branch (BTree.leaf (16, 33, 18)) (BTree.branch (BTree.leaf (16, 33, 20)) (BTree.leaf (16, 36, 21)))) (BTree.branch (BTree.branch (BTree.leaf (19, 22, 12)) (BTree.leaf (19, 22, 15))) (BTree.branch (BTree.leaf (19, 51, 2)) (BTree.leaf (19, 51, 8)))))))

/-- Refutes every canonical Row-`3` orbit assigned to column pair `(0, 13)`. -/
theorem pair_refuted {i0 j3 i4 : Nat}
    (hm : orbitsTree.Mem (i0, j3, i4))
    (c : OrbitCompletion) : ¬ ValidOrbitCompletion i0 0 13 j3 i4 c :=
  (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_3_48_17 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_3_52_17 c) (fun h => by cases h; exact refuted_7_48_17 c))) (fun h => Or.elim h (fun h => by cases h; exact refuted_7_52_17 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_11_19_21 c) (fun h => by cases h; exact refuted_11_20_18 c)))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_11_20_20 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_11_33_18 c) (fun h => by cases h; exact refuted_11_33_20 c))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_11_36_21 c) (fun h => by cases h; exact refuted_12_21_17 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_12_22_19 c) (fun h => by cases h; exact refuted_12_28_17 c))))) (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_15_21_17 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_15_22_19 c) (fun h => by cases h; exact refuted_15_28_17 c))) (fun h => Or.elim h (fun h => by cases h; exact refuted_16_19_21 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_16_20_18 c) (fun h => by cases h; exact refuted_16_20_20 c)))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_16_33_18 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_16_33_20 c) (fun h => by cases h; exact refuted_16_36_21 c))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_19_22_12 c) (fun h => by cases h; exact refuted_19_22_15 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_19_51_2 c) (fun h => by cases h; exact refuted_19_51_8 c)))))) hm

end TruthMines.SymmetricDesign81163.KernelEngine.Pair0_13
