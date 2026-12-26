/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.SymmetricDesign81163.Order13Pair1_14Row5

@[expose] public section

set_option autoImplicit false

/-!
# Pure-Kernel Row-`4` and Orbit Join Refutations for Pair `(1, 14)`

Row-`4` candidate certificates and joint orbit refutations for `(p₁, p₂) = (1, 14)`.
-/

namespace TruthMines.SymmetricDesign81163.KernelEngine.Pair1_14

open TruthMines.SymmetricDesign81163.KernelEngine

def allowR4_4_2 : List Nat := [113175217831, 121765152423, 150198074505, 151959665788, 6200630537, 109390454882, 135160258658]
theorem r4_4_2 : verifyR4 table 4 2 allowR4_4_2 = true := by decide +kernel

def allowR4_4_8 : List Nat := [163815941765, 181115427861, 113170270323, 121760204915, 147776220321, 10346161357, 79065638093, 19088630445, 70628237997, 150217974406, 40009337878, 57189207062, 23361270949, 74900878501, 160930022953, 178109892137, 32890722439, 67250460807]
theorem r4_4_8 : verifyR4 table 4 8 allowR4_4_8 = true := by decide +kernel

def allowR4_4_21 : List Nat := [181091822743, 155296344790, 172476213974, 104581913626, 130351717402, 147933405834, 36517830340, 53697699524, 105253728528, 131023532304, 96946387998, 139896060958, 183523109909, 4756744347, 5142611691, 14837126252, 83556602988]
theorem r4_4_21 : verifyR4 table 4 21 allowR4_4_21 = true := by decide +kernel

def allowR4_6_2 : List Nat := [113152908492, 121742843084, 156367899292, 173547768476, 89852506722, 167938706972, 107810780700, 133580584476, 108338697838, 134108501614, 151959677567, 49152666751, 6238554884, 32080268961, 66440007329]
theorem r4_6_2 : verifyR4 table 6 2 allowR4_6_2 = true := by decide +kernel

def allowR4_6_8 : List Nat := [94954160161, 137903833121, 112482981593, 121072916185, 12007793296, 80727270032, 31436085400, 65795823768, 22844307635, 74383915187, 151834096688, 49129335845]
theorem r4_6_8 : verifyR4 table 6 8 allowR4_6_8 = true := by decide +kernel

def allowR4_6_21 : List Nat := [155162125458, 172341994642, 10082984649, 78802461385, 104854019177, 130623822953, 27839472290, 62199210658, 148455587461, 106177784982, 131947588758, 13701048071, 82420524807, 50073224844]
theorem r4_6_21 : verifyR4 table 6 21 allowR4_6_21 = true := by decide +kernel

def allowR4_12_2 : List Nat := [27298382519, 61658120887, 44833583319, 158516474979, 175696344163, 40469578263, 57649447447, 48997909713, 6321161479, 152744540260]
theorem r4_12_2 : verifyR4 table 12 2 allowR4_12_2 = true := by decide +kernel

def allowR4_12_8 : List Nat := [45371504859, 150646174215, 159347224618, 176527093802, 13317542143, 82037018879, 117717906031, 126307840623, 40467978869, 57647848053, 49018331797, 31946304782, 66306043150]
theorem r4_12_8 : verifyR4 table 12 8 allowR4_12_8 = true := by decide +kernel

def allowR4_14_2 : List Nat := [155212458619, 172392327803, 155188079320, 172367948504, 11068072493, 79787549229, 11017741037, 79737217773, 106467032612, 132236836388, 106444226171, 132214029947, 100156871212, 143106544172, 100137996916, 143087669876, 186596496494, 186591515777]
theorem r4_14_2 : verifyR4 table 14 2 allowR4_14_2 = true := by decide +kernel

def allowR4_14_3 : List Nat := [160289550895, 177469420079, 40066113658, 57245982842, 160268317312, 177448186496, 40028889352, 57208758536, 117718152220, 126308086812, 117716317219, 126306251811, 49046406248, 49016784089]
theorem r4_14_3 : verifyR4 table 14 3 allowR4_14_3 = true := by decide +kernel

def allowR4_14_7 : List Nat := [164862937205, 164850092198, 49026980900, 23249648692, 74789256244, 23233395826, 74773003378, 48998931599, 23374961190, 74914568742, 23363951184, 74903558736, 101367456301, 144317129261, 101346222718, 144295895678]
theorem r4_14_7 : verifyR4 table 14 7 allowR4_14_7 = true := by decide +kernel

def allowR4_14_8 : List Nat := [10531988012, 79251464748, 10480607984, 79200084720, 31470942232, 65830680600, 31413270772, 65773009140, 40432443436, 57612312620, 40411209853, 57591079037]
theorem r4_14_8 : verifyR4 table 14 8 allowR4_14_8 = true := by decide +kernel

def allowR4_14_18 : List Nat := [95229195387, 138178868347, 95192757510, 138142430470, 113577125917, 122167060509, 113555892334, 122145826926, 1953848551, 1939692829, 92219410466, 92216526893]
theorem r4_14_18 : verifyR4 table 14 18 allowR4_14_18 = true := by decide +kernel

def allowR4_14_20 : List Nat := [95500190801, 138449863761, 95450121488, 138399794448, 44334970482, 44321863332, 147846961666, 27576867342, 61936605710, 156387875344, 173567744528, 156367952476, 173547821660, 27518409453, 61878147821, 147774348055, 113578169888, 122168104480, 113556674162, 122146608754, 2489410782, 2474206488, 115587290648, 124177225240, 115567892066, 124157826658, 12526949990, 81246426726, 12509124266, 81228601002, 107671810081, 133441613857, 107651362927, 133421166703, 30386292859, 64746031227, 30365583562, 64725321930, 13344838749, 82064315485, 13312070874, 82031547610, 40563214881, 57743084065, 23405820009, 74945427561, 40542505584, 57722374768, 23381440710, 74921048262]
theorem r4_14_20 : verifyR4 table 14 20 allowR4_14_20 = true := by decide +kernel

def allowR4_15_2 : List Nat := [147397645909, 10480614122, 79200090858, 11068080226, 79787556962, 11973007611, 80692484347, 167913800216, 13297094907, 82016571643, 99480327791, 142430000751, 109390192681, 135159996457, 110204938755, 135974742531, 110195688709, 135965492485]
theorem r4_15_2 : verifyR4 table 15 2 allowR4_15_2 = true := by decide +kernel

def allowR4_15_8 : List Nat := [112538739857, 121128674449, 156416133143, 173596002327, 156503734317, 173683603501, 11018535662, 79738012398, 13351541457, 82071018193, 14254217790, 82973694526, 151946042899, 152070402136, 23267159154, 74806766706, 23897865875, 75437473427, 6739336960, 161733516842, 178913386026]
theorem r4_15_8 : verifyR4 table 15 8 allowR4_15_8 = true := by decide +kernel

theorem join_4_15_21 : verifyOrbitJoin 4 1 14 15 21 allowR4_4_21 allowR5_4_15 = true := by decide +kernel
theorem refuted_4_15_21 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 4 1 14 15 21 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_4_15 r4_4_21 join_4_15_21 c

theorem join_4_23_21 : verifyOrbitJoin 4 1 14 23 21 allowR4_4_21 allowR5_4_23 = true := by decide +kernel
theorem refuted_4_23_21 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 4 1 14 23 21 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_4_23 r4_4_21 join_4_23_21 c

theorem join_4_48_2 : verifyOrbitJoin 4 1 14 48 2 allowR4_4_2 allowR5_4_48 = true := by decide +kernel
theorem refuted_4_48_2 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 4 1 14 48 2 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_4_48 r4_4_2 join_4_48_2 c

theorem join_4_48_8 : verifyOrbitJoin 4 1 14 48 8 allowR4_4_8 allowR5_4_48 = true := by decide +kernel
theorem refuted_4_48_8 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 4 1 14 48 8 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_4_48 r4_4_8 join_4_48_8 c

theorem join_4_52_2 : verifyOrbitJoin 4 1 14 52 2 allowR4_4_2 allowR5_4_52 = true := by decide +kernel
theorem refuted_4_52_2 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 4 1 14 52 2 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_4_52 r4_4_2 join_4_52_2 c

theorem join_4_52_8 : verifyOrbitJoin 4 1 14 52 8 allowR4_4_8 allowR5_4_52 = true := by decide +kernel
theorem refuted_4_52_8 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 4 1 14 52 8 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_4_52 r4_4_8 join_4_52_8 c

theorem join_6_15_21 : verifyOrbitJoin 6 1 14 15 21 allowR4_6_21 allowR5_6_15 = true := by decide +kernel
theorem refuted_6_15_21 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 6 1 14 15 21 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_6_15 r4_6_21 join_6_15_21 c

theorem join_6_23_21 : verifyOrbitJoin 6 1 14 23 21 allowR4_6_21 allowR5_6_23 = true := by decide +kernel
theorem refuted_6_23_21 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 6 1 14 23 21 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_6_23 r4_6_21 join_6_23_21 c

theorem join_6_48_2 : verifyOrbitJoin 6 1 14 48 2 allowR4_6_2 allowR5_6_48 = true := by decide +kernel
theorem refuted_6_48_2 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 6 1 14 48 2 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_6_48 r4_6_2 join_6_48_2 c

theorem join_6_48_8 : verifyOrbitJoin 6 1 14 48 8 allowR4_6_8 allowR5_6_48 = true := by decide +kernel
theorem refuted_6_48_8 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 6 1 14 48 8 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_6_48 r4_6_8 join_6_48_8 c

theorem join_6_52_2 : verifyOrbitJoin 6 1 14 52 2 allowR4_6_2 allowR5_6_52 = true := by decide +kernel
theorem refuted_6_52_2 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 6 1 14 52 2 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_6_52 r4_6_2 join_6_52_2 c

theorem join_6_52_8 : verifyOrbitJoin 6 1 14 52 8 allowR4_6_8 allowR5_6_52 = true := by decide +kernel
theorem refuted_6_52_8 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 6 1 14 52 8 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_6_52 r4_6_8 join_6_52_8 c

theorem join_12_26_2 : verifyOrbitJoin 12 1 14 26 2 allowR4_12_2 allowR5_12_26 = true := by decide +kernel
theorem refuted_12_26_2 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 12 1 14 26 2 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_12_26 r4_12_2 join_12_26_2 c

theorem join_12_26_8 : verifyOrbitJoin 12 1 14 26 8 allowR4_12_8 allowR5_12_26 = true := by decide +kernel
theorem refuted_12_26_8 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 12 1 14 26 8 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_12_26 r4_12_8 join_12_26_8 c

theorem join_12_32_2 : verifyOrbitJoin 12 1 14 32 2 allowR4_12_2 allowR5_12_32 = true := by decide +kernel
theorem refuted_12_32_2 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 12 1 14 32 2 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_12_32 r4_12_2 join_12_32_2 c

theorem join_12_32_8 : verifyOrbitJoin 12 1 14 32 8 allowR4_12_8 allowR5_12_32 = true := by decide +kernel
theorem refuted_12_32_8 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 12 1 14 32 8 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_12_32 r4_12_8 join_12_32_8 c

theorem join_14_17_18 : verifyOrbitJoin 14 1 14 17 18 allowR4_14_18 allowR5_14_17 = true := by decide +kernel
theorem refuted_14_17_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 1 14 17 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_17 r4_14_18 join_14_17_18 c

theorem join_14_17_20 : verifyOrbitJoin 14 1 14 17 20 allowR4_14_20 allowR5_14_17 = true := by decide +kernel
theorem refuted_14_17_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 1 14 17 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_17 r4_14_20 join_14_17_20 c

theorem join_14_20_2 : verifyOrbitJoin 14 1 14 20 2 allowR4_14_2 allowR5_14_20 = true := by decide +kernel
theorem refuted_14_20_2 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 1 14 20 2 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_20 r4_14_2 join_14_20_2 c

theorem join_14_20_8 : verifyOrbitJoin 14 1 14 20 8 allowR4_14_8 allowR5_14_20 = true := by decide +kernel
theorem refuted_14_20_8 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 1 14 20 8 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_20 r4_14_8 join_14_20_8 c

theorem join_14_22_3 : verifyOrbitJoin 14 1 14 22 3 allowR4_14_3 allowR5_14_22 = true := by decide +kernel
theorem refuted_14_22_3 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 1 14 22 3 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_22 r4_14_3 join_14_22_3 c

theorem join_14_22_7 : verifyOrbitJoin 14 1 14 22 7 allowR4_14_7 allowR5_14_22 = true := by decide +kernel
theorem refuted_14_22_7 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 1 14 22 7 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_22 r4_14_7 join_14_22_7 c

theorem join_14_33_2 : verifyOrbitJoin 14 1 14 33 2 allowR4_14_2 allowR5_14_33 = true := by decide +kernel
theorem refuted_14_33_2 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 1 14 33 2 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_33 r4_14_2 join_14_33_2 c

theorem join_14_33_8 : verifyOrbitJoin 14 1 14 33 8 allowR4_14_8 allowR5_14_33 = true := by decide +kernel
theorem refuted_14_33_8 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 1 14 33 8 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_33 r4_14_8 join_14_33_8 c

theorem join_15_26_2 : verifyOrbitJoin 15 1 14 26 2 allowR4_15_2 allowR5_15_26 = true := by decide +kernel
theorem refuted_15_26_2 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 1 14 26 2 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_26 r4_15_2 join_15_26_2 c

theorem join_15_26_8 : verifyOrbitJoin 15 1 14 26 8 allowR4_15_8 allowR5_15_26 = true := by decide +kernel
theorem refuted_15_26_8 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 1 14 26 8 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_26 r4_15_8 join_15_26_8 c

theorem join_15_32_2 : verifyOrbitJoin 15 1 14 32 2 allowR4_15_2 allowR5_15_32 = true := by decide +kernel
theorem refuted_15_32_2 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 1 14 32 2 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_32 r4_15_2 join_15_32_2 c

theorem join_15_32_8 : verifyOrbitJoin 15 1 14 32 8 allowR4_15_8 allowR5_15_32 = true := by decide +kernel
theorem refuted_15_32_8 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 1 14 32 8 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_32 r4_15_8 join_15_32_8 c

def orbitsTree : BTree (Nat × Nat × Nat) :=
  (BTree.branch (BTree.branch (BTree.branch (BTree.branch (BTree.leaf (4, 15, 21)) (BTree.branch (BTree.leaf (4, 23, 21)) (BTree.leaf (4, 48, 2)))) (BTree.branch (BTree.branch (BTree.leaf (4, 48, 8)) (BTree.leaf (4, 52, 2))) (BTree.branch (BTree.leaf (4, 52, 8)) (BTree.leaf (6, 15, 21))))) (BTree.branch (BTree.branch (BTree.leaf (6, 23, 21)) (BTree.branch (BTree.leaf (6, 48, 2)) (BTree.leaf (6, 48, 8)))) (BTree.branch (BTree.branch (BTree.leaf (6, 52, 2)) (BTree.leaf (6, 52, 8))) (BTree.branch (BTree.leaf (12, 26, 2)) (BTree.leaf (12, 26, 8)))))) (BTree.branch (BTree.branch (BTree.branch (BTree.leaf (12, 32, 2)) (BTree.branch (BTree.leaf (12, 32, 8)) (BTree.leaf (14, 17, 18)))) (BTree.branch (BTree.branch (BTree.leaf (14, 17, 20)) (BTree.leaf (14, 20, 2))) (BTree.branch (BTree.leaf (14, 20, 8)) (BTree.leaf (14, 22, 3))))) (BTree.branch (BTree.branch (BTree.leaf (14, 22, 7)) (BTree.branch (BTree.leaf (14, 33, 2)) (BTree.leaf (14, 33, 8)))) (BTree.branch (BTree.branch (BTree.leaf (15, 26, 2)) (BTree.leaf (15, 26, 8))) (BTree.branch (BTree.leaf (15, 32, 2)) (BTree.leaf (15, 32, 8)))))))

/-- Refutes every canonical Row-`3` orbit assigned to column pair `(1, 14)`. -/
theorem pair_refuted {i0 j3 i4 : Nat}
    (hm : orbitsTree.Mem (i0, j3, i4))
    (c : OrbitCompletion) : ¬ ValidOrbitCompletion i0 1 14 j3 i4 c :=
  (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_4_15_21 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_4_23_21 c) (fun h => by cases h; exact refuted_4_48_2 c))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_4_48_8 c) (fun h => by cases h; exact refuted_4_52_2 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_4_52_8 c) (fun h => by cases h; exact refuted_6_15_21 c)))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_6_23_21 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_6_48_2 c) (fun h => by cases h; exact refuted_6_48_8 c))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_6_52_2 c) (fun h => by cases h; exact refuted_6_52_8 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_12_26_2 c) (fun h => by cases h; exact refuted_12_26_8 c))))) (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_12_32_2 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_12_32_8 c) (fun h => by cases h; exact refuted_14_17_18 c))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_14_17_20 c) (fun h => by cases h; exact refuted_14_20_2 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_14_20_8 c) (fun h => by cases h; exact refuted_14_22_3 c)))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_14_22_7 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_14_33_2 c) (fun h => by cases h; exact refuted_14_33_8 c))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_15_26_2 c) (fun h => by cases h; exact refuted_15_26_8 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_15_32_2 c) (fun h => by cases h; exact refuted_15_32_8 c)))))) hm

end TruthMines.SymmetricDesign81163.KernelEngine.Pair1_14
