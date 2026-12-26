/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.SymmetricDesign81163.Order13Pair1_3JoinPart1

@[expose] public section

set_option autoImplicit false

/-!
# Orbit Join Refutations (Part 2) for Pair `(1, 3)`

Part 2 of joint `(Row 4, Row 5)` orbit refutations and master pair theorem for `(p₁, p₂) = (1, 3)`.
-/

namespace TruthMines.SymmetricDesign81163.KernelEngine.Pair1_3

open TruthMines.SymmetricDesign81163.KernelEngine

theorem join_13_14_20 : verifyOrbitJoin 13 1 3 14 20 allowR4_13_20 allowR5_13_14 = true := by decide +kernel
theorem refuted_13_14_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 1 3 14 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_14 r4_13_20 join_13_14_20 c

theorem join_13_18_18 : verifyOrbitJoin 13 1 3 18 18 allowR4_13_18 allowR5_13_18 = true := by decide +kernel
theorem refuted_13_18_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 1 3 18 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_18 r4_13_18 join_13_18_18 c

theorem join_13_18_20 : verifyOrbitJoin 13 1 3 18 20 allowR4_13_20 allowR5_13_18 = true := by decide +kernel
theorem refuted_13_18_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 1 3 18 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_18 r4_13_20 join_13_18_20 c

theorem join_13_22_13 : verifyOrbitJoin 13 1 3 22 13 allowR4_13_13 allowR5_13_22 = true := by decide +kernel
theorem refuted_13_22_13 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 1 3 22 13 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_22 r4_13_13 join_13_22_13 c

theorem join_13_22_14 : verifyOrbitJoin 13 1 3 22 14 allowR4_13_14 allowR5_13_22 = true := by decide +kernel
theorem refuted_13_22_14 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 1 3 22 14 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_22 r4_13_14 join_13_22_14 c

theorem join_13_29_18 : verifyOrbitJoin 13 1 3 29 18 allowR4_13_18 allowR5_13_29 = true := by decide +kernel
theorem refuted_13_29_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 1 3 29 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_29 r4_13_18 join_13_29_18 c

theorem join_13_29_20 : verifyOrbitJoin 13 1 3 29 20 allowR4_13_20 allowR5_13_29 = true := by decide +kernel
theorem refuted_13_29_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 1 3 29 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_29 r4_13_20 join_13_29_20 c

theorem join_13_38_18 : verifyOrbitJoin 13 1 3 38 18 allowR4_13_18 allowR5_13_38 = true := by decide +kernel
theorem refuted_13_38_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 1 3 38 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_38 r4_13_18 join_13_38_18 c

theorem join_13_38_20 : verifyOrbitJoin 13 1 3 38 20 allowR4_13_20 allowR5_13_38 = true := by decide +kernel
theorem refuted_13_38_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 1 3 38 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_38 r4_13_20 join_13_38_20 c

theorem join_14_14_18 : verifyOrbitJoin 14 1 3 14 18 allowR4_14_18 allowR5_14_14 = true := by decide +kernel
theorem refuted_14_14_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 1 3 14 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_14 r4_14_18 join_14_14_18 c

theorem join_14_14_20 : verifyOrbitJoin 14 1 3 14 20 allowR4_14_20 allowR5_14_14 = true := by decide +kernel
theorem refuted_14_14_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 1 3 14 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_14 r4_14_20 join_14_14_20 c

theorem join_14_18_18 : verifyOrbitJoin 14 1 3 18 18 allowR4_14_18 allowR5_14_18 = true := by decide +kernel
theorem refuted_14_18_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 1 3 18 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_18 r4_14_18 join_14_18_18 c

theorem join_14_18_20 : verifyOrbitJoin 14 1 3 18 20 allowR4_14_20 allowR5_14_18 = true := by decide +kernel
theorem refuted_14_18_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 1 3 18 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_18 r4_14_20 join_14_18_20 c

theorem join_14_22_13 : verifyOrbitJoin 14 1 3 22 13 allowR4_14_13 allowR5_14_22 = true := by decide +kernel
theorem refuted_14_22_13 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 1 3 22 13 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_22 r4_14_13 join_14_22_13 c

theorem join_14_22_14 : verifyOrbitJoin 14 1 3 22 14 allowR4_14_14 allowR5_14_22 = true := by decide +kernel
theorem refuted_14_22_14 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 1 3 22 14 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_22 r4_14_14 join_14_22_14 c

theorem join_14_29_18 : verifyOrbitJoin 14 1 3 29 18 allowR4_14_18 allowR5_14_29 = true := by decide +kernel
theorem refuted_14_29_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 1 3 29 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_29 r4_14_18 join_14_29_18 c

theorem join_14_29_20 : verifyOrbitJoin 14 1 3 29 20 allowR4_14_20 allowR5_14_29 = true := by decide +kernel
theorem refuted_14_29_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 1 3 29 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_29 r4_14_20 join_14_29_20 c

theorem join_14_38_18 : verifyOrbitJoin 14 1 3 38 18 allowR4_14_18 allowR5_14_38 = true := by decide +kernel
theorem refuted_14_38_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 1 3 38 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_38 r4_14_18 join_14_38_18 c

theorem join_14_38_20 : verifyOrbitJoin 14 1 3 38 20 allowR4_14_20 allowR5_14_38 = true := by decide +kernel
theorem refuted_14_38_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 1 3 38 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_38 r4_14_20 join_14_38_20 c

theorem join_15_12_19 : verifyOrbitJoin 15 1 3 12 19 allowR4_15_19 allowR5_15_12 = true := by decide +kernel
theorem refuted_15_12_19 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 1 3 12 19 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_12 r4_15_19 join_15_12_19 c

theorem join_15_13_18 : verifyOrbitJoin 15 1 3 13 18 allowR4_15_18 allowR5_15_13 = true := by decide +kernel
theorem refuted_15_13_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 1 3 13 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_13 r4_15_18 join_15_13_18 c

theorem join_15_13_20 : verifyOrbitJoin 15 1 3 13 20 allowR4_15_20 allowR5_15_13 = true := by decide +kernel
theorem refuted_15_13_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 1 3 13 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_13 r4_15_20 join_15_13_20 c

theorem join_15_34_18 : verifyOrbitJoin 15 1 3 34 18 allowR4_15_18 allowR5_15_34 = true := by decide +kernel
theorem refuted_15_34_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 1 3 34 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_34 r4_15_18 join_15_34_18 c

theorem join_15_34_20 : verifyOrbitJoin 15 1 3 34 20 allowR4_15_20 allowR5_15_34 = true := by decide +kernel
theorem refuted_15_34_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 1 3 34 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_34 r4_15_20 join_15_34_20 c

theorem join_15_37_19 : verifyOrbitJoin 15 1 3 37 19 allowR4_15_19 allowR5_15_37 = true := by decide +kernel
theorem refuted_15_37_19 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 1 3 37 19 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_37 r4_15_19 join_15_37_19 c

theorem join_16_25_18 : verifyOrbitJoin 16 1 3 25 18 allowR4_16_18 allowR5_16_25 = true := by decide +kernel
theorem refuted_16_25_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 16 1 3 25 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_16_25 r4_16_18 join_16_25_18 c

theorem join_16_25_20 : verifyOrbitJoin 16 1 3 25 20 allowR4_16_20 allowR5_16_25 = true := by decide +kernel
theorem refuted_16_25_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 16 1 3 25 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_16_25 r4_16_20 join_16_25_20 c

theorem join_16_35_18 : verifyOrbitJoin 16 1 3 35 18 allowR4_16_18 allowR5_16_35 = true := by decide +kernel
theorem refuted_16_35_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 16 1 3 35 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_16_35 r4_16_18 join_16_35_18 c

theorem join_16_35_20 : verifyOrbitJoin 16 1 3 35 20 allowR4_16_20 allowR5_16_35 = true := by decide +kernel
theorem refuted_16_35_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 16 1 3 35 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_16_35 r4_16_20 join_16_35_20 c

theorem join_16_48_5 : verifyOrbitJoin 16 1 3 48 5 allowR4_16_5 allowR5_16_48 = true := by decide +kernel
theorem refuted_16_48_5 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 16 1 3 48 5 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_16_48 r4_16_5 join_16_48_5 c

theorem join_16_51_4 : verifyOrbitJoin 16 1 3 51 4 allowR4_16_4 allowR5_16_51 = true := by decide +kernel
theorem refuted_16_51_4 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 16 1 3 51 4 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_16_51 r4_16_4 join_16_51_4 c

theorem join_16_51_6 : verifyOrbitJoin 16 1 3 51 6 allowR4_16_6 allowR5_16_51 = true := by decide +kernel
theorem refuted_16_51_6 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 16 1 3 51 6 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_16_51 r4_16_6 join_16_51_6 c

theorem join_16_52_5 : verifyOrbitJoin 16 1 3 52 5 allowR4_16_5 allowR5_16_52 = true := by decide +kernel
theorem refuted_16_52_5 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 16 1 3 52 5 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_16_52 r4_16_5 join_16_52_5 c

theorem join_19_12_12 : verifyOrbitJoin 19 1 3 12 12 allowR4_19_12 allowR5_19_12 = true := by decide +kernel
theorem refuted_19_12_12 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 19 1 3 12 12 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_19_12 r4_19_12 join_19_12_12 c

theorem join_19_12_15 : verifyOrbitJoin 19 1 3 12 15 allowR4_19_15 allowR5_19_12 = true := by decide +kernel
theorem refuted_19_12_15 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 19 1 3 12 15 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_19_12 r4_19_15 join_19_12_15 c

theorem join_19_37_12 : verifyOrbitJoin 19 1 3 37 12 allowR4_19_12 allowR5_19_37 = true := by decide +kernel
theorem refuted_19_37_12 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 19 1 3 37 12 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_19_37 r4_19_12 join_19_37_12 c

theorem join_19_37_15 : verifyOrbitJoin 19 1 3 37 15 allowR4_19_15 allowR5_19_37 = true := by decide +kernel
theorem refuted_19_37_15 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 19 1 3 37 15 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_19_37 r4_19_15 join_19_37_15 c

def orbitsTree : BTree (Nat × Nat × Nat) :=
  (BTree.branch (BTree.branch (BTree.branch (BTree.branch (BTree.branch (BTree.branch (BTree.leaf (3, 50, 17)) (BTree.leaf (4, 42, 18))) (BTree.branch (BTree.leaf (4, 42, 20)) (BTree.leaf (4, 43, 17)))) (BTree.branch (BTree.branch (BTree.leaf (4, 44, 17)) (BTree.leaf (4, 45, 18))) (BTree.branch (BTree.leaf (4, 45, 20)) (BTree.branch (BTree.leaf (4, 51, 11)) (BTree.leaf (4, 51, 16)))))) (BTree.branch (BTree.branch (BTree.branch (BTree.leaf (5, 48, 11)) (BTree.leaf (5, 48, 16))) (BTree.branch (BTree.leaf (5, 52, 11)) (BTree.leaf (5, 52, 16)))) (BTree.branch (BTree.branch (BTree.leaf (6, 42, 18)) (BTree.leaf (6, 42, 20))) (BTree.branch (BTree.leaf (6, 43, 17)) (BTree.branch (BTree.leaf (6, 44, 17)) (BTree.leaf (6, 45, 18))))))) (BTree.branch (BTree.branch (BTree.branch (BTree.branch (BTree.leaf (6, 45, 20)) (BTree.leaf (6, 51, 11))) (BTree.branch (BTree.leaf (6, 51, 16)) (BTree.leaf (11, 25, 18)))) (BTree.branch (BTree.branch (BTree.leaf (11, 25, 20)) (BTree.leaf (11, 35, 18))) (BTree.branch (BTree.leaf (11, 35, 20)) (BTree.branch (BTree.leaf (11, 48, 5)) (BTree.leaf (11, 51, 4)))))) (BTree.branch (BTree.branch (BTree.branch (BTree.leaf (11, 51, 6)) (BTree.leaf (11, 52, 5))) (BTree.branch (BTree.leaf (12, 12, 19)) (BTree.leaf (12, 13, 18)))) (BTree.branch (BTree.branch (BTree.leaf (12, 13, 20)) (BTree.leaf (12, 34, 18))) (BTree.branch (BTree.leaf (12, 34, 20)) (BTree.branch (BTree.leaf (12, 37, 19)) (BTree.leaf (13, 14, 18)))))))) (BTree.branch (BTree.branch (BTree.branch (BTree.branch (BTree.branch (BTree.leaf (13, 14, 20)) (BTree.leaf (13, 18, 18))) (BTree.branch (BTree.leaf (13, 18, 20)) (BTree.leaf (13, 22, 13)))) (BTree.branch (BTree.branch (BTree.leaf (13, 22, 14)) (BTree.leaf (13, 29, 18))) (BTree.branch (BTree.leaf (13, 29, 20)) (BTree.branch (BTree.leaf (13, 38, 18)) (BTree.leaf (13, 38, 20)))))) (BTree.branch (BTree.branch (BTree.branch (BTree.leaf (14, 14, 18)) (BTree.leaf (14, 14, 20))) (BTree.branch (BTree.leaf (14, 18, 18)) (BTree.leaf (14, 18, 20)))) (BTree.branch (BTree.branch (BTree.leaf (14, 22, 13)) (BTree.leaf (14, 22, 14))) (BTree.branch (BTree.leaf (14, 29, 18)) (BTree.branch (BTree.leaf (14, 29, 20)) (BTree.leaf (14, 38, 18))))))) (BTree.branch (BTree.branch (BTree.branch (BTree.branch (BTree.leaf (14, 38, 20)) (BTree.leaf (15, 12, 19))) (BTree.branch (BTree.leaf (15, 13, 18)) (BTree.leaf (15, 13, 20)))) (BTree.branch (BTree.branch (BTree.leaf (15, 34, 18)) (BTree.leaf (15, 34, 20))) (BTree.branch (BTree.leaf (15, 37, 19)) (BTree.branch (BTree.leaf (16, 25, 18)) (BTree.leaf (16, 25, 20)))))) (BTree.branch (BTree.branch (BTree.branch (BTree.leaf (16, 35, 18)) (BTree.leaf (16, 35, 20))) (BTree.branch (BTree.leaf (16, 48, 5)) (BTree.branch (BTree.leaf (16, 51, 4)) (BTree.leaf (16, 51, 6))))) (BTree.branch (BTree.branch (BTree.leaf (16, 52, 5)) (BTree.leaf (19, 12, 12))) (BTree.branch (BTree.leaf (19, 12, 15)) (BTree.branch (BTree.leaf (19, 37, 12)) (BTree.leaf (19, 37, 15)))))))))

/-- Refutes every canonical Row-`3` orbit assigned to column pair `(1, 3)`. -/
theorem pair_refuted {i0 j3 i4 : Nat}
    (hm : orbitsTree.Mem (i0, j3, i4))
    (c : OrbitCompletion) : ¬ ValidOrbitCompletion i0 1 3 j3 i4 c :=
  (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_3_50_17 c) (fun h => by cases h; exact refuted_4_42_18 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_4_42_20 c) (fun h => by cases h; exact refuted_4_43_17 c))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_4_44_17 c) (fun h => by cases h; exact refuted_4_45_18 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_4_45_20 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_4_51_11 c) (fun h => by cases h; exact refuted_4_51_16 c))))) (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_5_48_11 c) (fun h => by cases h; exact refuted_5_48_16 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_5_52_11 c) (fun h => by cases h; exact refuted_5_52_16 c))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_6_42_18 c) (fun h => by cases h; exact refuted_6_42_20 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_6_43_17 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_6_44_17 c) (fun h => by cases h; exact refuted_6_45_18 c)))))) (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_6_45_20 c) (fun h => by cases h; exact refuted_6_51_11 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_6_51_16 c) (fun h => by cases h; exact refuted_11_25_18 c))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_11_25_20 c) (fun h => by cases h; exact refuted_11_35_18 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_11_35_20 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_11_48_5 c) (fun h => by cases h; exact refuted_11_51_4 c))))) (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_11_51_6 c) (fun h => by cases h; exact refuted_11_52_5 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_12_12_19 c) (fun h => by cases h; exact refuted_12_13_18 c))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_12_13_20 c) (fun h => by cases h; exact refuted_12_34_18 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_12_34_20 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_12_37_19 c) (fun h => by cases h; exact refuted_13_14_18 c))))))) (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_13_14_20 c) (fun h => by cases h; exact refuted_13_18_18 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_13_18_20 c) (fun h => by cases h; exact refuted_13_22_13 c))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_13_22_14 c) (fun h => by cases h; exact refuted_13_29_18 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_13_29_20 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_13_38_18 c) (fun h => by cases h; exact refuted_13_38_20 c))))) (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_14_14_18 c) (fun h => by cases h; exact refuted_14_14_20 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_14_18_18 c) (fun h => by cases h; exact refuted_14_18_20 c))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_14_22_13 c) (fun h => by cases h; exact refuted_14_22_14 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_14_29_18 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_14_29_20 c) (fun h => by cases h; exact refuted_14_38_18 c)))))) (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_14_38_20 c) (fun h => by cases h; exact refuted_15_12_19 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_15_13_18 c) (fun h => by cases h; exact refuted_15_13_20 c))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_15_34_18 c) (fun h => by cases h; exact refuted_15_34_20 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_15_37_19 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_16_25_18 c) (fun h => by cases h; exact refuted_16_25_20 c))))) (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_16_35_18 c) (fun h => by cases h; exact refuted_16_35_20 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_16_48_5 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_16_51_4 c) (fun h => by cases h; exact refuted_16_51_6 c)))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_16_52_5 c) (fun h => by cases h; exact refuted_19_12_12 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_19_12_15 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_19_37_12 c) (fun h => by cases h; exact refuted_19_37_15 c)))))))) hm

end TruthMines.SymmetricDesign81163.KernelEngine.Pair1_3
