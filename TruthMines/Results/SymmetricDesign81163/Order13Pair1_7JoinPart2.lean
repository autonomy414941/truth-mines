/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.SymmetricDesign81163.Order13Pair1_7JoinPart1

@[expose] public section

set_option autoImplicit false

/-!
# Orbit Join Refutations (Part 2) for Pair `(1, 7)`

Part 2 of joint `(Row 4, Row 5)` orbit refutations and master pair theorem for `(p₁, p₂) = (1, 7)`.
-/

namespace TruthMines.SymmetricDesign81163.KernelEngine.Pair1_7

open TruthMines.SymmetricDesign81163.KernelEngine

theorem join_14_29_20 : verifyOrbitJoin 14 1 7 29 20 allowR4_14_20 allowR5_14_29 = true := by decide +kernel
theorem refuted_14_29_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 1 7 29 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_29 r4_14_20 join_14_29_20 c

theorem join_14_38_18 : verifyOrbitJoin 14 1 7 38 18 allowR4_14_18 allowR5_14_38 = true := by decide +kernel
theorem refuted_14_38_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 1 7 38 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_38 r4_14_18 join_14_38_18 c

theorem join_14_38_20 : verifyOrbitJoin 14 1 7 38 20 allowR4_14_20 allowR5_14_38 = true := by decide +kernel
theorem refuted_14_38_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 1 7 38 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_38 r4_14_20 join_14_38_20 c

theorem join_15_12_19 : verifyOrbitJoin 15 1 7 12 19 allowR4_15_19 allowR5_15_12 = true := by decide +kernel
theorem refuted_15_12_19 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 1 7 12 19 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_12 r4_15_19 join_15_12_19 c

theorem join_15_13_18 : verifyOrbitJoin 15 1 7 13 18 allowR4_15_18 allowR5_15_13 = true := by decide +kernel
theorem refuted_15_13_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 1 7 13 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_13 r4_15_18 join_15_13_18 c

theorem join_15_13_20 : verifyOrbitJoin 15 1 7 13 20 allowR4_15_20 allowR5_15_13 = true := by decide +kernel
theorem refuted_15_13_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 1 7 13 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_13 r4_15_20 join_15_13_20 c

theorem join_15_34_18 : verifyOrbitJoin 15 1 7 34 18 allowR4_15_18 allowR5_15_34 = true := by decide +kernel
theorem refuted_15_34_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 1 7 34 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_34 r4_15_18 join_15_34_18 c

theorem join_15_34_20 : verifyOrbitJoin 15 1 7 34 20 allowR4_15_20 allowR5_15_34 = true := by decide +kernel
theorem refuted_15_34_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 1 7 34 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_34 r4_15_20 join_15_34_20 c

theorem join_15_37_19 : verifyOrbitJoin 15 1 7 37 19 allowR4_15_19 allowR5_15_37 = true := by decide +kernel
theorem refuted_15_37_19 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 1 7 37 19 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_37 r4_15_19 join_15_37_19 c

theorem join_16_25_18 : verifyOrbitJoin 16 1 7 25 18 allowR4_16_18 allowR5_16_25 = true := by decide +kernel
theorem refuted_16_25_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 16 1 7 25 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_16_25 r4_16_18 join_16_25_18 c

theorem join_16_25_20 : verifyOrbitJoin 16 1 7 25 20 allowR4_16_20 allowR5_16_25 = true := by decide +kernel
theorem refuted_16_25_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 16 1 7 25 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_16_25 r4_16_20 join_16_25_20 c

theorem join_16_35_18 : verifyOrbitJoin 16 1 7 35 18 allowR4_16_18 allowR5_16_35 = true := by decide +kernel
theorem refuted_16_35_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 16 1 7 35 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_16_35 r4_16_18 join_16_35_18 c

theorem join_16_35_20 : verifyOrbitJoin 16 1 7 35 20 allowR4_16_20 allowR5_16_35 = true := by decide +kernel
theorem refuted_16_35_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 16 1 7 35 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_16_35 r4_16_20 join_16_35_20 c

theorem join_16_48_5 : verifyOrbitJoin 16 1 7 48 5 allowR4_16_5 allowR5_16_48 = true := by decide +kernel
theorem refuted_16_48_5 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 16 1 7 48 5 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_16_48 r4_16_5 join_16_48_5 c

theorem join_16_51_4 : verifyOrbitJoin 16 1 7 51 4 allowR4_16_4 allowR5_16_51 = true := by decide +kernel
theorem refuted_16_51_4 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 16 1 7 51 4 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_16_51 r4_16_4 join_16_51_4 c

theorem join_16_51_6 : verifyOrbitJoin 16 1 7 51 6 allowR4_16_6 allowR5_16_51 = true := by decide +kernel
theorem refuted_16_51_6 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 16 1 7 51 6 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_16_51 r4_16_6 join_16_51_6 c

theorem join_16_52_5 : verifyOrbitJoin 16 1 7 52 5 allowR4_16_5 allowR5_16_52 = true := by decide +kernel
theorem refuted_16_52_5 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 16 1 7 52 5 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_16_52 r4_16_5 join_16_52_5 c

theorem join_18_13_12 : verifyOrbitJoin 18 1 7 13 12 allowR4_18_12 allowR5_18_13 = true := by decide +kernel
theorem refuted_18_13_12 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 18 1 7 13 12 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_18_13 r4_18_12 join_18_13_12 c

theorem join_18_13_15 : verifyOrbitJoin 18 1 7 13 15 allowR4_18_15 allowR5_18_13 = true := by decide +kernel
theorem refuted_18_13_15 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 18 1 7 13 15 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_18_13 r4_18_15 join_18_13_15 c

theorem join_18_14_13 : verifyOrbitJoin 18 1 7 14 13 allowR4_18_13 allowR5_18_14 = true := by decide +kernel
theorem refuted_18_14_13 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 18 1 7 14 13 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_18_14 r4_18_13 join_18_14_13 c

theorem join_18_14_14 : verifyOrbitJoin 18 1 7 14 14 allowR4_18_14 allowR5_18_14 = true := by decide +kernel
theorem refuted_18_14_14 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 18 1 7 14 14 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_18_14 r4_18_14 join_18_14_14 c

theorem join_18_18_13 : verifyOrbitJoin 18 1 7 18 13 allowR4_18_13 allowR5_18_18 = true := by decide +kernel
theorem refuted_18_18_13 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 18 1 7 18 13 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_18_18 r4_18_13 join_18_18_13 c

theorem join_18_18_14 : verifyOrbitJoin 18 1 7 18 14 allowR4_18_14 allowR5_18_18 = true := by decide +kernel
theorem refuted_18_18_14 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 18 1 7 18 14 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_18_18 r4_18_14 join_18_18_14 c

theorem join_18_25_11 : verifyOrbitJoin 18 1 7 25 11 allowR4_18_11 allowR5_18_25 = true := by decide +kernel
theorem refuted_18_25_11 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 18 1 7 25 11 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_18_25 r4_18_11 join_18_25_11 c

theorem join_18_25_16 : verifyOrbitJoin 18 1 7 25 16 allowR4_18_16 allowR5_18_25 = true := by decide +kernel
theorem refuted_18_25_16 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 18 1 7 25 16 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_18_25 r4_18_16 join_18_25_16 c

theorem join_18_29_13 : verifyOrbitJoin 18 1 7 29 13 allowR4_18_13 allowR5_18_29 = true := by decide +kernel
theorem refuted_18_29_13 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 18 1 7 29 13 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_18_29 r4_18_13 join_18_29_13 c

theorem join_18_29_14 : verifyOrbitJoin 18 1 7 29 14 allowR4_18_14 allowR5_18_29 = true := by decide +kernel
theorem refuted_18_29_14 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 18 1 7 29 14 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_18_29 r4_18_14 join_18_29_14 c

theorem join_18_34_12 : verifyOrbitJoin 18 1 7 34 12 allowR4_18_12 allowR5_18_34 = true := by decide +kernel
theorem refuted_18_34_12 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 18 1 7 34 12 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_18_34 r4_18_12 join_18_34_12 c

theorem join_18_34_15 : verifyOrbitJoin 18 1 7 34 15 allowR4_18_15 allowR5_18_34 = true := by decide +kernel
theorem refuted_18_34_15 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 18 1 7 34 15 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_18_34 r4_18_15 join_18_34_15 c

theorem join_18_35_11 : verifyOrbitJoin 18 1 7 35 11 allowR4_18_11 allowR5_18_35 = true := by decide +kernel
theorem refuted_18_35_11 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 18 1 7 35 11 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_18_35 r4_18_11 join_18_35_11 c

theorem join_18_35_16 : verifyOrbitJoin 18 1 7 35 16 allowR4_18_16 allowR5_18_35 = true := by decide +kernel
theorem refuted_18_35_16 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 18 1 7 35 16 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_18_35 r4_18_16 join_18_35_16 c

theorem join_18_38_13 : verifyOrbitJoin 18 1 7 38 13 allowR4_18_13 allowR5_18_38 = true := by decide +kernel
theorem refuted_18_38_13 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 18 1 7 38 13 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_18_38 r4_18_13 join_18_38_13 c

theorem join_18_38_14 : verifyOrbitJoin 18 1 7 38 14 allowR4_18_14 allowR5_18_38 = true := by decide +kernel
theorem refuted_18_38_14 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 18 1 7 38 14 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_18_38 r4_18_14 join_18_38_14 c

theorem join_18_42_4 : verifyOrbitJoin 18 1 7 42 4 allowR4_18_4 allowR5_18_42 = true := by decide +kernel
theorem refuted_18_42_4 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 18 1 7 42 4 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_18_42 r4_18_4 join_18_42_4 c

theorem join_18_42_6 : verifyOrbitJoin 18 1 7 42 6 allowR4_18_6 allowR5_18_42 = true := by decide +kernel
theorem refuted_18_42_6 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 18 1 7 42 6 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_18_42 r4_18_6 join_18_42_6 c

theorem join_18_45_4 : verifyOrbitJoin 18 1 7 45 4 allowR4_18_4 allowR5_18_45 = true := by decide +kernel
theorem refuted_18_45_4 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 18 1 7 45 4 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_18_45 r4_18_4 join_18_45_4 c

theorem join_18_45_6 : verifyOrbitJoin 18 1 7 45 6 allowR4_18_6 allowR5_18_45 = true := by decide +kernel
theorem refuted_18_45_6 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 18 1 7 45 6 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_18_45 r4_18_6 join_18_45_6 c

theorem join_19_12_12 : verifyOrbitJoin 19 1 7 12 12 allowR4_19_12 allowR5_19_12 = true := by decide +kernel
theorem refuted_19_12_12 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 19 1 7 12 12 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_19_12 r4_19_12 join_19_12_12 c

theorem join_19_12_15 : verifyOrbitJoin 19 1 7 12 15 allowR4_19_15 allowR5_19_12 = true := by decide +kernel
theorem refuted_19_12_15 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 19 1 7 12 15 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_19_12 r4_19_15 join_19_12_15 c

theorem join_19_37_12 : verifyOrbitJoin 19 1 7 37 12 allowR4_19_12 allowR5_19_37 = true := by decide +kernel
theorem refuted_19_37_12 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 19 1 7 37 12 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_19_37 r4_19_12 join_19_37_12 c

theorem join_19_37_15 : verifyOrbitJoin 19 1 7 37 15 allowR4_19_15 allowR5_19_37 = true := by decide +kernel
theorem refuted_19_37_15 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 19 1 7 37 15 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_19_37 r4_19_15 join_19_37_15 c

theorem join_20_14_13 : verifyOrbitJoin 20 1 7 14 13 allowR4_20_13 allowR5_20_14 = true := by decide +kernel
theorem refuted_20_14_13 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 20 1 7 14 13 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_20_14 r4_20_13 join_20_14_13 c

theorem join_20_14_14 : verifyOrbitJoin 20 1 7 14 14 allowR4_20_14 allowR5_20_14 = true := by decide +kernel
theorem refuted_20_14_14 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 20 1 7 14 14 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_20_14 r4_20_14 join_20_14_14 c

theorem join_20_18_13 : verifyOrbitJoin 20 1 7 18 13 allowR4_20_13 allowR5_20_18 = true := by decide +kernel
theorem refuted_20_18_13 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 20 1 7 18 13 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_20_18 r4_20_13 join_20_18_13 c

theorem join_20_18_14 : verifyOrbitJoin 20 1 7 18 14 allowR4_20_14 allowR5_20_18 = true := by decide +kernel
theorem refuted_20_18_14 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 20 1 7 18 14 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_20_18 r4_20_14 join_20_18_14 c

theorem join_20_29_13 : verifyOrbitJoin 20 1 7 29 13 allowR4_20_13 allowR5_20_29 = true := by decide +kernel
theorem refuted_20_29_13 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 20 1 7 29 13 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_20_29 r4_20_13 join_20_29_13 c

theorem join_20_29_14 : verifyOrbitJoin 20 1 7 29 14 allowR4_20_14 allowR5_20_29 = true := by decide +kernel
theorem refuted_20_29_14 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 20 1 7 29 14 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_20_29 r4_20_14 join_20_29_14 c

theorem join_20_35_11 : verifyOrbitJoin 20 1 7 35 11 allowR4_20_11 allowR5_20_35 = true := by decide +kernel
theorem refuted_20_35_11 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 20 1 7 35 11 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_20_35 r4_20_11 join_20_35_11 c

theorem join_20_35_16 : verifyOrbitJoin 20 1 7 35 16 allowR4_20_16 allowR5_20_35 = true := by decide +kernel
theorem refuted_20_35_16 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 20 1 7 35 16 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_20_35 r4_20_16 join_20_35_16 c

theorem join_20_38_13 : verifyOrbitJoin 20 1 7 38 13 allowR4_20_13 allowR5_20_38 = true := by decide +kernel
theorem refuted_20_38_13 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 20 1 7 38 13 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_20_38 r4_20_13 join_20_38_13 c

theorem join_20_38_14 : verifyOrbitJoin 20 1 7 38 14 allowR4_20_14 allowR5_20_38 = true := by decide +kernel
theorem refuted_20_38_14 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 20 1 7 38 14 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_20_38 r4_20_14 join_20_38_14 c

theorem join_20_45_4 : verifyOrbitJoin 20 1 7 45 4 allowR4_20_4 allowR5_20_45 = true := by decide +kernel
theorem refuted_20_45_4 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 20 1 7 45 4 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_20_45 r4_20_4 join_20_45_4 c

theorem join_20_45_6 : verifyOrbitJoin 20 1 7 45 6 allowR4_20_6 allowR5_20_45 = true := by decide +kernel
theorem refuted_20_45_6 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 20 1 7 45 6 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_20_45 r4_20_6 join_20_45_6 c

def orbitsTree : BTree (Nat × Nat × Nat) :=
  (BTree.branch (BTree.branch (BTree.branch (BTree.branch (BTree.branch (BTree.branch (BTree.leaf (3, 50, 17)) (BTree.branch (BTree.leaf (4, 42, 18)) (BTree.leaf (4, 42, 20)))) (BTree.branch (BTree.leaf (4, 43, 17)) (BTree.branch (BTree.leaf (4, 44, 17)) (BTree.leaf (4, 45, 18))))) (BTree.branch (BTree.branch (BTree.leaf (4, 45, 20)) (BTree.branch (BTree.leaf (4, 51, 11)) (BTree.leaf (4, 51, 16)))) (BTree.branch (BTree.branch (BTree.leaf (5, 48, 11)) (BTree.leaf (5, 48, 16))) (BTree.branch (BTree.leaf (5, 52, 11)) (BTree.leaf (5, 52, 16)))))) (BTree.branch (BTree.branch (BTree.branch (BTree.leaf (6, 42, 18)) (BTree.branch (BTree.leaf (6, 42, 20)) (BTree.leaf (6, 43, 17)))) (BTree.branch (BTree.leaf (6, 44, 17)) (BTree.branch (BTree.leaf (6, 45, 18)) (BTree.leaf (6, 45, 20))))) (BTree.branch (BTree.branch (BTree.leaf (6, 51, 11)) (BTree.branch (BTree.leaf (6, 51, 16)) (BTree.leaf (7, 50, 17)))) (BTree.branch (BTree.branch (BTree.leaf (11, 25, 18)) (BTree.leaf (11, 25, 20))) (BTree.branch (BTree.leaf (11, 35, 18)) (BTree.leaf (11, 35, 20))))))) (BTree.branch (BTree.branch (BTree.branch (BTree.branch (BTree.leaf (11, 48, 5)) (BTree.branch (BTree.leaf (11, 51, 4)) (BTree.leaf (11, 51, 6)))) (BTree.branch (BTree.leaf (11, 52, 5)) (BTree.branch (BTree.leaf (12, 12, 19)) (BTree.leaf (12, 13, 18))))) (BTree.branch (BTree.branch (BTree.leaf (12, 13, 20)) (BTree.branch (BTree.leaf (12, 34, 18)) (BTree.leaf (12, 34, 20)))) (BTree.branch (BTree.branch (BTree.leaf (12, 37, 19)) (BTree.leaf (13, 14, 18))) (BTree.branch (BTree.leaf (13, 14, 20)) (BTree.leaf (13, 18, 18)))))) (BTree.branch (BTree.branch (BTree.branch (BTree.leaf (13, 18, 20)) (BTree.branch (BTree.leaf (13, 22, 13)) (BTree.leaf (13, 22, 14)))) (BTree.branch (BTree.branch (BTree.leaf (13, 29, 18)) (BTree.leaf (13, 29, 20))) (BTree.branch (BTree.leaf (13, 38, 18)) (BTree.leaf (13, 38, 20))))) (BTree.branch (BTree.branch (BTree.leaf (14, 14, 18)) (BTree.branch (BTree.leaf (14, 14, 20)) (BTree.leaf (14, 18, 18)))) (BTree.branch (BTree.branch (BTree.leaf (14, 18, 20)) (BTree.leaf (14, 22, 13))) (BTree.branch (BTree.leaf (14, 22, 14)) (BTree.leaf (14, 29, 18)))))))) (BTree.branch (BTree.branch (BTree.branch (BTree.branch (BTree.branch (BTree.leaf (14, 29, 20)) (BTree.branch (BTree.leaf (14, 38, 18)) (BTree.leaf (14, 38, 20)))) (BTree.branch (BTree.leaf (15, 12, 19)) (BTree.branch (BTree.leaf (15, 13, 18)) (BTree.leaf (15, 13, 20))))) (BTree.branch (BTree.branch (BTree.leaf (15, 34, 18)) (BTree.branch (BTree.leaf (15, 34, 20)) (BTree.leaf (15, 37, 19)))) (BTree.branch (BTree.branch (BTree.leaf (16, 25, 18)) (BTree.leaf (16, 25, 20))) (BTree.branch (BTree.leaf (16, 35, 18)) (BTree.leaf (16, 35, 20)))))) (BTree.branch (BTree.branch (BTree.branch (BTree.leaf (16, 48, 5)) (BTree.branch (BTree.leaf (16, 51, 4)) (BTree.leaf (16, 51, 6)))) (BTree.branch (BTree.leaf (16, 52, 5)) (BTree.branch (BTree.leaf (18, 13, 12)) (BTree.leaf (18, 13, 15))))) (BTree.branch (BTree.branch (BTree.leaf (18, 14, 13)) (BTree.branch (BTree.leaf (18, 14, 14)) (BTree.leaf (18, 18, 13)))) (BTree.branch (BTree.branch (BTree.leaf (18, 18, 14)) (BTree.leaf (18, 25, 11))) (BTree.branch (BTree.leaf (18, 25, 16)) (BTree.leaf (18, 29, 13))))))) (BTree.branch (BTree.branch (BTree.branch (BTree.branch (BTree.leaf (18, 29, 14)) (BTree.branch (BTree.leaf (18, 34, 12)) (BTree.leaf (18, 34, 15)))) (BTree.branch (BTree.leaf (18, 35, 11)) (BTree.branch (BTree.leaf (18, 35, 16)) (BTree.leaf (18, 38, 13))))) (BTree.branch (BTree.branch (BTree.leaf (18, 38, 14)) (BTree.branch (BTree.leaf (18, 42, 4)) (BTree.leaf (18, 42, 6)))) (BTree.branch (BTree.branch (BTree.leaf (18, 45, 4)) (BTree.leaf (18, 45, 6))) (BTree.branch (BTree.leaf (19, 12, 12)) (BTree.leaf (19, 12, 15)))))) (BTree.branch (BTree.branch (BTree.branch (BTree.leaf (19, 37, 12)) (BTree.branch (BTree.leaf (19, 37, 15)) (BTree.leaf (20, 14, 13)))) (BTree.branch (BTree.branch (BTree.leaf (20, 14, 14)) (BTree.leaf (20, 18, 13))) (BTree.branch (BTree.leaf (20, 18, 14)) (BTree.leaf (20, 29, 13))))) (BTree.branch (BTree.branch (BTree.leaf (20, 29, 14)) (BTree.branch (BTree.leaf (20, 35, 11)) (BTree.leaf (20, 35, 16)))) (BTree.branch (BTree.branch (BTree.leaf (20, 38, 13)) (BTree.leaf (20, 38, 14))) (BTree.branch (BTree.leaf (20, 45, 4)) (BTree.leaf (20, 45, 6)))))))))

/-- Refutes every canonical Row-`3` orbit assigned to column pair `(1, 7)`. -/
theorem pair_refuted {i0 j3 i4 : Nat}
    (hm : orbitsTree.Mem (i0, j3, i4))
    (c : OrbitCompletion) : ¬ ValidOrbitCompletion i0 1 7 j3 i4 c :=
  (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_3_50_17 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_4_42_18 c) (fun h => by cases h; exact refuted_4_42_20 c))) (fun h => Or.elim h (fun h => by cases h; exact refuted_4_43_17 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_4_44_17 c) (fun h => by cases h; exact refuted_4_45_18 c)))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_4_45_20 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_4_51_11 c) (fun h => by cases h; exact refuted_4_51_16 c))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_5_48_11 c) (fun h => by cases h; exact refuted_5_48_16 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_5_52_11 c) (fun h => by cases h; exact refuted_5_52_16 c))))) (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_6_42_18 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_6_42_20 c) (fun h => by cases h; exact refuted_6_43_17 c))) (fun h => Or.elim h (fun h => by cases h; exact refuted_6_44_17 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_6_45_18 c) (fun h => by cases h; exact refuted_6_45_20 c)))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_6_51_11 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_6_51_16 c) (fun h => by cases h; exact refuted_7_50_17 c))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_11_25_18 c) (fun h => by cases h; exact refuted_11_25_20 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_11_35_18 c) (fun h => by cases h; exact refuted_11_35_20 c)))))) (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_11_48_5 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_11_51_4 c) (fun h => by cases h; exact refuted_11_51_6 c))) (fun h => Or.elim h (fun h => by cases h; exact refuted_11_52_5 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_12_12_19 c) (fun h => by cases h; exact refuted_12_13_18 c)))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_12_13_20 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_12_34_18 c) (fun h => by cases h; exact refuted_12_34_20 c))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_12_37_19 c) (fun h => by cases h; exact refuted_13_14_18 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_13_14_20 c) (fun h => by cases h; exact refuted_13_18_18 c))))) (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_13_18_20 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_13_22_13 c) (fun h => by cases h; exact refuted_13_22_14 c))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_13_29_18 c) (fun h => by cases h; exact refuted_13_29_20 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_13_38_18 c) (fun h => by cases h; exact refuted_13_38_20 c)))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_14_14_18 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_14_14_20 c) (fun h => by cases h; exact refuted_14_18_18 c))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_14_18_20 c) (fun h => by cases h; exact refuted_14_22_13 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_14_22_14 c) (fun h => by cases h; exact refuted_14_29_18 c))))))) (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_14_29_20 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_14_38_18 c) (fun h => by cases h; exact refuted_14_38_20 c))) (fun h => Or.elim h (fun h => by cases h; exact refuted_15_12_19 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_15_13_18 c) (fun h => by cases h; exact refuted_15_13_20 c)))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_15_34_18 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_15_34_20 c) (fun h => by cases h; exact refuted_15_37_19 c))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_16_25_18 c) (fun h => by cases h; exact refuted_16_25_20 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_16_35_18 c) (fun h => by cases h; exact refuted_16_35_20 c))))) (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_16_48_5 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_16_51_4 c) (fun h => by cases h; exact refuted_16_51_6 c))) (fun h => Or.elim h (fun h => by cases h; exact refuted_16_52_5 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_18_13_12 c) (fun h => by cases h; exact refuted_18_13_15 c)))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_18_14_13 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_18_14_14 c) (fun h => by cases h; exact refuted_18_18_13 c))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_18_18_14 c) (fun h => by cases h; exact refuted_18_25_11 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_18_25_16 c) (fun h => by cases h; exact refuted_18_29_13 c)))))) (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_18_29_14 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_18_34_12 c) (fun h => by cases h; exact refuted_18_34_15 c))) (fun h => Or.elim h (fun h => by cases h; exact refuted_18_35_11 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_18_35_16 c) (fun h => by cases h; exact refuted_18_38_13 c)))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_18_38_14 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_18_42_4 c) (fun h => by cases h; exact refuted_18_42_6 c))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_18_45_4 c) (fun h => by cases h; exact refuted_18_45_6 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_19_12_12 c) (fun h => by cases h; exact refuted_19_12_15 c))))) (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_19_37_12 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_19_37_15 c) (fun h => by cases h; exact refuted_20_14_13 c))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_20_14_14 c) (fun h => by cases h; exact refuted_20_18_13 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_20_18_14 c) (fun h => by cases h; exact refuted_20_29_13 c)))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_20_29_14 c) (fun h => Or.elim h (fun h => by cases h; exact refuted_20_35_11 c) (fun h => by cases h; exact refuted_20_35_16 c))) (fun h => Or.elim h (fun h => Or.elim h (fun h => by cases h; exact refuted_20_38_13 c) (fun h => by cases h; exact refuted_20_38_14 c)) (fun h => Or.elim h (fun h => by cases h; exact refuted_20_45_4 c) (fun h => by cases h; exact refuted_20_45_6 c)))))))) hm

end TruthMines.SymmetricDesign81163.KernelEngine.Pair1_7
