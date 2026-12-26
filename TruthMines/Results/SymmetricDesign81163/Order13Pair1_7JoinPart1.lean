/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.SymmetricDesign81163.Order13Pair1_7Row5Part1
public import TruthMines.Results.SymmetricDesign81163.Order13Pair1_7Row5Part2
public import TruthMines.Results.SymmetricDesign81163.Order13Pair1_7Row4Part1
public import TruthMines.Results.SymmetricDesign81163.Order13Pair1_7Row4Part2
public import TruthMines.Results.SymmetricDesign81163.Order13Pair1_7Row4Part3

@[expose] public section

set_option autoImplicit false

/-!
# Orbit Join Refutations (Part 1) for Pair `(1, 7)`

Part 1 of joint `(Row 4, Row 5)` orbit refutations for `(p₁, p₂) = (1, 7)`.
-/

namespace TruthMines.SymmetricDesign81163.KernelEngine.Pair1_7

open TruthMines.SymmetricDesign81163.KernelEngine

theorem join_3_50_17 : verifyOrbitJoin 3 1 7 50 17 allowR4_3_17 allowR5_3_50 = true := by decide +kernel
theorem refuted_3_50_17 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 3 1 7 50 17 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_3_50 r4_3_17 join_3_50_17 c

theorem join_4_42_18 : verifyOrbitJoin 4 1 7 42 18 allowR4_4_18 allowR5_4_42 = true := by decide +kernel
theorem refuted_4_42_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 4 1 7 42 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_4_42 r4_4_18 join_4_42_18 c

theorem join_4_42_20 : verifyOrbitJoin 4 1 7 42 20 allowR4_4_20 allowR5_4_42 = true := by decide +kernel
theorem refuted_4_42_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 4 1 7 42 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_4_42 r4_4_20 join_4_42_20 c

theorem join_4_43_17 : verifyOrbitJoin 4 1 7 43 17 allowR4_4_17 allowR5_4_43 = true := by decide +kernel
theorem refuted_4_43_17 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 4 1 7 43 17 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_4_43 r4_4_17 join_4_43_17 c

theorem join_4_44_17 : verifyOrbitJoin 4 1 7 44 17 allowR4_4_17 allowR5_4_44 = true := by decide +kernel
theorem refuted_4_44_17 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 4 1 7 44 17 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_4_44 r4_4_17 join_4_44_17 c

theorem join_4_45_18 : verifyOrbitJoin 4 1 7 45 18 allowR4_4_18 allowR5_4_45 = true := by decide +kernel
theorem refuted_4_45_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 4 1 7 45 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_4_45 r4_4_18 join_4_45_18 c

theorem join_4_45_20 : verifyOrbitJoin 4 1 7 45 20 allowR4_4_20 allowR5_4_45 = true := by decide +kernel
theorem refuted_4_45_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 4 1 7 45 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_4_45 r4_4_20 join_4_45_20 c

theorem join_4_51_11 : verifyOrbitJoin 4 1 7 51 11 allowR4_4_11 allowR5_4_51 = true := by decide +kernel
theorem refuted_4_51_11 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 4 1 7 51 11 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_4_51 r4_4_11 join_4_51_11 c

theorem join_4_51_16 : verifyOrbitJoin 4 1 7 51 16 allowR4_4_16 allowR5_4_51 = true := by decide +kernel
theorem refuted_4_51_16 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 4 1 7 51 16 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_4_51 r4_4_16 join_4_51_16 c

theorem join_5_48_11 : verifyOrbitJoin 5 1 7 48 11 allowR4_5_11 allowR5_5_48 = true := by decide +kernel
theorem refuted_5_48_11 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 5 1 7 48 11 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_5_48 r4_5_11 join_5_48_11 c

theorem join_5_48_16 : verifyOrbitJoin 5 1 7 48 16 allowR4_5_16 allowR5_5_48 = true := by decide +kernel
theorem refuted_5_48_16 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 5 1 7 48 16 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_5_48 r4_5_16 join_5_48_16 c

theorem join_5_52_11 : verifyOrbitJoin 5 1 7 52 11 allowR4_5_11 allowR5_5_52 = true := by decide +kernel
theorem refuted_5_52_11 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 5 1 7 52 11 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_5_52 r4_5_11 join_5_52_11 c

theorem join_5_52_16 : verifyOrbitJoin 5 1 7 52 16 allowR4_5_16 allowR5_5_52 = true := by decide +kernel
theorem refuted_5_52_16 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 5 1 7 52 16 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_5_52 r4_5_16 join_5_52_16 c

theorem join_6_42_18 : verifyOrbitJoin 6 1 7 42 18 allowR4_6_18 allowR5_6_42 = true := by decide +kernel
theorem refuted_6_42_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 6 1 7 42 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_6_42 r4_6_18 join_6_42_18 c

theorem join_6_42_20 : verifyOrbitJoin 6 1 7 42 20 allowR4_6_20 allowR5_6_42 = true := by decide +kernel
theorem refuted_6_42_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 6 1 7 42 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_6_42 r4_6_20 join_6_42_20 c

theorem join_6_43_17 : verifyOrbitJoin 6 1 7 43 17 allowR4_6_17 allowR5_6_43 = true := by decide +kernel
theorem refuted_6_43_17 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 6 1 7 43 17 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_6_43 r4_6_17 join_6_43_17 c

theorem join_6_44_17 : verifyOrbitJoin 6 1 7 44 17 allowR4_6_17 allowR5_6_44 = true := by decide +kernel
theorem refuted_6_44_17 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 6 1 7 44 17 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_6_44 r4_6_17 join_6_44_17 c

theorem join_6_45_18 : verifyOrbitJoin 6 1 7 45 18 allowR4_6_18 allowR5_6_45 = true := by decide +kernel
theorem refuted_6_45_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 6 1 7 45 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_6_45 r4_6_18 join_6_45_18 c

theorem join_6_45_20 : verifyOrbitJoin 6 1 7 45 20 allowR4_6_20 allowR5_6_45 = true := by decide +kernel
theorem refuted_6_45_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 6 1 7 45 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_6_45 r4_6_20 join_6_45_20 c

theorem join_6_51_11 : verifyOrbitJoin 6 1 7 51 11 allowR4_6_11 allowR5_6_51 = true := by decide +kernel
theorem refuted_6_51_11 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 6 1 7 51 11 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_6_51 r4_6_11 join_6_51_11 c

theorem join_6_51_16 : verifyOrbitJoin 6 1 7 51 16 allowR4_6_16 allowR5_6_51 = true := by decide +kernel
theorem refuted_6_51_16 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 6 1 7 51 16 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_6_51 r4_6_16 join_6_51_16 c

theorem join_7_50_17 : verifyOrbitJoin 7 1 7 50 17 allowR4_7_17 allowR5_7_50 = true := by decide +kernel
theorem refuted_7_50_17 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 7 1 7 50 17 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_7_50 r4_7_17 join_7_50_17 c

theorem join_11_25_18 : verifyOrbitJoin 11 1 7 25 18 allowR4_11_18 allowR5_11_25 = true := by decide +kernel
theorem refuted_11_25_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 11 1 7 25 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_11_25 r4_11_18 join_11_25_18 c

theorem join_11_25_20 : verifyOrbitJoin 11 1 7 25 20 allowR4_11_20 allowR5_11_25 = true := by decide +kernel
theorem refuted_11_25_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 11 1 7 25 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_11_25 r4_11_20 join_11_25_20 c

theorem join_11_35_18 : verifyOrbitJoin 11 1 7 35 18 allowR4_11_18 allowR5_11_35 = true := by decide +kernel
theorem refuted_11_35_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 11 1 7 35 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_11_35 r4_11_18 join_11_35_18 c

theorem join_11_35_20 : verifyOrbitJoin 11 1 7 35 20 allowR4_11_20 allowR5_11_35 = true := by decide +kernel
theorem refuted_11_35_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 11 1 7 35 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_11_35 r4_11_20 join_11_35_20 c

theorem join_11_48_5 : verifyOrbitJoin 11 1 7 48 5 allowR4_11_5 allowR5_11_48 = true := by decide +kernel
theorem refuted_11_48_5 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 11 1 7 48 5 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_11_48 r4_11_5 join_11_48_5 c

theorem join_11_51_4 : verifyOrbitJoin 11 1 7 51 4 allowR4_11_4 allowR5_11_51 = true := by decide +kernel
theorem refuted_11_51_4 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 11 1 7 51 4 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_11_51 r4_11_4 join_11_51_4 c

theorem join_11_51_6 : verifyOrbitJoin 11 1 7 51 6 allowR4_11_6 allowR5_11_51 = true := by decide +kernel
theorem refuted_11_51_6 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 11 1 7 51 6 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_11_51 r4_11_6 join_11_51_6 c

theorem join_11_52_5 : verifyOrbitJoin 11 1 7 52 5 allowR4_11_5 allowR5_11_52 = true := by decide +kernel
theorem refuted_11_52_5 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 11 1 7 52 5 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_11_52 r4_11_5 join_11_52_5 c

theorem join_12_12_19 : verifyOrbitJoin 12 1 7 12 19 allowR4_12_19 allowR5_12_12 = true := by decide +kernel
theorem refuted_12_12_19 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 12 1 7 12 19 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_12_12 r4_12_19 join_12_12_19 c

theorem join_12_13_18 : verifyOrbitJoin 12 1 7 13 18 allowR4_12_18 allowR5_12_13 = true := by decide +kernel
theorem refuted_12_13_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 12 1 7 13 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_12_13 r4_12_18 join_12_13_18 c

theorem join_12_13_20 : verifyOrbitJoin 12 1 7 13 20 allowR4_12_20 allowR5_12_13 = true := by decide +kernel
theorem refuted_12_13_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 12 1 7 13 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_12_13 r4_12_20 join_12_13_20 c

theorem join_12_34_18 : verifyOrbitJoin 12 1 7 34 18 allowR4_12_18 allowR5_12_34 = true := by decide +kernel
theorem refuted_12_34_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 12 1 7 34 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_12_34 r4_12_18 join_12_34_18 c

theorem join_12_34_20 : verifyOrbitJoin 12 1 7 34 20 allowR4_12_20 allowR5_12_34 = true := by decide +kernel
theorem refuted_12_34_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 12 1 7 34 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_12_34 r4_12_20 join_12_34_20 c

theorem join_12_37_19 : verifyOrbitJoin 12 1 7 37 19 allowR4_12_19 allowR5_12_37 = true := by decide +kernel
theorem refuted_12_37_19 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 12 1 7 37 19 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_12_37 r4_12_19 join_12_37_19 c

theorem join_13_14_18 : verifyOrbitJoin 13 1 7 14 18 allowR4_13_18 allowR5_13_14 = true := by decide +kernel
theorem refuted_13_14_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 1 7 14 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_14 r4_13_18 join_13_14_18 c

theorem join_13_14_20 : verifyOrbitJoin 13 1 7 14 20 allowR4_13_20 allowR5_13_14 = true := by decide +kernel
theorem refuted_13_14_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 1 7 14 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_14 r4_13_20 join_13_14_20 c

theorem join_13_18_18 : verifyOrbitJoin 13 1 7 18 18 allowR4_13_18 allowR5_13_18 = true := by decide +kernel
theorem refuted_13_18_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 1 7 18 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_18 r4_13_18 join_13_18_18 c

theorem join_13_18_20 : verifyOrbitJoin 13 1 7 18 20 allowR4_13_20 allowR5_13_18 = true := by decide +kernel
theorem refuted_13_18_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 1 7 18 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_18 r4_13_20 join_13_18_20 c

theorem join_13_22_13 : verifyOrbitJoin 13 1 7 22 13 allowR4_13_13 allowR5_13_22 = true := by decide +kernel
theorem refuted_13_22_13 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 1 7 22 13 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_22 r4_13_13 join_13_22_13 c

theorem join_13_22_14 : verifyOrbitJoin 13 1 7 22 14 allowR4_13_14 allowR5_13_22 = true := by decide +kernel
theorem refuted_13_22_14 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 1 7 22 14 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_22 r4_13_14 join_13_22_14 c

theorem join_13_29_18 : verifyOrbitJoin 13 1 7 29 18 allowR4_13_18 allowR5_13_29 = true := by decide +kernel
theorem refuted_13_29_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 1 7 29 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_29 r4_13_18 join_13_29_18 c

theorem join_13_29_20 : verifyOrbitJoin 13 1 7 29 20 allowR4_13_20 allowR5_13_29 = true := by decide +kernel
theorem refuted_13_29_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 1 7 29 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_29 r4_13_20 join_13_29_20 c

theorem join_13_38_18 : verifyOrbitJoin 13 1 7 38 18 allowR4_13_18 allowR5_13_38 = true := by decide +kernel
theorem refuted_13_38_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 1 7 38 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_38 r4_13_18 join_13_38_18 c

theorem join_13_38_20 : verifyOrbitJoin 13 1 7 38 20 allowR4_13_20 allowR5_13_38 = true := by decide +kernel
theorem refuted_13_38_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 1 7 38 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_38 r4_13_20 join_13_38_20 c

theorem join_14_14_18 : verifyOrbitJoin 14 1 7 14 18 allowR4_14_18 allowR5_14_14 = true := by decide +kernel
theorem refuted_14_14_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 1 7 14 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_14 r4_14_18 join_14_14_18 c

theorem join_14_14_20 : verifyOrbitJoin 14 1 7 14 20 allowR4_14_20 allowR5_14_14 = true := by decide +kernel
theorem refuted_14_14_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 1 7 14 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_14 r4_14_20 join_14_14_20 c

theorem join_14_18_18 : verifyOrbitJoin 14 1 7 18 18 allowR4_14_18 allowR5_14_18 = true := by decide +kernel
theorem refuted_14_18_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 1 7 18 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_18 r4_14_18 join_14_18_18 c

theorem join_14_18_20 : verifyOrbitJoin 14 1 7 18 20 allowR4_14_20 allowR5_14_18 = true := by decide +kernel
theorem refuted_14_18_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 1 7 18 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_18 r4_14_20 join_14_18_20 c

theorem join_14_22_13 : verifyOrbitJoin 14 1 7 22 13 allowR4_14_13 allowR5_14_22 = true := by decide +kernel
theorem refuted_14_22_13 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 1 7 22 13 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_22 r4_14_13 join_14_22_13 c

theorem join_14_22_14 : verifyOrbitJoin 14 1 7 22 14 allowR4_14_14 allowR5_14_22 = true := by decide +kernel
theorem refuted_14_22_14 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 1 7 22 14 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_22 r4_14_14 join_14_22_14 c

theorem join_14_29_18 : verifyOrbitJoin 14 1 7 29 18 allowR4_14_18 allowR5_14_29 = true := by decide +kernel
theorem refuted_14_29_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 14 1 7 29 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_14_29 r4_14_18 join_14_29_18 c

end TruthMines.SymmetricDesign81163.KernelEngine.Pair1_7
