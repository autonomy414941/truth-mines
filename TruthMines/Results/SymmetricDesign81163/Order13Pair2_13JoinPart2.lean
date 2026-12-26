/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.SymmetricDesign81163.Order13Pair2_13Row5Part1
public import TruthMines.Results.SymmetricDesign81163.Order13Pair2_13Row5Part2
public import TruthMines.Results.SymmetricDesign81163.Order13Pair2_13Row4Part1
public import TruthMines.Results.SymmetricDesign81163.Order13Pair2_13Row4Part2

@[expose] public section

set_option autoImplicit false

/-!
# Orbit Join Refutations (Part 2) for Pair `(2, 13)`

Part 2 of joint `(Row 4, Row 5)` orbit refutations for `(p₁, p₂) = (2, 13)`.
-/

namespace TruthMines.SymmetricDesign81163.KernelEngine.Pair2_13

open TruthMines.SymmetricDesign81163.KernelEngine

private theorem verifyOrbitJoin_append (i0 p1 p2 j3 i4 : Nat) (xs ys allow5 : List Nat)
    (hx : verifyOrbitJoin i0 p1 p2 j3 i4 xs allow5 = true)
    (hy : verifyOrbitJoin i0 p1 p2 j3 i4 ys allow5 = true) :
    verifyOrbitJoin i0 p1 p2 j3 i4 (xs ++ ys) allow5 = true := by
  unfold verifyOrbitJoin at hx hy ⊢
  rw [List.all_append]
  exact Bool.and_eq_true_iff.2 ⟨hx, hy⟩

private def listEqBool (xs ys : List Nat) : Bool := xs == ys

private theorem eq_of_listEqBool {xs ys : List Nat} (h : listEqBool xs ys = true) : xs = ys := by
  unfold listEqBool at h
  exact LawfulBEq.eq_of_beq h


theorem join_8_35_16 : verifyOrbitJoin 8 2 13 35 16 allowR4_8_16 allowR5_8_35 = true := by decide +kernel
theorem refuted_8_35_16 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 8 2 13 35 16 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_8_35 r4_8_16 join_8_35_16 c

theorem join_8_38_13 : verifyOrbitJoin 8 2 13 38 13 allowR4_8_13 allowR5_8_38 = true := by decide +kernel
theorem refuted_8_38_13 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 8 2 13 38 13 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_8_38 r4_8_13 join_8_38_13 c

theorem join_8_38_14 : verifyOrbitJoin 8 2 13 38 14 allowR4_8_14 allowR5_8_38 = true := by decide +kernel
theorem refuted_8_38_14 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 8 2 13 38 14 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_8_38 r4_8_14 join_8_38_14 c

theorem join_8_45_4 : verifyOrbitJoin 8 2 13 45 4 allowR4_8_4 allowR5_8_45 = true := by decide +kernel
theorem refuted_8_45_4 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 8 2 13 45 4 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_8_45 r4_8_4 join_8_45_4 c

theorem join_8_45_6 : verifyOrbitJoin 8 2 13 45 6 allowR4_8_6 allowR5_8_45 = true := by decide +kernel
theorem refuted_8_45_6 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 8 2 13 45 6 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_8_45 r4_8_6 join_8_45_6 c

theorem join_9_20_13 : verifyOrbitJoin 9 2 13 20 13 allowR4_9_13 allowR5_9_20 = true := by decide +kernel
theorem refuted_9_20_13 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 9 2 13 20 13 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_9_20 r4_9_13 join_9_20_13 c

theorem join_9_20_14 : verifyOrbitJoin 9 2 13 20 14 allowR4_9_14 allowR5_9_20 = true := by decide +kernel
theorem refuted_9_20_14 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 9 2 13 20 14 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_9_20 r4_9_14 join_9_20_14 c

theorem join_9_26_12 : verifyOrbitJoin 9 2 13 26 12 allowR4_9_12 allowR5_9_26 = true := by decide +kernel
theorem refuted_9_26_12 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 9 2 13 26 12 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_9_26 r4_9_12 join_9_26_12 c

theorem join_9_26_15 : verifyOrbitJoin 9 2 13 26 15 allowR4_9_15 allowR5_9_26 = true := by decide +kernel
theorem refuted_9_26_15 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 9 2 13 26 15 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_9_26 r4_9_15 join_9_26_15 c

theorem join_9_32_12 : verifyOrbitJoin 9 2 13 32 12 allowR4_9_12 allowR5_9_32 = true := by decide +kernel
theorem refuted_9_32_12 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 9 2 13 32 12 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_9_32 r4_9_12 join_9_32_12 c

theorem join_9_32_15 : verifyOrbitJoin 9 2 13 32 15 allowR4_9_15 allowR5_9_32 = true := by decide +kernel
theorem refuted_9_32_15 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 9 2 13 32 15 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_9_32 r4_9_15 join_9_32_15 c

theorem join_9_33_13 : verifyOrbitJoin 9 2 13 33 13 allowR4_9_13 allowR5_9_33 = true := by decide +kernel
theorem refuted_9_33_13 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 9 2 13 33 13 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_9_33 r4_9_13 join_9_33_13 c

theorem join_9_33_14 : verifyOrbitJoin 9 2 13 33 14 allowR4_9_14 allowR5_9_33 = true := by decide +kernel
theorem refuted_9_33_14 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 9 2 13 33 14 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_9_33 r4_9_14 join_9_33_14 c

theorem join_9_48_4 : verifyOrbitJoin 9 2 13 48 4 allowR4_9_4 allowR5_9_48 = true := by decide +kernel
theorem refuted_9_48_4 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 9 2 13 48 4 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_9_48 r4_9_4 join_9_48_4 c

theorem join_9_48_6 : verifyOrbitJoin 9 2 13 48 6 allowR4_9_6 allowR5_9_48 = true := by decide +kernel
theorem refuted_9_48_6 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 9 2 13 48 6 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_9_48 r4_9_6 join_9_48_6 c

theorem join_9_52_4 : verifyOrbitJoin 9 2 13 52 4 allowR4_9_4 allowR5_9_52 = true := by decide +kernel
theorem refuted_9_52_4 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 9 2 13 52 4 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_9_52 r4_9_4 join_9_52_4 c

theorem join_9_52_6 : verifyOrbitJoin 9 2 13 52 6 allowR4_9_6 allowR5_9_52 = true := by decide +kernel
theorem refuted_9_52_6 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 9 2 13 52 6 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_9_52 r4_9_6 join_9_52_6 c

theorem join_10_24_17 : verifyOrbitJoin 10 2 13 24 17 allowR4_10_17 allowR5_10_24 = true := by decide +kernel
theorem refuted_10_24_17 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 10 2 13 24 17 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_10_24 r4_10_17 join_10_24_17 c

theorem join_13_2_18 : verifyOrbitJoin 13 2 13 2 18 allowR4_13_18 allowR5_13_2 = true := by decide +kernel
theorem refuted_13_2_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 2 13 2 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_2 r4_13_18 join_13_2_18 c

theorem join_13_2_20 : verifyOrbitJoin 13 2 13 2 20 allowR4_13_20 allowR5_13_2 = true := by decide +kernel
theorem refuted_13_2_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 2 13 2 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_2 r4_13_20 join_13_2_20 c

private def join_13_14_2_s0 : List Nat := [164852765286, 164846211711, 104854280816, 130624084592, 104853494387, 130623298163, 97877879909, 140827552869, 97871326334]
private def join_13_14_2_s1 : List Nat := [140820999294, 89450904594, 89393757420, 29724081170, 64083819538, 12552075820, 81271552556, 158544000100, 175723869284]
private def join_13_14_2_s2 : List Nat := [115591182957, 124181117549, 115590921325, 124180855917, 115591181424, 124181116016, 115590134896, 124180069488, 115590919281]
private def join_13_14_2_s3 : List Nat := [124180853873, 115590134385, 124180068977, 158537446525, 175717315709, 29666933996, 64026672364, 12493880074, 81213356810]
private def join_13_14_2_s4 : List Nat := [107268353131, 133038156907, 107268090988, 133037894764, 107705291797, 133475095573, 107648144623, 133417948399, 99215565420]
private def join_13_14_2_s5 : List Nat := [142165238380, 99215303277, 142164976237, 30932038162, 65291776530, 13759771691, 82479248427, 159750912608, 176930781792]
private def join_13_14_2_s6 : List Nat := [116798878828, 125388813420, 116798093932, 125388028524, 116798878317, 125388812909, 116797831789, 125387766381, 116798091888]
private def join_13_14_2_s7 : List Nat := [125388026480, 116797830256, 125387764848, 159744359033, 176924228217, 30874890988, 65234629356, 13701575945, 82421052681]
private def join_13_14_2_s8 : List Nat := [48388221484, 48330025738, 40027120751, 57206989935, 40026072179, 57205941363, 40468019751, 57647888935, 40409824005]
private def join_13_14_2_s9 : List Nat := [57589693189, 40563723375, 57743592559, 40562936946, 57742806130, 101228523112, 144178196072, 101227474540, 144177147500]
private theorem join_13_14_2_split : allowR4_13_2 = join_13_14_2_s0 ++ (join_13_14_2_s1 ++ (join_13_14_2_s2 ++ (join_13_14_2_s3 ++ (join_13_14_2_s4 ++ (join_13_14_2_s5 ++ (join_13_14_2_s6 ++ (join_13_14_2_s7 ++ (join_13_14_2_s8 ++ (join_13_14_2_s9))))))))) := eq_of_listEqBool (by decide +kernel)
private theorem join_13_14_2_slice_0 : verifyOrbitJoin 13 2 13 14 2 join_13_14_2_s0 allowR5_13_14 = true := by decide +kernel
private theorem join_13_14_2_slice_1 : verifyOrbitJoin 13 2 13 14 2 join_13_14_2_s1 allowR5_13_14 = true := by decide +kernel
private theorem join_13_14_2_slice_2 : verifyOrbitJoin 13 2 13 14 2 join_13_14_2_s2 allowR5_13_14 = true := by decide +kernel
private theorem join_13_14_2_slice_3 : verifyOrbitJoin 13 2 13 14 2 join_13_14_2_s3 allowR5_13_14 = true := by decide +kernel
private theorem join_13_14_2_slice_4 : verifyOrbitJoin 13 2 13 14 2 join_13_14_2_s4 allowR5_13_14 = true := by decide +kernel
private theorem join_13_14_2_slice_5 : verifyOrbitJoin 13 2 13 14 2 join_13_14_2_s5 allowR5_13_14 = true := by decide +kernel
private theorem join_13_14_2_slice_6 : verifyOrbitJoin 13 2 13 14 2 join_13_14_2_s6 allowR5_13_14 = true := by decide +kernel
private theorem join_13_14_2_slice_7 : verifyOrbitJoin 13 2 13 14 2 join_13_14_2_s7 allowR5_13_14 = true := by decide +kernel
private theorem join_13_14_2_slice_8 : verifyOrbitJoin 13 2 13 14 2 join_13_14_2_s8 allowR5_13_14 = true := by decide +kernel
private theorem join_13_14_2_slice_9 : verifyOrbitJoin 13 2 13 14 2 join_13_14_2_s9 allowR5_13_14 = true := by decide +kernel
theorem join_13_14_2 : verifyOrbitJoin 13 2 13 14 2 allowR4_13_2 allowR5_13_14 = true := by
  rw [join_13_14_2_split]
  exact (verifyOrbitJoin_append 13 2 13 14 2 join_13_14_2_s0 _ allowR5_13_14 join_13_14_2_slice_0 (verifyOrbitJoin_append 13 2 13 14 2 join_13_14_2_s1 _ allowR5_13_14 join_13_14_2_slice_1 (verifyOrbitJoin_append 13 2 13 14 2 join_13_14_2_s2 _ allowR5_13_14 join_13_14_2_slice_2 (verifyOrbitJoin_append 13 2 13 14 2 join_13_14_2_s3 _ allowR5_13_14 join_13_14_2_slice_3 (verifyOrbitJoin_append 13 2 13 14 2 join_13_14_2_s4 _ allowR5_13_14 join_13_14_2_slice_4 (verifyOrbitJoin_append 13 2 13 14 2 join_13_14_2_s5 _ allowR5_13_14 join_13_14_2_slice_5 (verifyOrbitJoin_append 13 2 13 14 2 join_13_14_2_s6 _ allowR5_13_14 join_13_14_2_slice_6 (verifyOrbitJoin_append 13 2 13 14 2 join_13_14_2_s7 _ allowR5_13_14 join_13_14_2_slice_7 (verifyOrbitJoin_append 13 2 13 14 2 join_13_14_2_s8 _ allowR5_13_14 join_13_14_2_slice_8 join_13_14_2_slice_9)))))))))
theorem refuted_13_14_2 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 2 13 14 2 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_14 r4_13_2 join_13_14_2 c

private def join_13_14_8_s0 : List Nat := [29725129238, 64084867606, 12552862767, 81272339503, 158544003684, 175723872868, 115591969904, 124181904496, 115591185008]
private def join_13_14_8_s1 : List Nat := [124181119600, 115591969393, 124181903985, 115590922865, 124180857457, 115591182964, 124181117556, 115590921332, 124180855924]
private def join_13_14_8_s2 : List Nat := [158537450109, 175717319293, 29667982064, 64027720432, 12494667021, 81214143757, 22328998512, 73868606064, 22309599930]
private def join_13_14_8_s3 : List Nat := [73849207482]
private theorem join_13_14_8_split : allowR4_13_8 = join_13_14_8_s0 ++ (join_13_14_8_s1 ++ (join_13_14_8_s2 ++ (join_13_14_8_s3))) := eq_of_listEqBool (by decide +kernel)
private theorem join_13_14_8_slice_0 : verifyOrbitJoin 13 2 13 14 8 join_13_14_8_s0 allowR5_13_14 = true := by decide +kernel
private theorem join_13_14_8_slice_1 : verifyOrbitJoin 13 2 13 14 8 join_13_14_8_s1 allowR5_13_14 = true := by decide +kernel
private theorem join_13_14_8_slice_2 : verifyOrbitJoin 13 2 13 14 8 join_13_14_8_s2 allowR5_13_14 = true := by decide +kernel
private theorem join_13_14_8_slice_3 : verifyOrbitJoin 13 2 13 14 8 join_13_14_8_s3 allowR5_13_14 = true := by decide +kernel
theorem join_13_14_8 : verifyOrbitJoin 13 2 13 14 8 allowR4_13_8 allowR5_13_14 = true := by
  rw [join_13_14_8_split]
  exact (verifyOrbitJoin_append 13 2 13 14 8 join_13_14_8_s0 _ allowR5_13_14 join_13_14_8_slice_0 (verifyOrbitJoin_append 13 2 13 14 8 join_13_14_8_s1 _ allowR5_13_14 join_13_14_8_slice_1 (verifyOrbitJoin_append 13 2 13 14 8 join_13_14_8_s2 _ allowR5_13_14 join_13_14_8_slice_2 join_13_14_8_slice_3)))
theorem refuted_13_14_8 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 2 13 14 8 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_14 r4_13_8 join_13_14_8 c

theorem join_13_15_3 : verifyOrbitJoin 13 2 13 15 3 allowR4_13_3 allowR5_13_15 = true := by decide +kernel
theorem refuted_13_15_3 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 2 13 15 3 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_15 r4_13_3 join_13_15_3 c

theorem join_13_15_7 : verifyOrbitJoin 13 2 13 15 7 allowR4_13_7 allowR5_13_15 = true := by decide +kernel
theorem refuted_13_15_7 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 2 13 15 7 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_15 r4_13_7 join_13_15_7 c

private def join_13_18_2_s0 : List Nat := [164852765286, 164846211711, 104854280816, 130624084592, 104853494387, 130623298163, 97877879909, 140827552869, 97871326334, 140820999294, 89450904594, 89393757420, 29724081170, 64083819538, 12552075820]
private def join_13_18_2_s1 : List Nat := [81271552556, 158544000100, 175723869284, 115591182957, 124181117549, 115590921325, 124180855917, 115591181424, 124181116016, 115590134896, 124180069488, 115590919281, 124180853873, 115590134385, 124180068977]
private def join_13_18_2_s2 : List Nat := [158537446525, 175717315709, 29666933996, 64026672364, 12493880074, 81213356810, 107268353131, 133038156907, 107268090988, 133037894764, 107705291797, 133475095573, 107648144623, 133417948399, 99215565420]
private def join_13_18_2_s3 : List Nat := [142165238380, 99215303277, 142164976237, 30932038162, 65291776530, 13759771691, 82479248427, 159750912608, 176930781792, 116798878828, 125388813420, 116798093932, 125388028524, 116798878317, 125388812909]
private def join_13_18_2_s4 : List Nat := [116797831789, 125387766381, 116798091888, 125388026480, 116797830256, 125387764848, 159744359033, 176924228217, 30874890988, 65234629356, 13701575945, 82421052681, 48388221484, 48330025738, 40027120751]
private def join_13_18_2_s5 : List Nat := [57206989935, 40026072179, 57205941363, 40468019751, 57647888935, 40409824005, 57589693189, 40563723375, 57743592559, 40562936946, 57742806130, 101228523112, 144178196072, 101227474540, 144177147500]
private theorem join_13_18_2_split : allowR4_13_2 = join_13_18_2_s0 ++ (join_13_18_2_s1 ++ (join_13_18_2_s2 ++ (join_13_18_2_s3 ++ (join_13_18_2_s4 ++ (join_13_18_2_s5))))) := eq_of_listEqBool (by decide +kernel)
private theorem join_13_18_2_slice_0 : verifyOrbitJoin 13 2 13 18 2 join_13_18_2_s0 allowR5_13_18 = true := by decide +kernel
private theorem join_13_18_2_slice_1 : verifyOrbitJoin 13 2 13 18 2 join_13_18_2_s1 allowR5_13_18 = true := by decide +kernel
private theorem join_13_18_2_slice_2 : verifyOrbitJoin 13 2 13 18 2 join_13_18_2_s2 allowR5_13_18 = true := by decide +kernel
private theorem join_13_18_2_slice_3 : verifyOrbitJoin 13 2 13 18 2 join_13_18_2_s3 allowR5_13_18 = true := by decide +kernel
private theorem join_13_18_2_slice_4 : verifyOrbitJoin 13 2 13 18 2 join_13_18_2_s4 allowR5_13_18 = true := by decide +kernel
private theorem join_13_18_2_slice_5 : verifyOrbitJoin 13 2 13 18 2 join_13_18_2_s5 allowR5_13_18 = true := by decide +kernel
theorem join_13_18_2 : verifyOrbitJoin 13 2 13 18 2 allowR4_13_2 allowR5_13_18 = true := by
  rw [join_13_18_2_split]
  exact (verifyOrbitJoin_append 13 2 13 18 2 join_13_18_2_s0 _ allowR5_13_18 join_13_18_2_slice_0 (verifyOrbitJoin_append 13 2 13 18 2 join_13_18_2_s1 _ allowR5_13_18 join_13_18_2_slice_1 (verifyOrbitJoin_append 13 2 13 18 2 join_13_18_2_s2 _ allowR5_13_18 join_13_18_2_slice_2 (verifyOrbitJoin_append 13 2 13 18 2 join_13_18_2_s3 _ allowR5_13_18 join_13_18_2_slice_3 (verifyOrbitJoin_append 13 2 13 18 2 join_13_18_2_s4 _ allowR5_13_18 join_13_18_2_slice_4 join_13_18_2_slice_5)))))
theorem refuted_13_18_2 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 2 13 18 2 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_18 r4_13_2 join_13_18_2 c

private def join_13_18_8_s0 : List Nat := [29725129238, 64084867606, 12552862767, 81272339503, 158544003684, 175723872868, 115591969904, 124181904496, 115591185008, 124181119600, 115591969393, 124181903985, 115590922865, 124180857457, 115591182964]
private def join_13_18_8_s1 : List Nat := [124181117556, 115590921332, 124180855924, 158537450109, 175717319293, 29667982064, 64027720432, 12494667021, 81214143757, 22328998512, 73868606064, 22309599930, 73849207482]
private theorem join_13_18_8_split : allowR4_13_8 = join_13_18_8_s0 ++ (join_13_18_8_s1) := eq_of_listEqBool (by decide +kernel)
private theorem join_13_18_8_slice_0 : verifyOrbitJoin 13 2 13 18 8 join_13_18_8_s0 allowR5_13_18 = true := by decide +kernel
private theorem join_13_18_8_slice_1 : verifyOrbitJoin 13 2 13 18 8 join_13_18_8_s1 allowR5_13_18 = true := by decide +kernel
theorem join_13_18_8 : verifyOrbitJoin 13 2 13 18 8 allowR4_13_8 allowR5_13_18 = true := by
  rw [join_13_18_8_split]
  exact (verifyOrbitJoin_append 13 2 13 18 8 join_13_18_8_s0 _ allowR5_13_18 join_13_18_8_slice_0 join_13_18_8_slice_1)
theorem refuted_13_18_8 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 2 13 18 8 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_18 r4_13_8 join_13_18_8 c

theorem join_13_29_2 : verifyOrbitJoin 13 2 13 29 2 allowR4_13_2 allowR5_13_29 = true := by decide +kernel
theorem refuted_13_29_2 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 2 13 29 2 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_29 r4_13_2 join_13_29_2 c

theorem join_13_29_8 : verifyOrbitJoin 13 2 13 29 8 allowR4_13_8 allowR5_13_29 = true := by decide +kernel
theorem refuted_13_29_8 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 2 13 29 8 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_29 r4_13_8 join_13_29_8 c

private def join_13_38_2_s0 : List Nat := [164852765286, 164846211711, 104854280816, 130624084592, 104853494387, 130623298163, 97877879909, 140827552869, 97871326334, 140820999294, 89450904594, 89393757420, 29724081170, 64083819538, 12552075820, 81271552556, 158544000100, 175723869284, 115591182957, 124181117549, 115590921325, 124180855917, 115591181424, 124181116016, 115590134896, 124180069488, 115590919281, 124180853873, 115590134385, 124180068977, 158537446525, 175717315709, 29666933996, 64026672364, 12493880074, 81213356810, 107268353131, 133038156907, 107268090988, 133037894764, 107705291797, 133475095573]
private def join_13_38_2_s1 : List Nat := [107648144623, 133417948399, 99215565420, 142165238380, 99215303277, 142164976237, 30932038162, 65291776530, 13759771691, 82479248427, 159750912608, 176930781792, 116798878828, 125388813420, 116798093932, 125388028524, 116798878317, 125388812909, 116797831789, 125387766381, 116798091888, 125388026480, 116797830256, 125387764848, 159744359033, 176924228217, 30874890988, 65234629356, 13701575945, 82421052681, 48388221484, 48330025738, 40027120751, 57206989935, 40026072179, 57205941363, 40468019751, 57647888935, 40409824005, 57589693189, 40563723375, 57743592559]
private def join_13_38_2_s2 : List Nat := [40562936946, 57742806130, 101228523112, 144178196072, 101227474540, 144177147500]
private theorem join_13_38_2_split : allowR4_13_2 = join_13_38_2_s0 ++ (join_13_38_2_s1 ++ (join_13_38_2_s2)) := eq_of_listEqBool (by decide +kernel)
private theorem join_13_38_2_slice_0 : verifyOrbitJoin 13 2 13 38 2 join_13_38_2_s0 allowR5_13_38 = true := by decide +kernel
private theorem join_13_38_2_slice_1 : verifyOrbitJoin 13 2 13 38 2 join_13_38_2_s1 allowR5_13_38 = true := by decide +kernel
private theorem join_13_38_2_slice_2 : verifyOrbitJoin 13 2 13 38 2 join_13_38_2_s2 allowR5_13_38 = true := by decide +kernel
theorem join_13_38_2 : verifyOrbitJoin 13 2 13 38 2 allowR4_13_2 allowR5_13_38 = true := by
  rw [join_13_38_2_split]
  exact (verifyOrbitJoin_append 13 2 13 38 2 join_13_38_2_s0 _ allowR5_13_38 join_13_38_2_slice_0 (verifyOrbitJoin_append 13 2 13 38 2 join_13_38_2_s1 _ allowR5_13_38 join_13_38_2_slice_1 join_13_38_2_slice_2))
theorem refuted_13_38_2 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 2 13 38 2 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_38 r4_13_2 join_13_38_2 c

theorem join_13_38_8 : verifyOrbitJoin 13 2 13 38 8 allowR4_13_8 allowR5_13_38 = true := by decide +kernel
theorem refuted_13_38_8 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 13 2 13 38 8 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_13_38 r4_13_8 join_13_38_8 c

theorem join_15_11_3 : verifyOrbitJoin 15 2 13 11 3 allowR4_15_3 allowR5_15_11 = true := by decide +kernel
theorem refuted_15_11_3 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 2 13 11 3 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_11 r4_15_3 join_15_11_3 c

theorem join_15_11_7 : verifyOrbitJoin 15 2 13 11 7 allowR4_15_7 allowR5_15_11 = true := by decide +kernel
theorem refuted_15_11_7 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 2 13 11 7 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_11 r4_15_7 join_15_11_7 c

theorem join_15_13_2 : verifyOrbitJoin 15 2 13 13 2 allowR4_15_2 allowR5_15_13 = true := by decide +kernel
theorem refuted_15_13_2 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 2 13 13 2 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_13 r4_15_2 join_15_13_2 c

theorem join_15_13_8 : verifyOrbitJoin 15 2 13 13 8 allowR4_15_8 allowR5_15_13 = true := by decide +kernel
theorem refuted_15_13_8 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 2 13 13 8 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_13 r4_15_8 join_15_13_8 c

theorem join_15_26_1 : verifyOrbitJoin 15 2 13 26 1 allowR4_15_1 allowR5_15_26 = true := by decide +kernel
theorem refuted_15_26_1 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 2 13 26 1 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_26 r4_15_1 join_15_26_1 c

theorem join_15_26_9 : verifyOrbitJoin 15 2 13 26 9 allowR4_15_9 allowR5_15_26 = true := by decide +kernel
theorem refuted_15_26_9 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 2 13 26 9 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_26 r4_15_9 join_15_26_9 c

theorem join_15_32_1 : verifyOrbitJoin 15 2 13 32 1 allowR4_15_1 allowR5_15_32 = true := by decide +kernel
theorem refuted_15_32_1 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 2 13 32 1 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_32 r4_15_1 join_15_32_1 c

theorem join_15_32_9 : verifyOrbitJoin 15 2 13 32 9 allowR4_15_9 allowR5_15_32 = true := by decide +kernel
theorem refuted_15_32_9 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 2 13 32 9 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_32 r4_15_9 join_15_32_9 c

theorem join_15_34_2 : verifyOrbitJoin 15 2 13 34 2 allowR4_15_2 allowR5_15_34 = true := by decide +kernel
theorem refuted_15_34_2 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 2 13 34 2 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_34 r4_15_2 join_15_34_2 c

theorem join_15_34_8 : verifyOrbitJoin 15 2 13 34 8 allowR4_15_8 allowR5_15_34 = true := by decide +kernel
theorem refuted_15_34_8 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 2 13 34 8 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_34 r4_15_8 join_15_34_8 c

theorem join_15_39_3 : verifyOrbitJoin 15 2 13 39 3 allowR4_15_3 allowR5_15_39 = true := by decide +kernel
theorem refuted_15_39_3 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 2 13 39 3 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_39 r4_15_3 join_15_39_3 c

theorem join_15_39_7 : verifyOrbitJoin 15 2 13 39 7 allowR4_15_7 allowR5_15_39 = true := by decide +kernel
theorem refuted_15_39_7 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 15 2 13 39 7 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_15_39 r4_15_7 join_15_39_7 c

theorem join_21_16_5 : verifyOrbitJoin 21 2 13 16 5 allowR4_21_5 allowR5_21_16 = true := by decide +kernel
theorem refuted_21_16_5 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 21 2 13 16 5 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_21_16 r4_21_5 join_21_16_5 c

end TruthMines.SymmetricDesign81163.KernelEngine.Pair2_13
