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
# Orbit Join Refutations (Part 1) for Pair `(2, 13)`

Part 1 of joint `(Row 4, Row 5)` orbit refutations for `(p₁, p₂) = (2, 13)`.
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


private def join_2_14_13_s0 : List Nat := [154894958782, 172074827966, 154894957760, 172074826944, 146456293029, 146456267479, 155574971043, 172754840227, 155574945493]
private def join_2_14_13_s1 : List Nat := [172754814677, 27042348733, 61402087101, 27042347711, 61402086079, 27839535698, 62199274066, 27839472845, 62199211213]
private def join_2_14_13_s2 : List Nat := [156933390007, 174113259191, 156933385919, 174113255103, 105524572215, 131294375991, 96935187535, 139884860495, 105524522648]
private def join_2_14_13_s3 : List Nat := [131294326424, 36803554981, 53983424165, 19625769655, 71165377207, 19625246391, 71164853943, 19625766589, 71165374141]
private def join_2_14_13_s4 : List Nat := [19623673533, 71163281085, 19625242303, 71164849855, 19623672511, 71163280063, 96935124682, 139884797642, 36803529431]
private def join_2_14_13_s5 : List Nat := [53983398615, 11282513591, 80001990327, 11282509503, 80001986239, 11554618039, 80274094775, 11554614973, 80274091709]
private def join_2_14_13_s6 : List Nat := [28865297079, 63225035447, 28865294013, 63225032381, 107001225276, 132771029052, 98410793046, 141360466006, 107001182352]
private def join_2_14_13_s7 : List Nat := [132770986128, 38279949476, 55459818660, 21101902007, 72641509559, 21101378743, 72640986295, 21101899452, 72641507004]
private def join_2_14_13_s8 : List Nat := [21100068028, 72639675580, 21101375166, 72640982718, 21100067006, 72639674558, 98410736836, 141360409796, 38279923926]
private def join_2_14_13_s9 : List Nat := [55459793110, 13072670780, 81792147516, 13072627856, 81792104592, 185627674710, 185627618500, 6510946368, 6510903444]
private theorem join_2_14_13_split : allowR4_2_13 = join_2_14_13_s0 ++ (join_2_14_13_s1 ++ (join_2_14_13_s2 ++ (join_2_14_13_s3 ++ (join_2_14_13_s4 ++ (join_2_14_13_s5 ++ (join_2_14_13_s6 ++ (join_2_14_13_s7 ++ (join_2_14_13_s8 ++ (join_2_14_13_s9))))))))) := eq_of_listEqBool (by decide +kernel)
private theorem join_2_14_13_slice_0 : verifyOrbitJoin 2 2 13 14 13 join_2_14_13_s0 allowR5_2_14 = true := by decide +kernel
private theorem join_2_14_13_slice_1 : verifyOrbitJoin 2 2 13 14 13 join_2_14_13_s1 allowR5_2_14 = true := by decide +kernel
private theorem join_2_14_13_slice_2 : verifyOrbitJoin 2 2 13 14 13 join_2_14_13_s2 allowR5_2_14 = true := by decide +kernel
private theorem join_2_14_13_slice_3 : verifyOrbitJoin 2 2 13 14 13 join_2_14_13_s3 allowR5_2_14 = true := by decide +kernel
private theorem join_2_14_13_slice_4 : verifyOrbitJoin 2 2 13 14 13 join_2_14_13_s4 allowR5_2_14 = true := by decide +kernel
private theorem join_2_14_13_slice_5 : verifyOrbitJoin 2 2 13 14 13 join_2_14_13_s5 allowR5_2_14 = true := by decide +kernel
private theorem join_2_14_13_slice_6 : verifyOrbitJoin 2 2 13 14 13 join_2_14_13_s6 allowR5_2_14 = true := by decide +kernel
private theorem join_2_14_13_slice_7 : verifyOrbitJoin 2 2 13 14 13 join_2_14_13_s7 allowR5_2_14 = true := by decide +kernel
private theorem join_2_14_13_slice_8 : verifyOrbitJoin 2 2 13 14 13 join_2_14_13_s8 allowR5_2_14 = true := by decide +kernel
private theorem join_2_14_13_slice_9 : verifyOrbitJoin 2 2 13 14 13 join_2_14_13_s9 allowR5_2_14 = true := by decide +kernel
theorem join_2_14_13 : verifyOrbitJoin 2 2 13 14 13 allowR4_2_13 allowR5_2_14 = true := by
  rw [join_2_14_13_split]
  exact (verifyOrbitJoin_append 2 2 13 14 13 join_2_14_13_s0 _ allowR5_2_14 join_2_14_13_slice_0 (verifyOrbitJoin_append 2 2 13 14 13 join_2_14_13_s1 _ allowR5_2_14 join_2_14_13_slice_1 (verifyOrbitJoin_append 2 2 13 14 13 join_2_14_13_s2 _ allowR5_2_14 join_2_14_13_slice_2 (verifyOrbitJoin_append 2 2 13 14 13 join_2_14_13_s3 _ allowR5_2_14 join_2_14_13_slice_3 (verifyOrbitJoin_append 2 2 13 14 13 join_2_14_13_s4 _ allowR5_2_14 join_2_14_13_slice_4 (verifyOrbitJoin_append 2 2 13 14 13 join_2_14_13_s5 _ allowR5_2_14 join_2_14_13_slice_5 (verifyOrbitJoin_append 2 2 13 14 13 join_2_14_13_s6 _ allowR5_2_14 join_2_14_13_slice_6 (verifyOrbitJoin_append 2 2 13 14 13 join_2_14_13_s7 _ allowR5_2_14 join_2_14_13_slice_7 (verifyOrbitJoin_append 2 2 13 14 13 join_2_14_13_s8 _ allowR5_2_14 join_2_14_13_slice_8 join_2_14_13_slice_9)))))))))
theorem refuted_2_14_13 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 2 2 13 14 13 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_2_14 r4_2_13 join_2_14_13 c

private def join_2_14_14_s0 : List Nat := [19068714157, 70608321709, 19068705470, 70608313022, 114112949793, 122702884385, 114112873143, 122702807735, 107000704566]
private def join_2_14_14_s1 : List Nat := [132770508342, 98411319886, 141360992846, 107000654999, 132770458775, 38279687332, 55459556516, 21101902006, 72641509558]
private def join_2_14_14_s2 : List Nat := [21101378742, 72640986294, 21101898940, 72641506492, 21099805884, 72639413436, 21101374654, 72640982206, 21099804862]
private def join_2_14_14_s3 : List Nat := [72639412414, 98411257033, 141360929993, 38279661782, 55459530966]
private theorem join_2_14_14_split : allowR4_2_14 = join_2_14_14_s0 ++ (join_2_14_14_s1 ++ (join_2_14_14_s2 ++ (join_2_14_14_s3))) := eq_of_listEqBool (by decide +kernel)
private theorem join_2_14_14_slice_0 : verifyOrbitJoin 2 2 13 14 14 join_2_14_14_s0 allowR5_2_14 = true := by decide +kernel
private theorem join_2_14_14_slice_1 : verifyOrbitJoin 2 2 13 14 14 join_2_14_14_s1 allowR5_2_14 = true := by decide +kernel
private theorem join_2_14_14_slice_2 : verifyOrbitJoin 2 2 13 14 14 join_2_14_14_s2 allowR5_2_14 = true := by decide +kernel
private theorem join_2_14_14_slice_3 : verifyOrbitJoin 2 2 13 14 14 join_2_14_14_s3 allowR5_2_14 = true := by decide +kernel
theorem join_2_14_14 : verifyOrbitJoin 2 2 13 14 14 allowR4_2_14 allowR5_2_14 = true := by
  rw [join_2_14_14_split]
  exact (verifyOrbitJoin_append 2 2 13 14 14 join_2_14_14_s0 _ allowR5_2_14 join_2_14_14_slice_0 (verifyOrbitJoin_append 2 2 13 14 14 join_2_14_14_s1 _ allowR5_2_14 join_2_14_14_slice_1 (verifyOrbitJoin_append 2 2 13 14 14 join_2_14_14_s2 _ allowR5_2_14 join_2_14_14_slice_2 join_2_14_14_slice_3)))
theorem refuted_2_14_14 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 2 2 13 14 14 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_2_14 r4_2_14 join_2_14_14 c

private def join_2_18_13_s0 : List Nat := [154894958782, 172074827966, 154894957760, 172074826944, 146456293029, 146456267479, 155574971043, 172754840227, 155574945493, 172754814677, 27042348733, 61402087101, 27042347711, 61402086079, 27839535698, 62199274066, 27839472845, 62199211213, 156933390007, 174113259191, 156933385919, 174113255103, 105524572215, 131294375991, 96935187535, 139884860495, 105524522648, 131294326424, 36803554981, 53983424165, 19625769655, 71165377207, 19625246391, 71164853943, 19625766589, 71165374141, 19623673533, 71163281085, 19625242303, 71164849855, 19623672511, 71163280063]
private def join_2_18_13_s1 : List Nat := [96935124682, 139884797642, 36803529431, 53983398615, 11282513591, 80001990327, 11282509503, 80001986239, 11554618039, 80274094775, 11554614973, 80274091709, 28865297079, 63225035447, 28865294013, 63225032381, 107001225276, 132771029052, 98410793046, 141360466006, 107001182352, 132770986128, 38279949476, 55459818660, 21101902007, 72641509559, 21101378743, 72640986295, 21101899452, 72641507004, 21100068028, 72639675580, 21101375166, 72640982718, 21100067006, 72639674558, 98410736836, 141360409796, 38279923926, 55459793110, 13072670780, 81792147516]
private def join_2_18_13_s2 : List Nat := [13072627856, 81792104592, 185627674710, 185627618500, 6510946368, 6510903444]
private theorem join_2_18_13_split : allowR4_2_13 = join_2_18_13_s0 ++ (join_2_18_13_s1 ++ (join_2_18_13_s2)) := eq_of_listEqBool (by decide +kernel)
private theorem join_2_18_13_slice_0 : verifyOrbitJoin 2 2 13 18 13 join_2_18_13_s0 allowR5_2_18 = true := by decide +kernel
private theorem join_2_18_13_slice_1 : verifyOrbitJoin 2 2 13 18 13 join_2_18_13_s1 allowR5_2_18 = true := by decide +kernel
private theorem join_2_18_13_slice_2 : verifyOrbitJoin 2 2 13 18 13 join_2_18_13_s2 allowR5_2_18 = true := by decide +kernel
theorem join_2_18_13 : verifyOrbitJoin 2 2 13 18 13 allowR4_2_13 allowR5_2_18 = true := by
  rw [join_2_18_13_split]
  exact (verifyOrbitJoin_append 2 2 13 18 13 join_2_18_13_s0 _ allowR5_2_18 join_2_18_13_slice_0 (verifyOrbitJoin_append 2 2 13 18 13 join_2_18_13_s1 _ allowR5_2_18 join_2_18_13_slice_1 join_2_18_13_slice_2))
theorem refuted_2_18_13 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 2 2 13 18 13 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_2_18 r4_2_13 join_2_18_13 c

theorem join_2_18_14 : verifyOrbitJoin 2 2 13 18 14 allowR4_2_14 allowR5_2_18 = true := by decide +kernel
theorem refuted_2_18_14 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 2 2 13 18 14 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_2_18 r4_2_14 join_2_18_14 c

theorem join_2_29_13 : verifyOrbitJoin 2 2 13 29 13 allowR4_2_13 allowR5_2_29 = true := by decide +kernel
theorem refuted_2_29_13 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 2 2 13 29 13 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_2_29 r4_2_13 join_2_29_13 c

theorem join_2_29_14 : verifyOrbitJoin 2 2 13 29 14 allowR4_2_14 allowR5_2_29 = true := by decide +kernel
theorem refuted_2_29_14 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 2 2 13 29 14 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_2_29 r4_2_14 join_2_29_14 c

private def join_2_35_11_s0 : List Nat := [26768143521, 61127881889, 26768130746, 61127869114, 156511327251, 173691196435, 156511250090, 173691119274, 36805653149, 53985522333, 36805622489, 53985491673, 107000702014, 132770505790, 107000659090, 132770462866, 38280473764, 55460342948, 21101902009, 72641509561, 21101378745, 72640986297, 21101900476, 72641508028, 21100592316, 72640199868, 21101376190, 72640983742, 21100591294, 72640198846, 38280448214, 55460317398, 21613608105, 73153215657, 21613597374, 73153204926, 99480070767, 142429743727, 168199560827]
private def join_2_35_11_s1 : List Nat := [99480034997, 142429707957, 168199517903, 31197596756, 65557335124, 31197538502, 65557276870, 23653875770, 75193483322, 32243823686, 66603562054, 23653807296, 75193414848, 32243748058, 66603486426]
private theorem join_2_35_11_split : allowR4_2_11 = join_2_35_11_s0 ++ (join_2_35_11_s1) := eq_of_listEqBool (by decide +kernel)
private theorem join_2_35_11_slice_0 : verifyOrbitJoin 2 2 13 35 11 join_2_35_11_s0 allowR5_2_35 = true := by decide +kernel
private theorem join_2_35_11_slice_1 : verifyOrbitJoin 2 2 13 35 11 join_2_35_11_s1 allowR5_2_35 = true := by decide +kernel
theorem join_2_35_11 : verifyOrbitJoin 2 2 13 35 11 allowR4_2_11 allowR5_2_35 = true := by
  rw [join_2_35_11_split]
  exact (verifyOrbitJoin_append 2 2 13 35 11 join_2_35_11_s0 _ allowR5_2_35 join_2_35_11_slice_0 join_2_35_11_slice_1)
theorem refuted_2_35_11 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 2 2 13 35 11 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_2_35 r4_2_11 join_2_35_11 c

private def join_2_35_16_s0 : List Nat := [111996411493, 120586346085, 146323381440, 146323374286, 111996357327, 120586291919, 181252479103, 181252456108, 96125934196, 139075607156, 164845424256, 96125905069, 139075578029, 164845387975, 105522999354, 131292803130, 105522951320, 131292755096, 166571643415, 166571620479, 166571605660, 166571552457, 107001227828, 132771031604, 107001178261, 132770982037, 38282570916, 55462440100, 21102689468, 72642297020, 21101904572, 72641512124, 21102688446, 72642295998, 21101380286, 72640987838, 21101902017, 72641509569, 21101378753]
private def join_2_35_16_s1 : List Nat := [72640986305, 38282545366, 55462414550]
private theorem join_2_35_16_split : allowR4_2_16 = join_2_35_16_s0 ++ (join_2_35_16_s1) := eq_of_listEqBool (by decide +kernel)
private theorem join_2_35_16_slice_0 : verifyOrbitJoin 2 2 13 35 16 join_2_35_16_s0 allowR5_2_35 = true := by decide +kernel
private theorem join_2_35_16_slice_1 : verifyOrbitJoin 2 2 13 35 16 join_2_35_16_s1 allowR5_2_35 = true := by decide +kernel
theorem join_2_35_16 : verifyOrbitJoin 2 2 13 35 16 allowR4_2_16 allowR5_2_35 = true := by
  rw [join_2_35_16_split]
  exact (verifyOrbitJoin_append 2 2 13 35 16 join_2_35_16_s0 _ allowR5_2_35 join_2_35_16_slice_0 join_2_35_16_slice_1)
theorem refuted_2_35_16 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 2 2 13 35 16 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_2_35 r4_2_16 join_2_35_16 c

private def join_2_38_13_s0 : List Nat := [154894958782, 172074827966, 154894957760, 172074826944, 146456293029, 146456267479, 155574971043, 172754840227, 155574945493, 172754814677, 27042348733, 61402087101, 27042347711, 61402086079, 27839535698]
private def join_2_38_13_s1 : List Nat := [62199274066, 27839472845, 62199211213, 156933390007, 174113259191, 156933385919, 174113255103, 105524572215, 131294375991, 96935187535, 139884860495, 105524522648, 131294326424, 36803554981, 53983424165]
private def join_2_38_13_s2 : List Nat := [19625769655, 71165377207, 19625246391, 71164853943, 19625766589, 71165374141, 19623673533, 71163281085, 19625242303, 71164849855, 19623672511, 71163280063, 96935124682, 139884797642, 36803529431]
private def join_2_38_13_s3 : List Nat := [53983398615, 11282513591, 80001990327, 11282509503, 80001986239, 11554618039, 80274094775, 11554614973, 80274091709, 28865297079, 63225035447, 28865294013, 63225032381, 107001225276, 132771029052]
private def join_2_38_13_s4 : List Nat := [98410793046, 141360466006, 107001182352, 132770986128, 38279949476, 55459818660, 21101902007, 72641509559, 21101378743, 72640986295, 21101899452, 72641507004, 21100068028, 72639675580, 21101375166]
private def join_2_38_13_s5 : List Nat := [72640982718, 21100067006, 72639674558, 98410736836, 141360409796, 38279923926, 55459793110, 13072670780, 81792147516, 13072627856, 81792104592, 185627674710, 185627618500, 6510946368, 6510903444]
private theorem join_2_38_13_split : allowR4_2_13 = join_2_38_13_s0 ++ (join_2_38_13_s1 ++ (join_2_38_13_s2 ++ (join_2_38_13_s3 ++ (join_2_38_13_s4 ++ (join_2_38_13_s5))))) := eq_of_listEqBool (by decide +kernel)
private theorem join_2_38_13_slice_0 : verifyOrbitJoin 2 2 13 38 13 join_2_38_13_s0 allowR5_2_38 = true := by decide +kernel
private theorem join_2_38_13_slice_1 : verifyOrbitJoin 2 2 13 38 13 join_2_38_13_s1 allowR5_2_38 = true := by decide +kernel
private theorem join_2_38_13_slice_2 : verifyOrbitJoin 2 2 13 38 13 join_2_38_13_s2 allowR5_2_38 = true := by decide +kernel
private theorem join_2_38_13_slice_3 : verifyOrbitJoin 2 2 13 38 13 join_2_38_13_s3 allowR5_2_38 = true := by decide +kernel
private theorem join_2_38_13_slice_4 : verifyOrbitJoin 2 2 13 38 13 join_2_38_13_s4 allowR5_2_38 = true := by decide +kernel
private theorem join_2_38_13_slice_5 : verifyOrbitJoin 2 2 13 38 13 join_2_38_13_s5 allowR5_2_38 = true := by decide +kernel
theorem join_2_38_13 : verifyOrbitJoin 2 2 13 38 13 allowR4_2_13 allowR5_2_38 = true := by
  rw [join_2_38_13_split]
  exact (verifyOrbitJoin_append 2 2 13 38 13 join_2_38_13_s0 _ allowR5_2_38 join_2_38_13_slice_0 (verifyOrbitJoin_append 2 2 13 38 13 join_2_38_13_s1 _ allowR5_2_38 join_2_38_13_slice_1 (verifyOrbitJoin_append 2 2 13 38 13 join_2_38_13_s2 _ allowR5_2_38 join_2_38_13_slice_2 (verifyOrbitJoin_append 2 2 13 38 13 join_2_38_13_s3 _ allowR5_2_38 join_2_38_13_slice_3 (verifyOrbitJoin_append 2 2 13 38 13 join_2_38_13_s4 _ allowR5_2_38 join_2_38_13_slice_4 join_2_38_13_slice_5)))))
theorem refuted_2_38_13 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 2 2 13 38 13 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_2_38 r4_2_13 join_2_38_13 c

private def join_2_38_14_s0 : List Nat := [19068714157, 70608321709, 19068705470, 70608313022, 114112949793, 122702884385, 114112873143, 122702807735, 107000704566, 132770508342, 98411319886, 141360992846, 107000654999, 132770458775, 38279687332]
private def join_2_38_14_s1 : List Nat := [55459556516, 21101902006, 72641509558, 21101378742, 72640986294, 21101898940, 72641506492, 21099805884, 72639413436, 21101374654, 72640982206, 21099804862, 72639412414, 98411257033, 141360929993]
private def join_2_38_14_s2 : List Nat := [38279661782, 55459530966]
private theorem join_2_38_14_split : allowR4_2_14 = join_2_38_14_s0 ++ (join_2_38_14_s1 ++ (join_2_38_14_s2)) := eq_of_listEqBool (by decide +kernel)
private theorem join_2_38_14_slice_0 : verifyOrbitJoin 2 2 13 38 14 join_2_38_14_s0 allowR5_2_38 = true := by decide +kernel
private theorem join_2_38_14_slice_1 : verifyOrbitJoin 2 2 13 38 14 join_2_38_14_s1 allowR5_2_38 = true := by decide +kernel
private theorem join_2_38_14_slice_2 : verifyOrbitJoin 2 2 13 38 14 join_2_38_14_s2 allowR5_2_38 = true := by decide +kernel
theorem join_2_38_14 : verifyOrbitJoin 2 2 13 38 14 allowR4_2_14 allowR5_2_38 = true := by
  rw [join_2_38_14_split]
  exact (verifyOrbitJoin_append 2 2 13 38 14 join_2_38_14_s0 _ allowR5_2_38 join_2_38_14_slice_0 (verifyOrbitJoin_append 2 2 13 38 14 join_2_38_14_s1 _ allowR5_2_38 join_2_38_14_slice_1 join_2_38_14_slice_2))
theorem refuted_2_38_14 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 2 2 13 38 14 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_2_38 r4_2_14 join_2_38_14 c

private def join_2_45_4_s0 : List Nat := [96934926416, 139884599376, 96934863052, 139884536012, 2753409720, 114356264149, 122946198741, 2753392857, 114356235022, 122946169614, 107001225789, 132771029565, 98411058768, 141360731728, 107001182865, 132770986641, 21101902520, 72641510072, 21101640888, 72641248440, 21101899965, 72641507517, 21100330173, 72639937725, 21101637822, 72641245374, 21100329662, 72639937214, 98410995915, 141360668875, 48388744749, 39798794350]
private def join_2_45_4_s1 : List Nat := [56978663534, 39798758580, 56978627764, 48388659923, 48997936168, 48997972065, 48997879958, 48997909212, 153009089070, 153009020085]
private theorem join_2_45_4_split : allowR4_2_4 = join_2_45_4_s0 ++ (join_2_45_4_s1) := eq_of_listEqBool (by decide +kernel)
private theorem join_2_45_4_slice_0 : verifyOrbitJoin 2 2 13 45 4 join_2_45_4_s0 allowR5_2_45 = true := by decide +kernel
private theorem join_2_45_4_slice_1 : verifyOrbitJoin 2 2 13 45 4 join_2_45_4_s1 allowR5_2_45 = true := by decide +kernel
theorem join_2_45_4 : verifyOrbitJoin 2 2 13 45 4 allowR4_2_4 allowR5_2_45 = true := by
  rw [join_2_45_4_split]
  exact (verifyOrbitJoin_append 2 2 13 45 4 join_2_45_4_s0 _ allowR5_2_45 join_2_45_4_slice_0 join_2_45_4_slice_1)
theorem refuted_2_45_4 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 2 2 13 45 4 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_2_45 r4_2_4 join_2_45_4 c

private def join_2_45_6_s0 : List Nat := [44360118322, 35770161267, 52950030451, 35770132140, 52950001324, 44360033496, 10531461222, 79250937958, 10531425452, 79250902188, 19218398897, 70758006449, 19218391743, 70757999295, 105524834358, 131294638134, 105524784280, 131294588056, 158110952102, 175290821286, 158110928085, 175290797269, 107000966710, 132770770486, 98411316821, 141360989781, 107000917143, 132770720919, 21101902518, 72641510070, 21101640886, 72641248438]
private def join_2_45_6_s1 : List Nat := [21101898941, 72641506493, 21099805885, 72639413437, 21101636798, 72641244350, 21099805374, 72639412926, 98411260611, 141360933571, 159050466450, 176230335634, 159050441922, 176230311106, 159866490934, 177046360118, 159866449032, 177046318216, 22427570878, 73967178430, 22427565257, 73967172809]
private theorem join_2_45_6_split : allowR4_2_6 = join_2_45_6_s0 ++ (join_2_45_6_s1) := eq_of_listEqBool (by decide +kernel)
private theorem join_2_45_6_slice_0 : verifyOrbitJoin 2 2 13 45 6 join_2_45_6_s0 allowR5_2_45 = true := by decide +kernel
private theorem join_2_45_6_slice_1 : verifyOrbitJoin 2 2 13 45 6 join_2_45_6_s1 allowR5_2_45 = true := by decide +kernel
theorem join_2_45_6 : verifyOrbitJoin 2 2 13 45 6 allowR4_2_6 allowR5_2_45 = true := by
  rw [join_2_45_6_split]
  exact (verifyOrbitJoin_append 2 2 13 45 6 join_2_45_6_s0 _ allowR5_2_45 join_2_45_6_slice_0 join_2_45_6_slice_1)
theorem refuted_2_45_6 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 2 2 13 45 6 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_2_45 r4_2_6 join_2_45_6 c

theorem join_6_10_18 : verifyOrbitJoin 6 2 13 10 18 allowR4_6_18 allowR5_6_10 = true := by decide +kernel
theorem refuted_6_10_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 6 2 13 10 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_6_10 r4_6_18 join_6_10_18 c

theorem join_6_10_20 : verifyOrbitJoin 6 2 13 10 20 allowR4_6_20 allowR5_6_10 = true := by decide +kernel
theorem refuted_6_10_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 6 2 13 10 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_6_10 r4_6_20 join_6_10_20 c

theorem join_6_40_18 : verifyOrbitJoin 6 2 13 40 18 allowR4_6_18 allowR5_6_40 = true := by decide +kernel
theorem refuted_6_40_18 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 6 2 13 40 18 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_6_40 r4_6_18 join_6_40_18 c

theorem join_6_40_20 : verifyOrbitJoin 6 2 13 40 20 allowR4_6_20 allowR5_6_40 = true := by decide +kernel
theorem refuted_6_40_20 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 6 2 13 40 20 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_6_40 r4_6_20 join_6_40_20 c

theorem join_6_42_2 : verifyOrbitJoin 6 2 13 42 2 allowR4_6_2 allowR5_6_42 = true := by decide +kernel
theorem refuted_6_42_2 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 6 2 13 42 2 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_6_42 r4_6_2 join_6_42_2 c

theorem join_6_42_8 : verifyOrbitJoin 6 2 13 42 8 allowR4_6_8 allowR5_6_42 = true := by decide +kernel
theorem refuted_6_42_8 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 6 2 13 42 8 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_6_42 r4_6_8 join_6_42_8 c

theorem join_6_45_2 : verifyOrbitJoin 6 2 13 45 2 allowR4_6_2 allowR5_6_45 = true := by decide +kernel
theorem refuted_6_45_2 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 6 2 13 45 2 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_6_45 r4_6_2 join_6_45_2 c

theorem join_6_45_8 : verifyOrbitJoin 6 2 13 45 8 allowR4_6_8 allowR5_6_45 = true := by decide +kernel
theorem refuted_6_45_8 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 6 2 13 45 8 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_6_45 r4_6_8 join_6_45_8 c

theorem join_6_48_1 : verifyOrbitJoin 6 2 13 48 1 allowR4_6_1 allowR5_6_48 = true := by decide +kernel
theorem refuted_6_48_1 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 6 2 13 48 1 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_6_48 r4_6_1 join_6_48_1 c

theorem join_6_48_9 : verifyOrbitJoin 6 2 13 48 9 allowR4_6_9 allowR5_6_48 = true := by decide +kernel
theorem refuted_6_48_9 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 6 2 13 48 9 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_6_48 r4_6_9 join_6_48_9 c

theorem join_6_52_1 : verifyOrbitJoin 6 2 13 52 1 allowR4_6_1 allowR5_6_52 = true := by decide +kernel
theorem refuted_6_52_1 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 6 2 13 52 1 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_6_52 r4_6_1 join_6_52_1 c

theorem join_6_52_9 : verifyOrbitJoin 6 2 13 52 9 allowR4_6_9 allowR5_6_52 = true := by decide +kernel
theorem refuted_6_52_9 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 6 2 13 52 9 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_6_52 r4_6_9 join_6_52_9 c

theorem join_7_11_12 : verifyOrbitJoin 7 2 13 11 12 allowR4_7_12 allowR5_7_11 = true := by decide +kernel
theorem refuted_7_11_12 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 7 2 13 11 12 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_7_11 r4_7_12 join_7_11_12 c

theorem join_7_11_15 : verifyOrbitJoin 7 2 13 11 15 allowR4_7_15 allowR5_7_11 = true := by decide +kernel
theorem refuted_7_11_15 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 7 2 13 11 15 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_7_11 r4_7_15 join_7_11_15 c

theorem join_7_12_11 : verifyOrbitJoin 7 2 13 12 11 allowR4_7_11 allowR5_7_12 = true := by decide +kernel
theorem refuted_7_12_11 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 7 2 13 12 11 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_7_12 r4_7_11 join_7_12_11 c

theorem join_7_12_16 : verifyOrbitJoin 7 2 13 12 16 allowR4_7_16 allowR5_7_12 = true := by decide +kernel
theorem refuted_7_12_16 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 7 2 13 12 16 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_7_12 r4_7_16 join_7_12_16 c

theorem join_7_15_13 : verifyOrbitJoin 7 2 13 15 13 allowR4_7_13 allowR5_7_15 = true := by decide +kernel
theorem refuted_7_15_13 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 7 2 13 15 13 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_7_15 r4_7_13 join_7_15_13 c

theorem join_7_15_14 : verifyOrbitJoin 7 2 13 15 14 allowR4_7_14 allowR5_7_15 = true := by decide +kernel
theorem refuted_7_15_14 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 7 2 13 15 14 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_7_15 r4_7_14 join_7_15_14 c

theorem join_7_23_13 : verifyOrbitJoin 7 2 13 23 13 allowR4_7_13 allowR5_7_23 = true := by decide +kernel
theorem refuted_7_23_13 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 7 2 13 23 13 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_7_23 r4_7_13 join_7_23_13 c

theorem join_7_23_14 : verifyOrbitJoin 7 2 13 23 14 allowR4_7_14 allowR5_7_23 = true := by decide +kernel
theorem refuted_7_23_14 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 7 2 13 23 14 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_7_23 r4_7_14 join_7_23_14 c

theorem join_7_37_11 : verifyOrbitJoin 7 2 13 37 11 allowR4_7_11 allowR5_7_37 = true := by decide +kernel
theorem refuted_7_37_11 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 7 2 13 37 11 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_7_37 r4_7_11 join_7_37_11 c

theorem join_7_37_16 : verifyOrbitJoin 7 2 13 37 16 allowR4_7_16 allowR5_7_37 = true := by decide +kernel
theorem refuted_7_37_16 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 7 2 13 37 16 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_7_37 r4_7_16 join_7_37_16 c

theorem join_7_39_12 : verifyOrbitJoin 7 2 13 39 12 allowR4_7_12 allowR5_7_39 = true := by decide +kernel
theorem refuted_7_39_12 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 7 2 13 39 12 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_7_39 r4_7_12 join_7_39_12 c

theorem join_7_39_15 : verifyOrbitJoin 7 2 13 39 15 allowR4_7_15 allowR5_7_39 = true := by decide +kernel
theorem refuted_7_39_15 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 7 2 13 39 15 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_7_39 r4_7_15 join_7_39_15 c

theorem join_8_14_13 : verifyOrbitJoin 8 2 13 14 13 allowR4_8_13 allowR5_8_14 = true := by decide +kernel
theorem refuted_8_14_13 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 8 2 13 14 13 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_8_14 r4_8_13 join_8_14_13 c

theorem join_8_14_14 : verifyOrbitJoin 8 2 13 14 14 allowR4_8_14 allowR5_8_14 = true := by decide +kernel
theorem refuted_8_14_14 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 8 2 13 14 14 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_8_14 r4_8_14 join_8_14_14 c

private def join_8_18_13_s0 : List Nat := [103277262393, 129047066169, 154917502136, 172097371320, 154916978872, 172096848056, 155566571704, 172746440888, 155566047418, 172745916602, 155838406321, 173018275505, 27049164474, 61408902842, 27039727803, 61399466171, 27792865466, 62152603834, 27791292608, 62151030976, 10933853873, 79653330609, 156933652663, 174113521847, 156906122939, 174085992123, 36922788569, 54102657753, 11304267450, 80023744186, 11302174394, 80021651130, 97340393676, 140290066636, 28754665137, 63114403505, 11569560247, 80289036983, 11553571002, 80273047738, 28886265531]
private def join_8_18_13_s1 : List Nat := [63246003899, 28884695739, 63244434107, 21081183404, 72620790956, 13028915896, 81748392632, 13026818752, 81746295488]
private theorem join_8_18_13_split : allowR4_8_13 = join_8_18_13_s0 ++ (join_8_18_13_s1) := eq_of_listEqBool (by decide +kernel)
private theorem join_8_18_13_slice_0 : verifyOrbitJoin 8 2 13 18 13 join_8_18_13_s0 allowR5_8_18 = true := by decide +kernel
private theorem join_8_18_13_slice_1 : verifyOrbitJoin 8 2 13 18 13 join_8_18_13_s1 allowR5_8_18 = true := by decide +kernel
theorem join_8_18_13 : verifyOrbitJoin 8 2 13 18 13 allowR4_8_13 allowR5_8_18 = true := by
  rw [join_8_18_13_split]
  exact (verifyOrbitJoin_append 8 2 13 18 13 join_8_18_13_s0 _ allowR5_8_18 join_8_18_13_slice_0 join_8_18_13_slice_1)
theorem refuted_8_18_13 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 8 2 13 18 13 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_8_18 r4_8_13 join_8_18_13 c

theorem join_8_18_14 : verifyOrbitJoin 8 2 13 18 14 allowR4_8_14 allowR5_8_18 = true := by decide +kernel
theorem refuted_8_18_14 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 8 2 13 18 14 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_8_18 r4_8_14 join_8_18_14 c

theorem join_8_29_13 : verifyOrbitJoin 8 2 13 29 13 allowR4_8_13 allowR5_8_29 = true := by decide +kernel
theorem refuted_8_29_13 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 8 2 13 29 13 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_8_29 r4_8_13 join_8_29_13 c

theorem join_8_29_14 : verifyOrbitJoin 8 2 13 29 14 allowR4_8_14 allowR5_8_29 = true := by decide +kernel
theorem refuted_8_29_14 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 8 2 13 29 14 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_8_29 r4_8_14 join_8_29_14 c

theorem join_8_35_11 : verifyOrbitJoin 8 2 13 35 11 allowR4_8_11 allowR5_8_35 = true := by decide +kernel
theorem refuted_8_35_11 (c : OrbitCompletion) : ¬ ValidOrbitCompletion 8 2 13 35 11 c :=
  orbit_refuted_of_hybrid_cert p1_lut p2_lut tbl_all r5_8_35 r4_8_11 join_8_35_11 c

end TruthMines.SymmetricDesign81163.KernelEngine.Pair2_13
