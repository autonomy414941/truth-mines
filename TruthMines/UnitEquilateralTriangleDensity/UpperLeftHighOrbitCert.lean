import TruthMines.UnitEquilateralTriangleDensity.DiscreteMaskChecker

/-!
# Planar Isometry Orbit and Bijection Certificate Octant `[true, false, true]`

Certifies zero-sum planar-isometry congruence orbits and bijective `PolyBucketTree` lookup across
all `32` depth-`8` leaves (`indices 73623 .. 86380`) in octant `[true, false, true]`.
-/

set_option autoImplicit false

namespace TruthMines.UnitEquilateralTriangleDensity

private theorem orbit_ULH_LLLLL :
    checkIsoPath [true, false, true, false, false, false, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULH_LLLLR :
    checkIsoPath [true, false, true, false, false, false, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULH_LLLRL :
    checkIsoPath [true, false, true, false, false, false, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULH_LLLRR :
    checkIsoPath [true, false, true, false, false, false, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULH_LLRLL :
    checkIsoPath [true, false, true, false, false, true, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULH_LLRLR :
    checkIsoPath [true, false, true, false, false, true, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULH_LLRRL :
    checkIsoPath [true, false, true, false, false, true, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULH_LLRRR :
    checkIsoPath [true, false, true, false, false, true, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULH_LRLLL :
    checkIsoPath [true, false, true, false, true, false, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULH_LRLLR :
    checkIsoPath [true, false, true, false, true, false, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULH_LRLRL :
    checkIsoPath [true, false, true, false, true, false, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULH_LRLRR :
    checkIsoPath [true, false, true, false, true, false, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULH_LRRLL :
    checkIsoPath [true, false, true, false, true, true, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULH_LRRLR :
    checkIsoPath [true, false, true, false, true, true, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULH_LRRRL :
    checkIsoPath [true, false, true, false, true, true, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULH_LRRRR :
    checkIsoPath [true, false, true, false, true, true, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULH_RLLLL :
    checkIsoPath [true, false, true, true, false, false, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULH_RLLLR :
    checkIsoPath [true, false, true, true, false, false, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULH_RLLRL :
    checkIsoPath [true, false, true, true, false, false, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULH_RLLRR :
    checkIsoPath [true, false, true, true, false, false, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULH_RLRLL :
    checkIsoPath [true, false, true, true, false, true, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULH_RLRLR :
    checkIsoPath [true, false, true, true, false, true, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULH_RLRRL :
    checkIsoPath [true, false, true, true, false, true, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULH_RLRRR :
    checkIsoPath [true, false, true, true, false, true, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULH_RRLLL :
    checkIsoPath [true, false, true, true, true, false, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULH_RRLLR :
    checkIsoPath [true, false, true, true, true, false, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULH_RRLRL :
    checkIsoPath [true, false, true, true, true, false, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULH_RRLRR :
    checkIsoPath [true, false, true, true, true, false, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULH_RRRLL :
    checkIsoPath [true, false, true, true, true, true, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULH_RRRLR :
    checkIsoPath [true, false, true, true, true, true, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULH_RRRRL :
    checkIsoPath [true, false, true, true, true, true, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULH_RRRRR :
    checkIsoPath [true, false, true, true, true, true, true, true] coupledSpindleIsoTree = true := by
  decide +kernel

private theorem equiv_ULH_LLLLL :
    checkEquivPath [true, false, true, false, false, false, false, false] coupledSpindleIsoTree 73623 = .some 73984 := by
  decide +kernel
private theorem equiv_ULH_LLLLR :
    checkEquivPath [true, false, true, false, false, false, false, true] coupledSpindleIsoTree 73984 = .some 74342 := by
  decide +kernel
private theorem equiv_ULH_LLLRL :
    checkEquivPath [true, false, true, false, false, false, true, false] coupledSpindleIsoTree 74342 = .some 74745 := by
  decide +kernel
private theorem equiv_ULH_LLLRR :
    checkEquivPath [true, false, true, false, false, false, true, true] coupledSpindleIsoTree 74745 = .some 75197 := by
  decide +kernel
private theorem equiv_ULH_LLRLL :
    checkEquivPath [true, false, true, false, false, true, false, false] coupledSpindleIsoTree 75197 = .some 75570 := by
  decide +kernel
private theorem equiv_ULH_LLRLR :
    checkEquivPath [true, false, true, false, false, true, false, true] coupledSpindleIsoTree 75570 = .some 76027 := by
  decide +kernel
private theorem equiv_ULH_LLRRL :
    checkEquivPath [true, false, true, false, false, true, true, false] coupledSpindleIsoTree 76027 = .some 76424 := by
  decide +kernel
private theorem equiv_ULH_LLRRR :
    checkEquivPath [true, false, true, false, false, true, true, true] coupledSpindleIsoTree 76424 = .some 76869 := by
  decide +kernel
private theorem equiv_ULH_LRLLL :
    checkEquivPath [true, false, true, false, true, false, false, false] coupledSpindleIsoTree 76869 = .some 77236 := by
  decide +kernel
private theorem equiv_ULH_LRLLR :
    checkEquivPath [true, false, true, false, true, false, false, true] coupledSpindleIsoTree 77236 = .some 77610 := by
  decide +kernel
private theorem equiv_ULH_LRLRL :
    checkEquivPath [true, false, true, false, true, false, true, false] coupledSpindleIsoTree 77610 = .some 77982 := by
  decide +kernel
private theorem equiv_ULH_LRLRR :
    checkEquivPath [true, false, true, false, true, false, true, true] coupledSpindleIsoTree 77982 = .some 78349 := by
  decide +kernel
private theorem equiv_ULH_LRRLL :
    checkEquivPath [true, false, true, false, true, true, false, false] coupledSpindleIsoTree 78349 = .some 78729 := by
  decide +kernel
private theorem equiv_ULH_LRRLR :
    checkEquivPath [true, false, true, false, true, true, false, true] coupledSpindleIsoTree 78729 = .some 79128 := by
  decide +kernel
private theorem equiv_ULH_LRRRL :
    checkEquivPath [true, false, true, false, true, true, true, false] coupledSpindleIsoTree 79128 = .some 79530 := by
  decide +kernel
private theorem equiv_ULH_LRRRR :
    checkEquivPath [true, false, true, false, true, true, true, true] coupledSpindleIsoTree 79530 = .some 79932 := by
  decide +kernel
private theorem equiv_ULH_RLLLL :
    checkEquivPath [true, false, true, true, false, false, false, false] coupledSpindleIsoTree 79932 = .some 80307 := by
  decide +kernel
private theorem equiv_ULH_RLLLR :
    checkEquivPath [true, false, true, true, false, false, false, true] coupledSpindleIsoTree 80307 = .some 80708 := by
  decide +kernel
private theorem equiv_ULH_RLLRL :
    checkEquivPath [true, false, true, true, false, false, true, false] coupledSpindleIsoTree 80708 = .some 81091 := by
  decide +kernel
private theorem equiv_ULH_RLLRR :
    checkEquivPath [true, false, true, true, false, false, true, true] coupledSpindleIsoTree 81091 = .some 81481 := by
  decide +kernel
private theorem equiv_ULH_RLRLL :
    checkEquivPath [true, false, true, true, false, true, false, false] coupledSpindleIsoTree 81481 = .some 81880 := by
  decide +kernel
private theorem equiv_ULH_RLRLR :
    checkEquivPath [true, false, true, true, false, true, false, true] coupledSpindleIsoTree 81880 = .some 82301 := by
  decide +kernel
private theorem equiv_ULH_RLRRL :
    checkEquivPath [true, false, true, true, false, true, true, false] coupledSpindleIsoTree 82301 = .some 82677 := by
  decide +kernel
private theorem equiv_ULH_RLRRR :
    checkEquivPath [true, false, true, true, false, true, true, true] coupledSpindleIsoTree 82677 = .some 83061 := by
  decide +kernel
private theorem equiv_ULH_RRLLL :
    checkEquivPath [true, false, true, true, true, false, false, false] coupledSpindleIsoTree 83061 = .some 83548 := by
  decide +kernel
private theorem equiv_ULH_RRLLR :
    checkEquivPath [true, false, true, true, true, false, false, true] coupledSpindleIsoTree 83548 = .some 84019 := by
  decide +kernel
private theorem equiv_ULH_RRLRL :
    checkEquivPath [true, false, true, true, true, false, true, false] coupledSpindleIsoTree 84019 = .some 84445 := by
  decide +kernel
private theorem equiv_ULH_RRLRR :
    checkEquivPath [true, false, true, true, true, false, true, true] coupledSpindleIsoTree 84445 = .some 84831 := by
  decide +kernel
private theorem equiv_ULH_RRRLL :
    checkEquivPath [true, false, true, true, true, true, false, false] coupledSpindleIsoTree 84831 = .some 85228 := by
  decide +kernel
private theorem equiv_ULH_RRRLR :
    checkEquivPath [true, false, true, true, true, true, false, true] coupledSpindleIsoTree 85228 = .some 85622 := by
  decide +kernel
private theorem equiv_ULH_RRRRL :
    checkEquivPath [true, false, true, true, true, true, true, false] coupledSpindleIsoTree 85622 = .some 86017 := by
  decide +kernel
private theorem equiv_ULH_RRRRR :
    checkEquivPath [true, false, true, true, true, true, true, true] coupledSpindleIsoTree 86017 = .some 86381 := by
  decide +kernel

theorem upperLeftHigh_orbits_ok :
    checkIsoPath [true, false, true] coupledSpindleIsoTree = true :=
  (checkIsoPath_merge [true, false, true] coupledSpindleIsoTree (checkIsoPath_merge [true, false, true, false] coupledSpindleIsoTree (checkIsoPath_merge [true, false, true, false, false] coupledSpindleIsoTree (checkIsoPath_merge [true, false, true, false, false, false] coupledSpindleIsoTree (checkIsoPath_merge [true, false, true, false, false, false, false] coupledSpindleIsoTree orbit_ULH_LLLLL orbit_ULH_LLLLR) (checkIsoPath_merge [true, false, true, false, false, false, true] coupledSpindleIsoTree orbit_ULH_LLLRL orbit_ULH_LLLRR)) (checkIsoPath_merge [true, false, true, false, false, true] coupledSpindleIsoTree (checkIsoPath_merge [true, false, true, false, false, true, false] coupledSpindleIsoTree orbit_ULH_LLRLL orbit_ULH_LLRLR) (checkIsoPath_merge [true, false, true, false, false, true, true] coupledSpindleIsoTree orbit_ULH_LLRRL orbit_ULH_LLRRR))) (checkIsoPath_merge [true, false, true, false, true] coupledSpindleIsoTree (checkIsoPath_merge [true, false, true, false, true, false] coupledSpindleIsoTree (checkIsoPath_merge [true, false, true, false, true, false, false] coupledSpindleIsoTree orbit_ULH_LRLLL orbit_ULH_LRLLR) (checkIsoPath_merge [true, false, true, false, true, false, true] coupledSpindleIsoTree orbit_ULH_LRLRL orbit_ULH_LRLRR)) (checkIsoPath_merge [true, false, true, false, true, true] coupledSpindleIsoTree (checkIsoPath_merge [true, false, true, false, true, true, false] coupledSpindleIsoTree orbit_ULH_LRRLL orbit_ULH_LRRLR) (checkIsoPath_merge [true, false, true, false, true, true, true] coupledSpindleIsoTree orbit_ULH_LRRRL orbit_ULH_LRRRR)))) (checkIsoPath_merge [true, false, true, true] coupledSpindleIsoTree (checkIsoPath_merge [true, false, true, true, false] coupledSpindleIsoTree (checkIsoPath_merge [true, false, true, true, false, false] coupledSpindleIsoTree (checkIsoPath_merge [true, false, true, true, false, false, false] coupledSpindleIsoTree orbit_ULH_RLLLL orbit_ULH_RLLLR) (checkIsoPath_merge [true, false, true, true, false, false, true] coupledSpindleIsoTree orbit_ULH_RLLRL orbit_ULH_RLLRR)) (checkIsoPath_merge [true, false, true, true, false, true] coupledSpindleIsoTree (checkIsoPath_merge [true, false, true, true, false, true, false] coupledSpindleIsoTree orbit_ULH_RLRLL orbit_ULH_RLRLR) (checkIsoPath_merge [true, false, true, true, false, true, true] coupledSpindleIsoTree orbit_ULH_RLRRL orbit_ULH_RLRRR))) (checkIsoPath_merge [true, false, true, true, true] coupledSpindleIsoTree (checkIsoPath_merge [true, false, true, true, true, false] coupledSpindleIsoTree (checkIsoPath_merge [true, false, true, true, true, false, false] coupledSpindleIsoTree orbit_ULH_RRLLL orbit_ULH_RRLLR) (checkIsoPath_merge [true, false, true, true, true, false, true] coupledSpindleIsoTree orbit_ULH_RRLRL orbit_ULH_RRLRR)) (checkIsoPath_merge [true, false, true, true, true, true] coupledSpindleIsoTree (checkIsoPath_merge [true, false, true, true, true, true, false] coupledSpindleIsoTree orbit_ULH_RRRLL orbit_ULH_RRRLR) (checkIsoPath_merge [true, false, true, true, true, true, true] coupledSpindleIsoTree orbit_ULH_RRRRL orbit_ULH_RRRRR)))))

theorem upperLeftHigh_equiv_ok :
    checkEquivPath [true, false, true] coupledSpindleIsoTree 73623 = .some 86381 :=
  (checkEquivPath_merge [true, false, true] coupledSpindleIsoTree 73623 79932 86381 (checkEquivPath_merge [true, false, true, false] coupledSpindleIsoTree 73623 76869 79932 (checkEquivPath_merge [true, false, true, false, false] coupledSpindleIsoTree 73623 75197 76869 (checkEquivPath_merge [true, false, true, false, false, false] coupledSpindleIsoTree 73623 74342 75197 (checkEquivPath_merge [true, false, true, false, false, false, false] coupledSpindleIsoTree 73623 73984 74342 equiv_ULH_LLLLL equiv_ULH_LLLLR) (checkEquivPath_merge [true, false, true, false, false, false, true] coupledSpindleIsoTree 74342 74745 75197 equiv_ULH_LLLRL equiv_ULH_LLLRR)) (checkEquivPath_merge [true, false, true, false, false, true] coupledSpindleIsoTree 75197 76027 76869 (checkEquivPath_merge [true, false, true, false, false, true, false] coupledSpindleIsoTree 75197 75570 76027 equiv_ULH_LLRLL equiv_ULH_LLRLR) (checkEquivPath_merge [true, false, true, false, false, true, true] coupledSpindleIsoTree 76027 76424 76869 equiv_ULH_LLRRL equiv_ULH_LLRRR))) (checkEquivPath_merge [true, false, true, false, true] coupledSpindleIsoTree 76869 78349 79932 (checkEquivPath_merge [true, false, true, false, true, false] coupledSpindleIsoTree 76869 77610 78349 (checkEquivPath_merge [true, false, true, false, true, false, false] coupledSpindleIsoTree 76869 77236 77610 equiv_ULH_LRLLL equiv_ULH_LRLLR) (checkEquivPath_merge [true, false, true, false, true, false, true] coupledSpindleIsoTree 77610 77982 78349 equiv_ULH_LRLRL equiv_ULH_LRLRR)) (checkEquivPath_merge [true, false, true, false, true, true] coupledSpindleIsoTree 78349 79128 79932 (checkEquivPath_merge [true, false, true, false, true, true, false] coupledSpindleIsoTree 78349 78729 79128 equiv_ULH_LRRLL equiv_ULH_LRRLR) (checkEquivPath_merge [true, false, true, false, true, true, true] coupledSpindleIsoTree 79128 79530 79932 equiv_ULH_LRRRL equiv_ULH_LRRRR)))) (checkEquivPath_merge [true, false, true, true] coupledSpindleIsoTree 79932 83061 86381 (checkEquivPath_merge [true, false, true, true, false] coupledSpindleIsoTree 79932 81481 83061 (checkEquivPath_merge [true, false, true, true, false, false] coupledSpindleIsoTree 79932 80708 81481 (checkEquivPath_merge [true, false, true, true, false, false, false] coupledSpindleIsoTree 79932 80307 80708 equiv_ULH_RLLLL equiv_ULH_RLLLR) (checkEquivPath_merge [true, false, true, true, false, false, true] coupledSpindleIsoTree 80708 81091 81481 equiv_ULH_RLLRL equiv_ULH_RLLRR)) (checkEquivPath_merge [true, false, true, true, false, true] coupledSpindleIsoTree 81481 82301 83061 (checkEquivPath_merge [true, false, true, true, false, true, false] coupledSpindleIsoTree 81481 81880 82301 equiv_ULH_RLRLL equiv_ULH_RLRLR) (checkEquivPath_merge [true, false, true, true, false, true, true] coupledSpindleIsoTree 82301 82677 83061 equiv_ULH_RLRRL equiv_ULH_RLRRR))) (checkEquivPath_merge [true, false, true, true, true] coupledSpindleIsoTree 83061 84831 86381 (checkEquivPath_merge [true, false, true, true, true, false] coupledSpindleIsoTree 83061 84019 84831 (checkEquivPath_merge [true, false, true, true, true, false, false] coupledSpindleIsoTree 83061 83548 84019 equiv_ULH_RRLLL equiv_ULH_RRLLR) (checkEquivPath_merge [true, false, true, true, true, false, true] coupledSpindleIsoTree 84019 84445 84831 equiv_ULH_RRLRL equiv_ULH_RRLRR)) (checkEquivPath_merge [true, false, true, true, true, true] coupledSpindleIsoTree 84831 85622 86381 (checkEquivPath_merge [true, false, true, true, true, true, false] coupledSpindleIsoTree 84831 85228 85622 equiv_ULH_RRRLL equiv_ULH_RRRLR) (checkEquivPath_merge [true, false, true, true, true, true, true] coupledSpindleIsoTree 85622 86017 86381 equiv_ULH_RRRRL equiv_ULH_RRRRR)))))

end TruthMines.UnitEquilateralTriangleDensity
