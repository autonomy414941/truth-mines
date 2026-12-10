import TruthMines.UnitEquilateralTriangleDensity.DiscreteMaskChecker

/-!
# Planar Isometry Orbit and Bijection Certificate Octant `[false, true, false]`

Certifies zero-sum planar-isometry congruence orbits and bijective `PolyBucketTree` lookup across
all `32` depth-`8` leaves (`indices 34416 .. 48122`) in octant `[false, true, false]`.
-/

set_option autoImplicit false

namespace TruthMines.UnitEquilateralTriangleDensity

private theorem orbit_LRL_LLLLL :
    checkIsoPath [false, true, false, false, false, false, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRL_LLLLR :
    checkIsoPath [false, true, false, false, false, false, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRL_LLLRL :
    checkIsoPath [false, true, false, false, false, false, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRL_LLLRR :
    checkIsoPath [false, true, false, false, false, false, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRL_LLRLL :
    checkIsoPath [false, true, false, false, false, true, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRL_LLRLR :
    checkIsoPath [false, true, false, false, false, true, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRL_LLRRL :
    checkIsoPath [false, true, false, false, false, true, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRL_LLRRR :
    checkIsoPath [false, true, false, false, false, true, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRL_LRLLL :
    checkIsoPath [false, true, false, false, true, false, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRL_LRLLR :
    checkIsoPath [false, true, false, false, true, false, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRL_LRLRL :
    checkIsoPath [false, true, false, false, true, false, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRL_LRLRR :
    checkIsoPath [false, true, false, false, true, false, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRL_LRRLL :
    checkIsoPath [false, true, false, false, true, true, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRL_LRRLR :
    checkIsoPath [false, true, false, false, true, true, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRL_LRRRL :
    checkIsoPath [false, true, false, false, true, true, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRL_LRRRR :
    checkIsoPath [false, true, false, false, true, true, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRL_RLLLL :
    checkIsoPath [false, true, false, true, false, false, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRL_RLLLR :
    checkIsoPath [false, true, false, true, false, false, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRL_RLLRL :
    checkIsoPath [false, true, false, true, false, false, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRL_RLLRR :
    checkIsoPath [false, true, false, true, false, false, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRL_RLRLL :
    checkIsoPath [false, true, false, true, false, true, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRL_RLRLR :
    checkIsoPath [false, true, false, true, false, true, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRL_RLRRL :
    checkIsoPath [false, true, false, true, false, true, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRL_RLRRR :
    checkIsoPath [false, true, false, true, false, true, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRL_RRLLL :
    checkIsoPath [false, true, false, true, true, false, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRL_RRLLR :
    checkIsoPath [false, true, false, true, true, false, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRL_RRLRL :
    checkIsoPath [false, true, false, true, true, false, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRL_RRLRR :
    checkIsoPath [false, true, false, true, true, false, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRL_RRRLL :
    checkIsoPath [false, true, false, true, true, true, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRL_RRRLR :
    checkIsoPath [false, true, false, true, true, true, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRL_RRRRL :
    checkIsoPath [false, true, false, true, true, true, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRL_RRRRR :
    checkIsoPath [false, true, false, true, true, true, true, true] coupledSpindleIsoTree = true := by
  decide +kernel

private theorem equiv_LRL_LLLLL :
    checkEquivPath [false, true, false, false, false, false, false, false] coupledSpindleIsoTree 34416 = .some 34851 := by
  decide +kernel
private theorem equiv_LRL_LLLLR :
    checkEquivPath [false, true, false, false, false, false, false, true] coupledSpindleIsoTree 34851 = .some 35250 := by
  decide +kernel
private theorem equiv_LRL_LLLRL :
    checkEquivPath [false, true, false, false, false, false, true, false] coupledSpindleIsoTree 35250 = .some 35678 := by
  decide +kernel
private theorem equiv_LRL_LLLRR :
    checkEquivPath [false, true, false, false, false, false, true, true] coupledSpindleIsoTree 35678 = .some 36130 := by
  decide +kernel
private theorem equiv_LRL_LLRLL :
    checkEquivPath [false, true, false, false, false, true, false, false] coupledSpindleIsoTree 36130 = .some 36728 := by
  decide +kernel
private theorem equiv_LRL_LLRLR :
    checkEquivPath [false, true, false, false, false, true, false, true] coupledSpindleIsoTree 36728 = .some 37293 := by
  decide +kernel
private theorem equiv_LRL_LLRRL :
    checkEquivPath [false, true, false, false, false, true, true, false] coupledSpindleIsoTree 37293 = .some 37809 := by
  decide +kernel
private theorem equiv_LRL_LLRRR :
    checkEquivPath [false, true, false, false, false, true, true, true] coupledSpindleIsoTree 37809 = .some 38224 := by
  decide +kernel
private theorem equiv_LRL_LRLLL :
    checkEquivPath [false, true, false, false, true, false, false, false] coupledSpindleIsoTree 38224 = .some 38656 := by
  decide +kernel
private theorem equiv_LRL_LRLLR :
    checkEquivPath [false, true, false, false, true, false, false, true] coupledSpindleIsoTree 38656 = .some 39036 := by
  decide +kernel
private theorem equiv_LRL_LRLRL :
    checkEquivPath [false, true, false, false, true, false, true, false] coupledSpindleIsoTree 39036 = .some 39491 := by
  decide +kernel
private theorem equiv_LRL_LRLRR :
    checkEquivPath [false, true, false, false, true, false, true, true] coupledSpindleIsoTree 39491 = .some 39948 := by
  decide +kernel
private theorem equiv_LRL_LRRLL :
    checkEquivPath [false, true, false, false, true, true, false, false] coupledSpindleIsoTree 39948 = .some 40377 := by
  decide +kernel
private theorem equiv_LRL_LRRLR :
    checkEquivPath [false, true, false, false, true, true, false, true] coupledSpindleIsoTree 40377 = .some 40768 := by
  decide +kernel
private theorem equiv_LRL_LRRRL :
    checkEquivPath [false, true, false, false, true, true, true, false] coupledSpindleIsoTree 40768 = .some 41219 := by
  decide +kernel
private theorem equiv_LRL_LRRRR :
    checkEquivPath [false, true, false, false, true, true, true, true] coupledSpindleIsoTree 41219 = .some 41636 := by
  decide +kernel
private theorem equiv_LRL_RLLLL :
    checkEquivPath [false, true, false, true, false, false, false, false] coupledSpindleIsoTree 41636 = .some 42048 := by
  decide +kernel
private theorem equiv_LRL_RLLLR :
    checkEquivPath [false, true, false, true, false, false, false, true] coupledSpindleIsoTree 42048 = .some 42414 := by
  decide +kernel
private theorem equiv_LRL_RLLRL :
    checkEquivPath [false, true, false, true, false, false, true, false] coupledSpindleIsoTree 42414 = .some 42822 := by
  decide +kernel
private theorem equiv_LRL_RLLRR :
    checkEquivPath [false, true, false, true, false, false, true, true] coupledSpindleIsoTree 42822 = .some 43193 := by
  decide +kernel
private theorem equiv_LRL_RLRLL :
    checkEquivPath [false, true, false, true, false, true, false, false] coupledSpindleIsoTree 43193 = .some 43614 := by
  decide +kernel
private theorem equiv_LRL_RLRLR :
    checkEquivPath [false, true, false, true, false, true, false, true] coupledSpindleIsoTree 43614 = .some 43998 := by
  decide +kernel
private theorem equiv_LRL_RLRRL :
    checkEquivPath [false, true, false, true, false, true, true, false] coupledSpindleIsoTree 43998 = .some 44382 := by
  decide +kernel
private theorem equiv_LRL_RLRRR :
    checkEquivPath [false, true, false, true, false, true, true, true] coupledSpindleIsoTree 44382 = .some 44790 := by
  decide +kernel
private theorem equiv_LRL_RRLLL :
    checkEquivPath [false, true, false, true, true, false, false, false] coupledSpindleIsoTree 44790 = .some 45219 := by
  decide +kernel
private theorem equiv_LRL_RRLLR :
    checkEquivPath [false, true, false, true, true, false, false, true] coupledSpindleIsoTree 45219 = .some 45644 := by
  decide +kernel
private theorem equiv_LRL_RRLRL :
    checkEquivPath [false, true, false, true, true, false, true, false] coupledSpindleIsoTree 45644 = .some 46097 := by
  decide +kernel
private theorem equiv_LRL_RRLRR :
    checkEquivPath [false, true, false, true, true, false, true, true] coupledSpindleIsoTree 46097 = .some 46486 := by
  decide +kernel
private theorem equiv_LRL_RRRLL :
    checkEquivPath [false, true, false, true, true, true, false, false] coupledSpindleIsoTree 46486 = .some 46923 := by
  decide +kernel
private theorem equiv_LRL_RRRLR :
    checkEquivPath [false, true, false, true, true, true, false, true] coupledSpindleIsoTree 46923 = .some 47334 := by
  decide +kernel
private theorem equiv_LRL_RRRRL :
    checkEquivPath [false, true, false, true, true, true, true, false] coupledSpindleIsoTree 47334 = .some 47755 := by
  decide +kernel
private theorem equiv_LRL_RRRRR :
    checkEquivPath [false, true, false, true, true, true, true, true] coupledSpindleIsoTree 47755 = .some 48123 := by
  decide +kernel

theorem lowerRightLow_orbits_ok :
    checkIsoPath [false, true, false] coupledSpindleIsoTree = true :=
  (checkIsoPath_merge [false, true, false] coupledSpindleIsoTree (checkIsoPath_merge [false, true, false, false] coupledSpindleIsoTree (checkIsoPath_merge [false, true, false, false, false] coupledSpindleIsoTree (checkIsoPath_merge [false, true, false, false, false, false] coupledSpindleIsoTree (checkIsoPath_merge [false, true, false, false, false, false, false] coupledSpindleIsoTree orbit_LRL_LLLLL orbit_LRL_LLLLR) (checkIsoPath_merge [false, true, false, false, false, false, true] coupledSpindleIsoTree orbit_LRL_LLLRL orbit_LRL_LLLRR)) (checkIsoPath_merge [false, true, false, false, false, true] coupledSpindleIsoTree (checkIsoPath_merge [false, true, false, false, false, true, false] coupledSpindleIsoTree orbit_LRL_LLRLL orbit_LRL_LLRLR) (checkIsoPath_merge [false, true, false, false, false, true, true] coupledSpindleIsoTree orbit_LRL_LLRRL orbit_LRL_LLRRR))) (checkIsoPath_merge [false, true, false, false, true] coupledSpindleIsoTree (checkIsoPath_merge [false, true, false, false, true, false] coupledSpindleIsoTree (checkIsoPath_merge [false, true, false, false, true, false, false] coupledSpindleIsoTree orbit_LRL_LRLLL orbit_LRL_LRLLR) (checkIsoPath_merge [false, true, false, false, true, false, true] coupledSpindleIsoTree orbit_LRL_LRLRL orbit_LRL_LRLRR)) (checkIsoPath_merge [false, true, false, false, true, true] coupledSpindleIsoTree (checkIsoPath_merge [false, true, false, false, true, true, false] coupledSpindleIsoTree orbit_LRL_LRRLL orbit_LRL_LRRLR) (checkIsoPath_merge [false, true, false, false, true, true, true] coupledSpindleIsoTree orbit_LRL_LRRRL orbit_LRL_LRRRR)))) (checkIsoPath_merge [false, true, false, true] coupledSpindleIsoTree (checkIsoPath_merge [false, true, false, true, false] coupledSpindleIsoTree (checkIsoPath_merge [false, true, false, true, false, false] coupledSpindleIsoTree (checkIsoPath_merge [false, true, false, true, false, false, false] coupledSpindleIsoTree orbit_LRL_RLLLL orbit_LRL_RLLLR) (checkIsoPath_merge [false, true, false, true, false, false, true] coupledSpindleIsoTree orbit_LRL_RLLRL orbit_LRL_RLLRR)) (checkIsoPath_merge [false, true, false, true, false, true] coupledSpindleIsoTree (checkIsoPath_merge [false, true, false, true, false, true, false] coupledSpindleIsoTree orbit_LRL_RLRLL orbit_LRL_RLRLR) (checkIsoPath_merge [false, true, false, true, false, true, true] coupledSpindleIsoTree orbit_LRL_RLRRL orbit_LRL_RLRRR))) (checkIsoPath_merge [false, true, false, true, true] coupledSpindleIsoTree (checkIsoPath_merge [false, true, false, true, true, false] coupledSpindleIsoTree (checkIsoPath_merge [false, true, false, true, true, false, false] coupledSpindleIsoTree orbit_LRL_RRLLL orbit_LRL_RRLLR) (checkIsoPath_merge [false, true, false, true, true, false, true] coupledSpindleIsoTree orbit_LRL_RRLRL orbit_LRL_RRLRR)) (checkIsoPath_merge [false, true, false, true, true, true] coupledSpindleIsoTree (checkIsoPath_merge [false, true, false, true, true, true, false] coupledSpindleIsoTree orbit_LRL_RRRLL orbit_LRL_RRRLR) (checkIsoPath_merge [false, true, false, true, true, true, true] coupledSpindleIsoTree orbit_LRL_RRRRL orbit_LRL_RRRRR)))))

theorem lowerRightLow_equiv_ok :
    checkEquivPath [false, true, false] coupledSpindleIsoTree 34416 = .some 48123 :=
  (checkEquivPath_merge [false, true, false] coupledSpindleIsoTree 34416 41636 48123 (checkEquivPath_merge [false, true, false, false] coupledSpindleIsoTree 34416 38224 41636 (checkEquivPath_merge [false, true, false, false, false] coupledSpindleIsoTree 34416 36130 38224 (checkEquivPath_merge [false, true, false, false, false, false] coupledSpindleIsoTree 34416 35250 36130 (checkEquivPath_merge [false, true, false, false, false, false, false] coupledSpindleIsoTree 34416 34851 35250 equiv_LRL_LLLLL equiv_LRL_LLLLR) (checkEquivPath_merge [false, true, false, false, false, false, true] coupledSpindleIsoTree 35250 35678 36130 equiv_LRL_LLLRL equiv_LRL_LLLRR)) (checkEquivPath_merge [false, true, false, false, false, true] coupledSpindleIsoTree 36130 37293 38224 (checkEquivPath_merge [false, true, false, false, false, true, false] coupledSpindleIsoTree 36130 36728 37293 equiv_LRL_LLRLL equiv_LRL_LLRLR) (checkEquivPath_merge [false, true, false, false, false, true, true] coupledSpindleIsoTree 37293 37809 38224 equiv_LRL_LLRRL equiv_LRL_LLRRR))) (checkEquivPath_merge [false, true, false, false, true] coupledSpindleIsoTree 38224 39948 41636 (checkEquivPath_merge [false, true, false, false, true, false] coupledSpindleIsoTree 38224 39036 39948 (checkEquivPath_merge [false, true, false, false, true, false, false] coupledSpindleIsoTree 38224 38656 39036 equiv_LRL_LRLLL equiv_LRL_LRLLR) (checkEquivPath_merge [false, true, false, false, true, false, true] coupledSpindleIsoTree 39036 39491 39948 equiv_LRL_LRLRL equiv_LRL_LRLRR)) (checkEquivPath_merge [false, true, false, false, true, true] coupledSpindleIsoTree 39948 40768 41636 (checkEquivPath_merge [false, true, false, false, true, true, false] coupledSpindleIsoTree 39948 40377 40768 equiv_LRL_LRRLL equiv_LRL_LRRLR) (checkEquivPath_merge [false, true, false, false, true, true, true] coupledSpindleIsoTree 40768 41219 41636 equiv_LRL_LRRRL equiv_LRL_LRRRR)))) (checkEquivPath_merge [false, true, false, true] coupledSpindleIsoTree 41636 44790 48123 (checkEquivPath_merge [false, true, false, true, false] coupledSpindleIsoTree 41636 43193 44790 (checkEquivPath_merge [false, true, false, true, false, false] coupledSpindleIsoTree 41636 42414 43193 (checkEquivPath_merge [false, true, false, true, false, false, false] coupledSpindleIsoTree 41636 42048 42414 equiv_LRL_RLLLL equiv_LRL_RLLLR) (checkEquivPath_merge [false, true, false, true, false, false, true] coupledSpindleIsoTree 42414 42822 43193 equiv_LRL_RLLRL equiv_LRL_RLLRR)) (checkEquivPath_merge [false, true, false, true, false, true] coupledSpindleIsoTree 43193 43998 44790 (checkEquivPath_merge [false, true, false, true, false, true, false] coupledSpindleIsoTree 43193 43614 43998 equiv_LRL_RLRLL equiv_LRL_RLRLR) (checkEquivPath_merge [false, true, false, true, false, true, true] coupledSpindleIsoTree 43998 44382 44790 equiv_LRL_RLRRL equiv_LRL_RLRRR))) (checkEquivPath_merge [false, true, false, true, true] coupledSpindleIsoTree 44790 46486 48123 (checkEquivPath_merge [false, true, false, true, true, false] coupledSpindleIsoTree 44790 45644 46486 (checkEquivPath_merge [false, true, false, true, true, false, false] coupledSpindleIsoTree 44790 45219 45644 equiv_LRL_RRLLL equiv_LRL_RRLLR) (checkEquivPath_merge [false, true, false, true, true, false, true] coupledSpindleIsoTree 45644 46097 46486 equiv_LRL_RRLRL equiv_LRL_RRLRR)) (checkEquivPath_merge [false, true, false, true, true, true] coupledSpindleIsoTree 46486 47334 48123 (checkEquivPath_merge [false, true, false, true, true, true, false] coupledSpindleIsoTree 46486 46923 47334 equiv_LRL_RRRLL equiv_LRL_RRRLR) (checkEquivPath_merge [false, true, false, true, true, true, true] coupledSpindleIsoTree 47334 47755 48123 equiv_LRL_RRRRL equiv_LRL_RRRRR)))))

end TruthMines.UnitEquilateralTriangleDensity
