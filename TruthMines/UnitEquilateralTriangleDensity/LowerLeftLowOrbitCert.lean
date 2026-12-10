import TruthMines.UnitEquilateralTriangleDensity.DiscreteMaskChecker

/-!
# Planar Isometry Orbit and Bijection Certificate Octant `[false, false, false]`

Certifies zero-sum planar-isometry congruence orbits and bijective `PolyBucketTree` lookup across
all `32` depth-`8` leaves (`indices 276 .. 20172`) in octant `[false, false, false]`.
-/

set_option autoImplicit false

namespace TruthMines.UnitEquilateralTriangleDensity

private theorem orbit_LLL_LLLLL :
    checkIsoPath [false, false, false, false, false, false, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLL_LLLLR :
    checkIsoPath [false, false, false, false, false, false, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLL_LLLRL :
    checkIsoPath [false, false, false, false, false, false, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLL_LLLRR :
    checkIsoPath [false, false, false, false, false, false, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLL_LLRLL :
    checkIsoPath [false, false, false, false, false, true, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLL_LLRLR :
    checkIsoPath [false, false, false, false, false, true, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLL_LLRRL :
    checkIsoPath [false, false, false, false, false, true, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLL_LLRRR :
    checkIsoPath [false, false, false, false, false, true, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLL_LRLLL :
    checkIsoPath [false, false, false, false, true, false, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLL_LRLLR :
    checkIsoPath [false, false, false, false, true, false, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLL_LRLRL :
    checkIsoPath [false, false, false, false, true, false, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLL_LRLRR :
    checkIsoPath [false, false, false, false, true, false, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLL_LRRLL :
    checkIsoPath [false, false, false, false, true, true, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLL_LRRLR :
    checkIsoPath [false, false, false, false, true, true, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLL_LRRRL :
    checkIsoPath [false, false, false, false, true, true, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLL_LRRRR :
    checkIsoPath [false, false, false, false, true, true, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLL_RLLLL :
    checkIsoPath [false, false, false, true, false, false, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLL_RLLLR :
    checkIsoPath [false, false, false, true, false, false, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLL_RLLRL :
    checkIsoPath [false, false, false, true, false, false, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLL_RLLRR :
    checkIsoPath [false, false, false, true, false, false, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLL_RLRLL :
    checkIsoPath [false, false, false, true, false, true, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLL_RLRLR :
    checkIsoPath [false, false, false, true, false, true, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLL_RLRRL :
    checkIsoPath [false, false, false, true, false, true, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLL_RLRRR :
    checkIsoPath [false, false, false, true, false, true, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLL_RRLLL :
    checkIsoPath [false, false, false, true, true, false, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLL_RRLLR :
    checkIsoPath [false, false, false, true, true, false, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLL_RRLRL :
    checkIsoPath [false, false, false, true, true, false, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLL_RRLRR :
    checkIsoPath [false, false, false, true, true, false, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLL_RRRLL :
    checkIsoPath [false, false, false, true, true, true, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLL_RRRLR :
    checkIsoPath [false, false, false, true, true, true, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLL_RRRRL :
    checkIsoPath [false, false, false, true, true, true, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLL_RRRRR :
    checkIsoPath [false, false, false, true, true, true, true, true] coupledSpindleIsoTree = true := by
  decide +kernel

private theorem equiv_LLL_LLLLL :
    checkEquivPath [false, false, false, false, false, false, false, false] coupledSpindleIsoTree 276 = .some 2248 := by
  decide +kernel
private theorem equiv_LLL_LLLLR :
    checkEquivPath [false, false, false, false, false, false, false, true] coupledSpindleIsoTree 2248 = .some 3738 := by
  decide +kernel
private theorem equiv_LLL_LLLRL :
    checkEquivPath [false, false, false, false, false, false, true, false] coupledSpindleIsoTree 3738 = .some 5024 := by
  decide +kernel
private theorem equiv_LLL_LLLRR :
    checkEquivPath [false, false, false, false, false, false, true, true] coupledSpindleIsoTree 5024 = .some 5813 := by
  decide +kernel
private theorem equiv_LLL_LLRLL :
    checkEquivPath [false, false, false, false, false, true, false, false] coupledSpindleIsoTree 5813 = .some 6390 := by
  decide +kernel
private theorem equiv_LLL_LLRLR :
    checkEquivPath [false, false, false, false, false, true, false, true] coupledSpindleIsoTree 6390 = .some 6884 := by
  decide +kernel
private theorem equiv_LLL_LLRRL :
    checkEquivPath [false, false, false, false, false, true, true, false] coupledSpindleIsoTree 6884 = .some 7424 := by
  decide +kernel
private theorem equiv_LLL_LLRRR :
    checkEquivPath [false, false, false, false, false, true, true, true] coupledSpindleIsoTree 7424 = .some 8026 := by
  decide +kernel
private theorem equiv_LLL_LRLLL :
    checkEquivPath [false, false, false, false, true, false, false, false] coupledSpindleIsoTree 8026 = .some 8530 := by
  decide +kernel
private theorem equiv_LLL_LRLLR :
    checkEquivPath [false, false, false, false, true, false, false, true] coupledSpindleIsoTree 8530 = .some 9167 := by
  decide +kernel
private theorem equiv_LLL_LRLRL :
    checkEquivPath [false, false, false, false, true, false, true, false] coupledSpindleIsoTree 9167 = .some 9689 := by
  decide +kernel
private theorem equiv_LLL_LRLRR :
    checkEquivPath [false, false, false, false, true, false, true, true] coupledSpindleIsoTree 9689 = .some 10178 := by
  decide +kernel
private theorem equiv_LLL_LRRLL :
    checkEquivPath [false, false, false, false, true, true, false, false] coupledSpindleIsoTree 10178 = .some 10999 := by
  decide +kernel
private theorem equiv_LLL_LRRLR :
    checkEquivPath [false, false, false, false, true, true, false, true] coupledSpindleIsoTree 10999 = .some 11610 := by
  decide +kernel
private theorem equiv_LLL_LRRRL :
    checkEquivPath [false, false, false, false, true, true, true, false] coupledSpindleIsoTree 11610 = .some 12147 := by
  decide +kernel
private theorem equiv_LLL_LRRRR :
    checkEquivPath [false, false, false, false, true, true, true, true] coupledSpindleIsoTree 12147 = .some 12625 := by
  decide +kernel
private theorem equiv_LLL_RLLLL :
    checkEquivPath [false, false, false, true, false, false, false, false] coupledSpindleIsoTree 12625 = .some 13089 := by
  decide +kernel
private theorem equiv_LLL_RLLLR :
    checkEquivPath [false, false, false, true, false, false, false, true] coupledSpindleIsoTree 13089 = .some 13690 := by
  decide +kernel
private theorem equiv_LLL_RLLRL :
    checkEquivPath [false, false, false, true, false, false, true, false] coupledSpindleIsoTree 13690 = .some 14289 := by
  decide +kernel
private theorem equiv_LLL_RLLRR :
    checkEquivPath [false, false, false, true, false, false, true, true] coupledSpindleIsoTree 14289 = .some 14777 := by
  decide +kernel
private theorem equiv_LLL_RLRLL :
    checkEquivPath [false, false, false, true, false, true, false, false] coupledSpindleIsoTree 14777 = .some 15241 := by
  decide +kernel
private theorem equiv_LLL_RLRLR :
    checkEquivPath [false, false, false, true, false, true, false, true] coupledSpindleIsoTree 15241 = .some 15716 := by
  decide +kernel
private theorem equiv_LLL_RLRRL :
    checkEquivPath [false, false, false, true, false, true, true, false] coupledSpindleIsoTree 15716 = .some 16211 := by
  decide +kernel
private theorem equiv_LLL_RLRRR :
    checkEquivPath [false, false, false, true, false, true, true, true] coupledSpindleIsoTree 16211 = .some 16604 := by
  decide +kernel
private theorem equiv_LLL_RRLLL :
    checkEquivPath [false, false, false, true, true, false, false, false] coupledSpindleIsoTree 16604 = .some 17062 := by
  decide +kernel
private theorem equiv_LLL_RRLLR :
    checkEquivPath [false, false, false, true, true, false, false, true] coupledSpindleIsoTree 17062 = .some 17521 := by
  decide +kernel
private theorem equiv_LLL_RRLRL :
    checkEquivPath [false, false, false, true, true, false, true, false] coupledSpindleIsoTree 17521 = .some 17932 := by
  decide +kernel
private theorem equiv_LLL_RRLRR :
    checkEquivPath [false, false, false, true, true, false, true, true] coupledSpindleIsoTree 17932 = .some 18341 := by
  decide +kernel
private theorem equiv_LLL_RRRLL :
    checkEquivPath [false, false, false, true, true, true, false, false] coupledSpindleIsoTree 18341 = .some 18846 := by
  decide +kernel
private theorem equiv_LLL_RRRLR :
    checkEquivPath [false, false, false, true, true, true, false, true] coupledSpindleIsoTree 18846 = .some 19229 := by
  decide +kernel
private theorem equiv_LLL_RRRRL :
    checkEquivPath [false, false, false, true, true, true, true, false] coupledSpindleIsoTree 19229 = .some 19687 := by
  decide +kernel
private theorem equiv_LLL_RRRRR :
    checkEquivPath [false, false, false, true, true, true, true, true] coupledSpindleIsoTree 19687 = .some 20173 := by
  decide +kernel

theorem lowerLeftLow_orbits_ok :
    checkIsoPath [false, false, false] coupledSpindleIsoTree = true :=
  (checkIsoPath_merge [false, false, false] coupledSpindleIsoTree (checkIsoPath_merge [false, false, false, false] coupledSpindleIsoTree (checkIsoPath_merge [false, false, false, false, false] coupledSpindleIsoTree (checkIsoPath_merge [false, false, false, false, false, false] coupledSpindleIsoTree (checkIsoPath_merge [false, false, false, false, false, false, false] coupledSpindleIsoTree orbit_LLL_LLLLL orbit_LLL_LLLLR) (checkIsoPath_merge [false, false, false, false, false, false, true] coupledSpindleIsoTree orbit_LLL_LLLRL orbit_LLL_LLLRR)) (checkIsoPath_merge [false, false, false, false, false, true] coupledSpindleIsoTree (checkIsoPath_merge [false, false, false, false, false, true, false] coupledSpindleIsoTree orbit_LLL_LLRLL orbit_LLL_LLRLR) (checkIsoPath_merge [false, false, false, false, false, true, true] coupledSpindleIsoTree orbit_LLL_LLRRL orbit_LLL_LLRRR))) (checkIsoPath_merge [false, false, false, false, true] coupledSpindleIsoTree (checkIsoPath_merge [false, false, false, false, true, false] coupledSpindleIsoTree (checkIsoPath_merge [false, false, false, false, true, false, false] coupledSpindleIsoTree orbit_LLL_LRLLL orbit_LLL_LRLLR) (checkIsoPath_merge [false, false, false, false, true, false, true] coupledSpindleIsoTree orbit_LLL_LRLRL orbit_LLL_LRLRR)) (checkIsoPath_merge [false, false, false, false, true, true] coupledSpindleIsoTree (checkIsoPath_merge [false, false, false, false, true, true, false] coupledSpindleIsoTree orbit_LLL_LRRLL orbit_LLL_LRRLR) (checkIsoPath_merge [false, false, false, false, true, true, true] coupledSpindleIsoTree orbit_LLL_LRRRL orbit_LLL_LRRRR)))) (checkIsoPath_merge [false, false, false, true] coupledSpindleIsoTree (checkIsoPath_merge [false, false, false, true, false] coupledSpindleIsoTree (checkIsoPath_merge [false, false, false, true, false, false] coupledSpindleIsoTree (checkIsoPath_merge [false, false, false, true, false, false, false] coupledSpindleIsoTree orbit_LLL_RLLLL orbit_LLL_RLLLR) (checkIsoPath_merge [false, false, false, true, false, false, true] coupledSpindleIsoTree orbit_LLL_RLLRL orbit_LLL_RLLRR)) (checkIsoPath_merge [false, false, false, true, false, true] coupledSpindleIsoTree (checkIsoPath_merge [false, false, false, true, false, true, false] coupledSpindleIsoTree orbit_LLL_RLRLL orbit_LLL_RLRLR) (checkIsoPath_merge [false, false, false, true, false, true, true] coupledSpindleIsoTree orbit_LLL_RLRRL orbit_LLL_RLRRR))) (checkIsoPath_merge [false, false, false, true, true] coupledSpindleIsoTree (checkIsoPath_merge [false, false, false, true, true, false] coupledSpindleIsoTree (checkIsoPath_merge [false, false, false, true, true, false, false] coupledSpindleIsoTree orbit_LLL_RRLLL orbit_LLL_RRLLR) (checkIsoPath_merge [false, false, false, true, true, false, true] coupledSpindleIsoTree orbit_LLL_RRLRL orbit_LLL_RRLRR)) (checkIsoPath_merge [false, false, false, true, true, true] coupledSpindleIsoTree (checkIsoPath_merge [false, false, false, true, true, true, false] coupledSpindleIsoTree orbit_LLL_RRRLL orbit_LLL_RRRLR) (checkIsoPath_merge [false, false, false, true, true, true, true] coupledSpindleIsoTree orbit_LLL_RRRRL orbit_LLL_RRRRR)))))

theorem lowerLeftLow_equiv_ok :
    checkEquivPath [false, false, false] coupledSpindleIsoTree 276 = .some 20173 :=
  (checkEquivPath_merge [false, false, false] coupledSpindleIsoTree 276 12625 20173 (checkEquivPath_merge [false, false, false, false] coupledSpindleIsoTree 276 8026 12625 (checkEquivPath_merge [false, false, false, false, false] coupledSpindleIsoTree 276 5813 8026 (checkEquivPath_merge [false, false, false, false, false, false] coupledSpindleIsoTree 276 3738 5813 (checkEquivPath_merge [false, false, false, false, false, false, false] coupledSpindleIsoTree 276 2248 3738 equiv_LLL_LLLLL equiv_LLL_LLLLR) (checkEquivPath_merge [false, false, false, false, false, false, true] coupledSpindleIsoTree 3738 5024 5813 equiv_LLL_LLLRL equiv_LLL_LLLRR)) (checkEquivPath_merge [false, false, false, false, false, true] coupledSpindleIsoTree 5813 6884 8026 (checkEquivPath_merge [false, false, false, false, false, true, false] coupledSpindleIsoTree 5813 6390 6884 equiv_LLL_LLRLL equiv_LLL_LLRLR) (checkEquivPath_merge [false, false, false, false, false, true, true] coupledSpindleIsoTree 6884 7424 8026 equiv_LLL_LLRRL equiv_LLL_LLRRR))) (checkEquivPath_merge [false, false, false, false, true] coupledSpindleIsoTree 8026 10178 12625 (checkEquivPath_merge [false, false, false, false, true, false] coupledSpindleIsoTree 8026 9167 10178 (checkEquivPath_merge [false, false, false, false, true, false, false] coupledSpindleIsoTree 8026 8530 9167 equiv_LLL_LRLLL equiv_LLL_LRLLR) (checkEquivPath_merge [false, false, false, false, true, false, true] coupledSpindleIsoTree 9167 9689 10178 equiv_LLL_LRLRL equiv_LLL_LRLRR)) (checkEquivPath_merge [false, false, false, false, true, true] coupledSpindleIsoTree 10178 11610 12625 (checkEquivPath_merge [false, false, false, false, true, true, false] coupledSpindleIsoTree 10178 10999 11610 equiv_LLL_LRRLL equiv_LLL_LRRLR) (checkEquivPath_merge [false, false, false, false, true, true, true] coupledSpindleIsoTree 11610 12147 12625 equiv_LLL_LRRRL equiv_LLL_LRRRR)))) (checkEquivPath_merge [false, false, false, true] coupledSpindleIsoTree 12625 16604 20173 (checkEquivPath_merge [false, false, false, true, false] coupledSpindleIsoTree 12625 14777 16604 (checkEquivPath_merge [false, false, false, true, false, false] coupledSpindleIsoTree 12625 13690 14777 (checkEquivPath_merge [false, false, false, true, false, false, false] coupledSpindleIsoTree 12625 13089 13690 equiv_LLL_RLLLL equiv_LLL_RLLLR) (checkEquivPath_merge [false, false, false, true, false, false, true] coupledSpindleIsoTree 13690 14289 14777 equiv_LLL_RLLRL equiv_LLL_RLLRR)) (checkEquivPath_merge [false, false, false, true, false, true] coupledSpindleIsoTree 14777 15716 16604 (checkEquivPath_merge [false, false, false, true, false, true, false] coupledSpindleIsoTree 14777 15241 15716 equiv_LLL_RLRLL equiv_LLL_RLRLR) (checkEquivPath_merge [false, false, false, true, false, true, true] coupledSpindleIsoTree 15716 16211 16604 equiv_LLL_RLRRL equiv_LLL_RLRRR))) (checkEquivPath_merge [false, false, false, true, true] coupledSpindleIsoTree 16604 18341 20173 (checkEquivPath_merge [false, false, false, true, true, false] coupledSpindleIsoTree 16604 17521 18341 (checkEquivPath_merge [false, false, false, true, true, false, false] coupledSpindleIsoTree 16604 17062 17521 equiv_LLL_RRLLL equiv_LLL_RRLLR) (checkEquivPath_merge [false, false, false, true, true, false, true] coupledSpindleIsoTree 17521 17932 18341 equiv_LLL_RRLRL equiv_LLL_RRLRR)) (checkEquivPath_merge [false, false, false, true, true, true] coupledSpindleIsoTree 18341 19229 20173 (checkEquivPath_merge [false, false, false, true, true, true, false] coupledSpindleIsoTree 18341 18846 19229 equiv_LLL_RRRLL equiv_LLL_RRRLR) (checkEquivPath_merge [false, false, false, true, true, true, true] coupledSpindleIsoTree 19229 19687 20173 equiv_LLL_RRRRL equiv_LLL_RRRRR)))))

end TruthMines.UnitEquilateralTriangleDensity
