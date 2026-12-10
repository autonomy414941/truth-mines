import TruthMines.UnitEquilateralTriangleDensity.DiscreteMaskChecker

/-!
# Planar Isometry Orbit and Bijection Certificate Octant `[true, true, true]`

Certifies zero-sum planar-isometry congruence orbits and bijective `PolyBucketTree` lookup across
all `32` depth-`8` leaves (`indices 98808 .. 110654`) in octant `[true, true, true]`.
-/

set_option autoImplicit false

namespace TruthMines.UnitEquilateralTriangleDensity

private theorem orbit_URH_LLLLL :
    checkIsoPath [true, true, true, false, false, false, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URH_LLLLR :
    checkIsoPath [true, true, true, false, false, false, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URH_LLLRL :
    checkIsoPath [true, true, true, false, false, false, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URH_LLLRR :
    checkIsoPath [true, true, true, false, false, false, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URH_LLRLL :
    checkIsoPath [true, true, true, false, false, true, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URH_LLRLR :
    checkIsoPath [true, true, true, false, false, true, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URH_LLRRL :
    checkIsoPath [true, true, true, false, false, true, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URH_LLRRR :
    checkIsoPath [true, true, true, false, false, true, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URH_LRLLL :
    checkIsoPath [true, true, true, false, true, false, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URH_LRLLR :
    checkIsoPath [true, true, true, false, true, false, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URH_LRLRL :
    checkIsoPath [true, true, true, false, true, false, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URH_LRLRR :
    checkIsoPath [true, true, true, false, true, false, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URH_LRRLL :
    checkIsoPath [true, true, true, false, true, true, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URH_LRRLR :
    checkIsoPath [true, true, true, false, true, true, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URH_LRRRL :
    checkIsoPath [true, true, true, false, true, true, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URH_LRRRR :
    checkIsoPath [true, true, true, false, true, true, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URH_RLLLL :
    checkIsoPath [true, true, true, true, false, false, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URH_RLLLR :
    checkIsoPath [true, true, true, true, false, false, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URH_RLLRL :
    checkIsoPath [true, true, true, true, false, false, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URH_RLLRR :
    checkIsoPath [true, true, true, true, false, false, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URH_RLRLL :
    checkIsoPath [true, true, true, true, false, true, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URH_RLRLR :
    checkIsoPath [true, true, true, true, false, true, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URH_RLRRL :
    checkIsoPath [true, true, true, true, false, true, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URH_RLRRR :
    checkIsoPath [true, true, true, true, false, true, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URH_RRLLL :
    checkIsoPath [true, true, true, true, true, false, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URH_RRLLR :
    checkIsoPath [true, true, true, true, true, false, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URH_RRLRL :
    checkIsoPath [true, true, true, true, true, false, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URH_RRLRR :
    checkIsoPath [true, true, true, true, true, false, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URH_RRRLL :
    checkIsoPath [true, true, true, true, true, true, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URH_RRRLR :
    checkIsoPath [true, true, true, true, true, true, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URH_RRRRL :
    checkIsoPath [true, true, true, true, true, true, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URH_RRRRR :
    checkIsoPath [true, true, true, true, true, true, true, true] coupledSpindleIsoTree = true := by
  decide +kernel

private theorem equiv_URH_LLLLL :
    checkEquivPath [true, true, true, false, false, false, false, false] coupledSpindleIsoTree 98808 = .some 99173 := by
  decide +kernel
private theorem equiv_URH_LLLLR :
    checkEquivPath [true, true, true, false, false, false, false, true] coupledSpindleIsoTree 99173 = .some 99547 := by
  decide +kernel
private theorem equiv_URH_LLLRL :
    checkEquivPath [true, true, true, false, false, false, true, false] coupledSpindleIsoTree 99547 = .some 99913 := by
  decide +kernel
private theorem equiv_URH_LLLRR :
    checkEquivPath [true, true, true, false, false, false, true, true] coupledSpindleIsoTree 99913 = .some 100288 := by
  decide +kernel
private theorem equiv_URH_LLRLL :
    checkEquivPath [true, true, true, false, false, true, false, false] coupledSpindleIsoTree 100288 = .some 100658 := by
  decide +kernel
private theorem equiv_URH_LLRLR :
    checkEquivPath [true, true, true, false, false, true, false, true] coupledSpindleIsoTree 100658 = .some 101029 := by
  decide +kernel
private theorem equiv_URH_LLRRL :
    checkEquivPath [true, true, true, false, false, true, true, false] coupledSpindleIsoTree 101029 = .some 101398 := by
  decide +kernel
private theorem equiv_URH_LLRRR :
    checkEquivPath [true, true, true, false, false, true, true, true] coupledSpindleIsoTree 101398 = .some 101779 := by
  decide +kernel
private theorem equiv_URH_LRLLL :
    checkEquivPath [true, true, true, false, true, false, false, false] coupledSpindleIsoTree 101779 = .some 102148 := by
  decide +kernel
private theorem equiv_URH_LRLLR :
    checkEquivPath [true, true, true, false, true, false, false, true] coupledSpindleIsoTree 102148 = .some 102516 := by
  decide +kernel
private theorem equiv_URH_LRLRL :
    checkEquivPath [true, true, true, false, true, false, true, false] coupledSpindleIsoTree 102516 = .some 102885 := by
  decide +kernel
private theorem equiv_URH_LRLRR :
    checkEquivPath [true, true, true, false, true, false, true, true] coupledSpindleIsoTree 102885 = .some 103260 := by
  decide +kernel
private theorem equiv_URH_LRRLL :
    checkEquivPath [true, true, true, false, true, true, false, false] coupledSpindleIsoTree 103260 = .some 103616 := by
  decide +kernel
private theorem equiv_URH_LRRLR :
    checkEquivPath [true, true, true, false, true, true, false, true] coupledSpindleIsoTree 103616 = .some 103994 := by
  decide +kernel
private theorem equiv_URH_LRRRL :
    checkEquivPath [true, true, true, false, true, true, true, false] coupledSpindleIsoTree 103994 = .some 104373 := by
  decide +kernel
private theorem equiv_URH_LRRRR :
    checkEquivPath [true, true, true, false, true, true, true, true] coupledSpindleIsoTree 104373 = .some 104733 := by
  decide +kernel
private theorem equiv_URH_RLLLL :
    checkEquivPath [true, true, true, true, false, false, false, false] coupledSpindleIsoTree 104733 = .some 105085 := by
  decide +kernel
private theorem equiv_URH_RLLLR :
    checkEquivPath [true, true, true, true, false, false, false, true] coupledSpindleIsoTree 105085 = .some 105439 := by
  decide +kernel
private theorem equiv_URH_RLLRL :
    checkEquivPath [true, true, true, true, false, false, true, false] coupledSpindleIsoTree 105439 = .some 105791 := by
  decide +kernel
private theorem equiv_URH_RLLRR :
    checkEquivPath [true, true, true, true, false, false, true, true] coupledSpindleIsoTree 105791 = .some 106145 := by
  decide +kernel
private theorem equiv_URH_RLRLL :
    checkEquivPath [true, true, true, true, false, true, false, false] coupledSpindleIsoTree 106145 = .some 106500 := by
  decide +kernel
private theorem equiv_URH_RLRLR :
    checkEquivPath [true, true, true, true, false, true, false, true] coupledSpindleIsoTree 106500 = .some 106855 := by
  decide +kernel
private theorem equiv_URH_RLRRL :
    checkEquivPath [true, true, true, true, false, true, true, false] coupledSpindleIsoTree 106855 = .some 107229 := by
  decide +kernel
private theorem equiv_URH_RLRRR :
    checkEquivPath [true, true, true, true, false, true, true, true] coupledSpindleIsoTree 107229 = .some 107587 := by
  decide +kernel
private theorem equiv_URH_RRLLL :
    checkEquivPath [true, true, true, true, true, false, false, false] coupledSpindleIsoTree 107587 = .some 107954 := by
  decide +kernel
private theorem equiv_URH_RRLLR :
    checkEquivPath [true, true, true, true, true, false, false, true] coupledSpindleIsoTree 107954 = .some 108339 := by
  decide +kernel
private theorem equiv_URH_RRLRL :
    checkEquivPath [true, true, true, true, true, false, true, false] coupledSpindleIsoTree 108339 = .some 108734 := by
  decide +kernel
private theorem equiv_URH_RRLRR :
    checkEquivPath [true, true, true, true, true, false, true, true] coupledSpindleIsoTree 108734 = .some 109101 := by
  decide +kernel
private theorem equiv_URH_RRRLL :
    checkEquivPath [true, true, true, true, true, true, false, false] coupledSpindleIsoTree 109101 = .some 109515 := by
  decide +kernel
private theorem equiv_URH_RRRLR :
    checkEquivPath [true, true, true, true, true, true, false, true] coupledSpindleIsoTree 109515 = .some 109896 := by
  decide +kernel
private theorem equiv_URH_RRRRL :
    checkEquivPath [true, true, true, true, true, true, true, false] coupledSpindleIsoTree 109896 = .some 110283 := by
  decide +kernel
private theorem equiv_URH_RRRRR :
    checkEquivPath [true, true, true, true, true, true, true, true] coupledSpindleIsoTree 110283 = .some 110655 := by
  decide +kernel

theorem upperRightHigh_orbits_ok :
    checkIsoPath [true, true, true] coupledSpindleIsoTree = true :=
  (checkIsoPath_merge [true, true, true] coupledSpindleIsoTree (checkIsoPath_merge [true, true, true, false] coupledSpindleIsoTree (checkIsoPath_merge [true, true, true, false, false] coupledSpindleIsoTree (checkIsoPath_merge [true, true, true, false, false, false] coupledSpindleIsoTree (checkIsoPath_merge [true, true, true, false, false, false, false] coupledSpindleIsoTree orbit_URH_LLLLL orbit_URH_LLLLR) (checkIsoPath_merge [true, true, true, false, false, false, true] coupledSpindleIsoTree orbit_URH_LLLRL orbit_URH_LLLRR)) (checkIsoPath_merge [true, true, true, false, false, true] coupledSpindleIsoTree (checkIsoPath_merge [true, true, true, false, false, true, false] coupledSpindleIsoTree orbit_URH_LLRLL orbit_URH_LLRLR) (checkIsoPath_merge [true, true, true, false, false, true, true] coupledSpindleIsoTree orbit_URH_LLRRL orbit_URH_LLRRR))) (checkIsoPath_merge [true, true, true, false, true] coupledSpindleIsoTree (checkIsoPath_merge [true, true, true, false, true, false] coupledSpindleIsoTree (checkIsoPath_merge [true, true, true, false, true, false, false] coupledSpindleIsoTree orbit_URH_LRLLL orbit_URH_LRLLR) (checkIsoPath_merge [true, true, true, false, true, false, true] coupledSpindleIsoTree orbit_URH_LRLRL orbit_URH_LRLRR)) (checkIsoPath_merge [true, true, true, false, true, true] coupledSpindleIsoTree (checkIsoPath_merge [true, true, true, false, true, true, false] coupledSpindleIsoTree orbit_URH_LRRLL orbit_URH_LRRLR) (checkIsoPath_merge [true, true, true, false, true, true, true] coupledSpindleIsoTree orbit_URH_LRRRL orbit_URH_LRRRR)))) (checkIsoPath_merge [true, true, true, true] coupledSpindleIsoTree (checkIsoPath_merge [true, true, true, true, false] coupledSpindleIsoTree (checkIsoPath_merge [true, true, true, true, false, false] coupledSpindleIsoTree (checkIsoPath_merge [true, true, true, true, false, false, false] coupledSpindleIsoTree orbit_URH_RLLLL orbit_URH_RLLLR) (checkIsoPath_merge [true, true, true, true, false, false, true] coupledSpindleIsoTree orbit_URH_RLLRL orbit_URH_RLLRR)) (checkIsoPath_merge [true, true, true, true, false, true] coupledSpindleIsoTree (checkIsoPath_merge [true, true, true, true, false, true, false] coupledSpindleIsoTree orbit_URH_RLRLL orbit_URH_RLRLR) (checkIsoPath_merge [true, true, true, true, false, true, true] coupledSpindleIsoTree orbit_URH_RLRRL orbit_URH_RLRRR))) (checkIsoPath_merge [true, true, true, true, true] coupledSpindleIsoTree (checkIsoPath_merge [true, true, true, true, true, false] coupledSpindleIsoTree (checkIsoPath_merge [true, true, true, true, true, false, false] coupledSpindleIsoTree orbit_URH_RRLLL orbit_URH_RRLLR) (checkIsoPath_merge [true, true, true, true, true, false, true] coupledSpindleIsoTree orbit_URH_RRLRL orbit_URH_RRLRR)) (checkIsoPath_merge [true, true, true, true, true, true] coupledSpindleIsoTree (checkIsoPath_merge [true, true, true, true, true, true, false] coupledSpindleIsoTree orbit_URH_RRRLL orbit_URH_RRRLR) (checkIsoPath_merge [true, true, true, true, true, true, true] coupledSpindleIsoTree orbit_URH_RRRRL orbit_URH_RRRRR)))))

theorem upperRightHigh_equiv_ok :
    checkEquivPath [true, true, true] coupledSpindleIsoTree 98808 = .some 110655 :=
  (checkEquivPath_merge [true, true, true] coupledSpindleIsoTree 98808 104733 110655 (checkEquivPath_merge [true, true, true, false] coupledSpindleIsoTree 98808 101779 104733 (checkEquivPath_merge [true, true, true, false, false] coupledSpindleIsoTree 98808 100288 101779 (checkEquivPath_merge [true, true, true, false, false, false] coupledSpindleIsoTree 98808 99547 100288 (checkEquivPath_merge [true, true, true, false, false, false, false] coupledSpindleIsoTree 98808 99173 99547 equiv_URH_LLLLL equiv_URH_LLLLR) (checkEquivPath_merge [true, true, true, false, false, false, true] coupledSpindleIsoTree 99547 99913 100288 equiv_URH_LLLRL equiv_URH_LLLRR)) (checkEquivPath_merge [true, true, true, false, false, true] coupledSpindleIsoTree 100288 101029 101779 (checkEquivPath_merge [true, true, true, false, false, true, false] coupledSpindleIsoTree 100288 100658 101029 equiv_URH_LLRLL equiv_URH_LLRLR) (checkEquivPath_merge [true, true, true, false, false, true, true] coupledSpindleIsoTree 101029 101398 101779 equiv_URH_LLRRL equiv_URH_LLRRR))) (checkEquivPath_merge [true, true, true, false, true] coupledSpindleIsoTree 101779 103260 104733 (checkEquivPath_merge [true, true, true, false, true, false] coupledSpindleIsoTree 101779 102516 103260 (checkEquivPath_merge [true, true, true, false, true, false, false] coupledSpindleIsoTree 101779 102148 102516 equiv_URH_LRLLL equiv_URH_LRLLR) (checkEquivPath_merge [true, true, true, false, true, false, true] coupledSpindleIsoTree 102516 102885 103260 equiv_URH_LRLRL equiv_URH_LRLRR)) (checkEquivPath_merge [true, true, true, false, true, true] coupledSpindleIsoTree 103260 103994 104733 (checkEquivPath_merge [true, true, true, false, true, true, false] coupledSpindleIsoTree 103260 103616 103994 equiv_URH_LRRLL equiv_URH_LRRLR) (checkEquivPath_merge [true, true, true, false, true, true, true] coupledSpindleIsoTree 103994 104373 104733 equiv_URH_LRRRL equiv_URH_LRRRR)))) (checkEquivPath_merge [true, true, true, true] coupledSpindleIsoTree 104733 107587 110655 (checkEquivPath_merge [true, true, true, true, false] coupledSpindleIsoTree 104733 106145 107587 (checkEquivPath_merge [true, true, true, true, false, false] coupledSpindleIsoTree 104733 105439 106145 (checkEquivPath_merge [true, true, true, true, false, false, false] coupledSpindleIsoTree 104733 105085 105439 equiv_URH_RLLLL equiv_URH_RLLLR) (checkEquivPath_merge [true, true, true, true, false, false, true] coupledSpindleIsoTree 105439 105791 106145 equiv_URH_RLLRL equiv_URH_RLLRR)) (checkEquivPath_merge [true, true, true, true, false, true] coupledSpindleIsoTree 106145 106855 107587 (checkEquivPath_merge [true, true, true, true, false, true, false] coupledSpindleIsoTree 106145 106500 106855 equiv_URH_RLRLL equiv_URH_RLRLR) (checkEquivPath_merge [true, true, true, true, false, true, true] coupledSpindleIsoTree 106855 107229 107587 equiv_URH_RLRRL equiv_URH_RLRRR))) (checkEquivPath_merge [true, true, true, true, true] coupledSpindleIsoTree 107587 109101 110655 (checkEquivPath_merge [true, true, true, true, true, false] coupledSpindleIsoTree 107587 108339 109101 (checkEquivPath_merge [true, true, true, true, true, false, false] coupledSpindleIsoTree 107587 107954 108339 equiv_URH_RRLLL equiv_URH_RRLLR) (checkEquivPath_merge [true, true, true, true, true, false, true] coupledSpindleIsoTree 108339 108734 109101 equiv_URH_RRLRL equiv_URH_RRLRR)) (checkEquivPath_merge [true, true, true, true, true, true] coupledSpindleIsoTree 109101 109896 110655 (checkEquivPath_merge [true, true, true, true, true, true, false] coupledSpindleIsoTree 109101 109515 109896 equiv_URH_RRRLL equiv_URH_RRRLR) (checkEquivPath_merge [true, true, true, true, true, true, true] coupledSpindleIsoTree 109896 110283 110655 equiv_URH_RRRRL equiv_URH_RRRRR)))))

end TruthMines.UnitEquilateralTriangleDensity
