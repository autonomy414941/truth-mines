import TruthMines.UnitEquilateralTriangleDensity.DiscreteMaskChecker

/-!
# Planar Isometry Orbit and Bijection Certificate Octant `[true, false, false]`

Certifies zero-sum planar-isometry congruence orbits and bijective `PolyBucketTree` lookup across
all `32` depth-`8` leaves (`indices 60876 .. 73622`) in octant `[true, false, false]`.
-/

set_option autoImplicit false

namespace TruthMines.UnitEquilateralTriangleDensity

private theorem orbit_ULL_LLLLL :
    checkIsoPath [true, false, false, false, false, false, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULL_LLLLR :
    checkIsoPath [true, false, false, false, false, false, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULL_LLLRL :
    checkIsoPath [true, false, false, false, false, false, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULL_LLLRR :
    checkIsoPath [true, false, false, false, false, false, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULL_LLRLL :
    checkIsoPath [true, false, false, false, false, true, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULL_LLRLR :
    checkIsoPath [true, false, false, false, false, true, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULL_LLRRL :
    checkIsoPath [true, false, false, false, false, true, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULL_LLRRR :
    checkIsoPath [true, false, false, false, false, true, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULL_LRLLL :
    checkIsoPath [true, false, false, false, true, false, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULL_LRLLR :
    checkIsoPath [true, false, false, false, true, false, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULL_LRLRL :
    checkIsoPath [true, false, false, false, true, false, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULL_LRLRR :
    checkIsoPath [true, false, false, false, true, false, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULL_LRRLL :
    checkIsoPath [true, false, false, false, true, true, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULL_LRRLR :
    checkIsoPath [true, false, false, false, true, true, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULL_LRRRL :
    checkIsoPath [true, false, false, false, true, true, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULL_LRRRR :
    checkIsoPath [true, false, false, false, true, true, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULL_RLLLL :
    checkIsoPath [true, false, false, true, false, false, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULL_RLLLR :
    checkIsoPath [true, false, false, true, false, false, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULL_RLLRL :
    checkIsoPath [true, false, false, true, false, false, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULL_RLLRR :
    checkIsoPath [true, false, false, true, false, false, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULL_RLRLL :
    checkIsoPath [true, false, false, true, false, true, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULL_RLRLR :
    checkIsoPath [true, false, false, true, false, true, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULL_RLRRL :
    checkIsoPath [true, false, false, true, false, true, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULL_RLRRR :
    checkIsoPath [true, false, false, true, false, true, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULL_RRLLL :
    checkIsoPath [true, false, false, true, true, false, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULL_RRLLR :
    checkIsoPath [true, false, false, true, true, false, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULL_RRLRL :
    checkIsoPath [true, false, false, true, true, false, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULL_RRLRR :
    checkIsoPath [true, false, false, true, true, false, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULL_RRRLL :
    checkIsoPath [true, false, false, true, true, true, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULL_RRRLR :
    checkIsoPath [true, false, false, true, true, true, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULL_RRRRL :
    checkIsoPath [true, false, false, true, true, true, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_ULL_RRRRR :
    checkIsoPath [true, false, false, true, true, true, true, true] coupledSpindleIsoTree = true := by
  decide +kernel

private theorem equiv_ULL_LLLLL :
    checkEquivPath [true, false, false, false, false, false, false, false] coupledSpindleIsoTree 60876 = .some 61331 := by
  decide +kernel
private theorem equiv_ULL_LLLLR :
    checkEquivPath [true, false, false, false, false, false, false, true] coupledSpindleIsoTree 61331 = .some 61756 := by
  decide +kernel
private theorem equiv_ULL_LLLRL :
    checkEquivPath [true, false, false, false, false, false, true, false] coupledSpindleIsoTree 61756 = .some 62152 := by
  decide +kernel
private theorem equiv_ULL_LLLRR :
    checkEquivPath [true, false, false, false, false, false, true, true] coupledSpindleIsoTree 62152 = .some 62516 := by
  decide +kernel
private theorem equiv_ULL_LLRLL :
    checkEquivPath [true, false, false, false, false, true, false, false] coupledSpindleIsoTree 62516 = .some 62877 := by
  decide +kernel
private theorem equiv_ULL_LLRLR :
    checkEquivPath [true, false, false, false, false, true, false, true] coupledSpindleIsoTree 62877 = .some 63237 := by
  decide +kernel
private theorem equiv_ULL_LLRRL :
    checkEquivPath [true, false, false, false, false, true, true, false] coupledSpindleIsoTree 63237 = .some 63601 := by
  decide +kernel
private theorem equiv_ULL_LLRRR :
    checkEquivPath [true, false, false, false, false, true, true, true] coupledSpindleIsoTree 63601 = .some 63965 := by
  decide +kernel
private theorem equiv_ULL_LRLLL :
    checkEquivPath [true, false, false, false, true, false, false, false] coupledSpindleIsoTree 63965 = .some 64373 := by
  decide +kernel
private theorem equiv_ULL_LRLLR :
    checkEquivPath [true, false, false, false, true, false, false, true] coupledSpindleIsoTree 64373 = .some 64794 := by
  decide +kernel
private theorem equiv_ULL_LRLRL :
    checkEquivPath [true, false, false, false, true, false, true, false] coupledSpindleIsoTree 64794 = .some 65198 := by
  decide +kernel
private theorem equiv_ULL_LRLRR :
    checkEquivPath [true, false, false, false, true, false, true, true] coupledSpindleIsoTree 65198 = .some 65624 := by
  decide +kernel
private theorem equiv_ULL_LRRLL :
    checkEquivPath [true, false, false, false, true, true, false, false] coupledSpindleIsoTree 65624 = .some 65996 := by
  decide +kernel
private theorem equiv_ULL_LRRLR :
    checkEquivPath [true, false, false, false, true, true, false, true] coupledSpindleIsoTree 65996 = .some 66353 := by
  decide +kernel
private theorem equiv_ULL_LRRRL :
    checkEquivPath [true, false, false, false, true, true, true, false] coupledSpindleIsoTree 66353 = .some 66707 := by
  decide +kernel
private theorem equiv_ULL_LRRRR :
    checkEquivPath [true, false, false, false, true, true, true, true] coupledSpindleIsoTree 66707 = .some 67064 := by
  decide +kernel
private theorem equiv_ULL_RLLLL :
    checkEquivPath [true, false, false, true, false, false, false, false] coupledSpindleIsoTree 67064 = .some 67514 := by
  decide +kernel
private theorem equiv_ULL_RLLLR :
    checkEquivPath [true, false, false, true, false, false, false, true] coupledSpindleIsoTree 67514 = .some 67932 := by
  decide +kernel
private theorem equiv_ULL_RLLRL :
    checkEquivPath [true, false, false, true, false, false, true, false] coupledSpindleIsoTree 67932 = .some 68321 := by
  decide +kernel
private theorem equiv_ULL_RLLRR :
    checkEquivPath [true, false, false, true, false, false, true, true] coupledSpindleIsoTree 68321 = .some 68809 := by
  decide +kernel
private theorem equiv_ULL_RLRLL :
    checkEquivPath [true, false, false, true, false, true, false, false] coupledSpindleIsoTree 68809 = .some 69291 := by
  decide +kernel
private theorem equiv_ULL_RLRLR :
    checkEquivPath [true, false, false, true, false, true, false, true] coupledSpindleIsoTree 69291 = .some 69687 := by
  decide +kernel
private theorem equiv_ULL_RLRRL :
    checkEquivPath [true, false, false, true, false, true, true, false] coupledSpindleIsoTree 69687 = .some 70113 := by
  decide +kernel
private theorem equiv_ULL_RLRRR :
    checkEquivPath [true, false, false, true, false, true, true, true] coupledSpindleIsoTree 70113 = .some 70513 := by
  decide +kernel
private theorem equiv_ULL_RRLLL :
    checkEquivPath [true, false, false, true, true, false, false, false] coupledSpindleIsoTree 70513 = .some 70882 := by
  decide +kernel
private theorem equiv_ULL_RRLLR :
    checkEquivPath [true, false, false, true, true, false, false, true] coupledSpindleIsoTree 70882 = .some 71251 := by
  decide +kernel
private theorem equiv_ULL_RRLRL :
    checkEquivPath [true, false, false, true, true, false, true, false] coupledSpindleIsoTree 71251 = .some 71661 := by
  decide +kernel
private theorem equiv_ULL_RRLRR :
    checkEquivPath [true, false, false, true, true, false, true, true] coupledSpindleIsoTree 71661 = .some 72056 := by
  decide +kernel
private theorem equiv_ULL_RRRLL :
    checkEquivPath [true, false, false, true, true, true, false, false] coupledSpindleIsoTree 72056 = .some 72448 := by
  decide +kernel
private theorem equiv_ULL_RRRLR :
    checkEquivPath [true, false, false, true, true, true, false, true] coupledSpindleIsoTree 72448 = .some 72890 := by
  decide +kernel
private theorem equiv_ULL_RRRRL :
    checkEquivPath [true, false, false, true, true, true, true, false] coupledSpindleIsoTree 72890 = .some 73266 := by
  decide +kernel
private theorem equiv_ULL_RRRRR :
    checkEquivPath [true, false, false, true, true, true, true, true] coupledSpindleIsoTree 73266 = .some 73623 := by
  decide +kernel

theorem upperLeftLow_orbits_ok :
    checkIsoPath [true, false, false] coupledSpindleIsoTree = true :=
  (checkIsoPath_merge [true, false, false] coupledSpindleIsoTree (checkIsoPath_merge [true, false, false, false] coupledSpindleIsoTree (checkIsoPath_merge [true, false, false, false, false] coupledSpindleIsoTree (checkIsoPath_merge [true, false, false, false, false, false] coupledSpindleIsoTree (checkIsoPath_merge [true, false, false, false, false, false, false] coupledSpindleIsoTree orbit_ULL_LLLLL orbit_ULL_LLLLR) (checkIsoPath_merge [true, false, false, false, false, false, true] coupledSpindleIsoTree orbit_ULL_LLLRL orbit_ULL_LLLRR)) (checkIsoPath_merge [true, false, false, false, false, true] coupledSpindleIsoTree (checkIsoPath_merge [true, false, false, false, false, true, false] coupledSpindleIsoTree orbit_ULL_LLRLL orbit_ULL_LLRLR) (checkIsoPath_merge [true, false, false, false, false, true, true] coupledSpindleIsoTree orbit_ULL_LLRRL orbit_ULL_LLRRR))) (checkIsoPath_merge [true, false, false, false, true] coupledSpindleIsoTree (checkIsoPath_merge [true, false, false, false, true, false] coupledSpindleIsoTree (checkIsoPath_merge [true, false, false, false, true, false, false] coupledSpindleIsoTree orbit_ULL_LRLLL orbit_ULL_LRLLR) (checkIsoPath_merge [true, false, false, false, true, false, true] coupledSpindleIsoTree orbit_ULL_LRLRL orbit_ULL_LRLRR)) (checkIsoPath_merge [true, false, false, false, true, true] coupledSpindleIsoTree (checkIsoPath_merge [true, false, false, false, true, true, false] coupledSpindleIsoTree orbit_ULL_LRRLL orbit_ULL_LRRLR) (checkIsoPath_merge [true, false, false, false, true, true, true] coupledSpindleIsoTree orbit_ULL_LRRRL orbit_ULL_LRRRR)))) (checkIsoPath_merge [true, false, false, true] coupledSpindleIsoTree (checkIsoPath_merge [true, false, false, true, false] coupledSpindleIsoTree (checkIsoPath_merge [true, false, false, true, false, false] coupledSpindleIsoTree (checkIsoPath_merge [true, false, false, true, false, false, false] coupledSpindleIsoTree orbit_ULL_RLLLL orbit_ULL_RLLLR) (checkIsoPath_merge [true, false, false, true, false, false, true] coupledSpindleIsoTree orbit_ULL_RLLRL orbit_ULL_RLLRR)) (checkIsoPath_merge [true, false, false, true, false, true] coupledSpindleIsoTree (checkIsoPath_merge [true, false, false, true, false, true, false] coupledSpindleIsoTree orbit_ULL_RLRLL orbit_ULL_RLRLR) (checkIsoPath_merge [true, false, false, true, false, true, true] coupledSpindleIsoTree orbit_ULL_RLRRL orbit_ULL_RLRRR))) (checkIsoPath_merge [true, false, false, true, true] coupledSpindleIsoTree (checkIsoPath_merge [true, false, false, true, true, false] coupledSpindleIsoTree (checkIsoPath_merge [true, false, false, true, true, false, false] coupledSpindleIsoTree orbit_ULL_RRLLL orbit_ULL_RRLLR) (checkIsoPath_merge [true, false, false, true, true, false, true] coupledSpindleIsoTree orbit_ULL_RRLRL orbit_ULL_RRLRR)) (checkIsoPath_merge [true, false, false, true, true, true] coupledSpindleIsoTree (checkIsoPath_merge [true, false, false, true, true, true, false] coupledSpindleIsoTree orbit_ULL_RRRLL orbit_ULL_RRRLR) (checkIsoPath_merge [true, false, false, true, true, true, true] coupledSpindleIsoTree orbit_ULL_RRRRL orbit_ULL_RRRRR)))))

theorem upperLeftLow_equiv_ok :
    checkEquivPath [true, false, false] coupledSpindleIsoTree 60876 = .some 73623 :=
  (checkEquivPath_merge [true, false, false] coupledSpindleIsoTree 60876 67064 73623 (checkEquivPath_merge [true, false, false, false] coupledSpindleIsoTree 60876 63965 67064 (checkEquivPath_merge [true, false, false, false, false] coupledSpindleIsoTree 60876 62516 63965 (checkEquivPath_merge [true, false, false, false, false, false] coupledSpindleIsoTree 60876 61756 62516 (checkEquivPath_merge [true, false, false, false, false, false, false] coupledSpindleIsoTree 60876 61331 61756 equiv_ULL_LLLLL equiv_ULL_LLLLR) (checkEquivPath_merge [true, false, false, false, false, false, true] coupledSpindleIsoTree 61756 62152 62516 equiv_ULL_LLLRL equiv_ULL_LLLRR)) (checkEquivPath_merge [true, false, false, false, false, true] coupledSpindleIsoTree 62516 63237 63965 (checkEquivPath_merge [true, false, false, false, false, true, false] coupledSpindleIsoTree 62516 62877 63237 equiv_ULL_LLRLL equiv_ULL_LLRLR) (checkEquivPath_merge [true, false, false, false, false, true, true] coupledSpindleIsoTree 63237 63601 63965 equiv_ULL_LLRRL equiv_ULL_LLRRR))) (checkEquivPath_merge [true, false, false, false, true] coupledSpindleIsoTree 63965 65624 67064 (checkEquivPath_merge [true, false, false, false, true, false] coupledSpindleIsoTree 63965 64794 65624 (checkEquivPath_merge [true, false, false, false, true, false, false] coupledSpindleIsoTree 63965 64373 64794 equiv_ULL_LRLLL equiv_ULL_LRLLR) (checkEquivPath_merge [true, false, false, false, true, false, true] coupledSpindleIsoTree 64794 65198 65624 equiv_ULL_LRLRL equiv_ULL_LRLRR)) (checkEquivPath_merge [true, false, false, false, true, true] coupledSpindleIsoTree 65624 66353 67064 (checkEquivPath_merge [true, false, false, false, true, true, false] coupledSpindleIsoTree 65624 65996 66353 equiv_ULL_LRRLL equiv_ULL_LRRLR) (checkEquivPath_merge [true, false, false, false, true, true, true] coupledSpindleIsoTree 66353 66707 67064 equiv_ULL_LRRRL equiv_ULL_LRRRR)))) (checkEquivPath_merge [true, false, false, true] coupledSpindleIsoTree 67064 70513 73623 (checkEquivPath_merge [true, false, false, true, false] coupledSpindleIsoTree 67064 68809 70513 (checkEquivPath_merge [true, false, false, true, false, false] coupledSpindleIsoTree 67064 67932 68809 (checkEquivPath_merge [true, false, false, true, false, false, false] coupledSpindleIsoTree 67064 67514 67932 equiv_ULL_RLLLL equiv_ULL_RLLLR) (checkEquivPath_merge [true, false, false, true, false, false, true] coupledSpindleIsoTree 67932 68321 68809 equiv_ULL_RLLRL equiv_ULL_RLLRR)) (checkEquivPath_merge [true, false, false, true, false, true] coupledSpindleIsoTree 68809 69687 70513 (checkEquivPath_merge [true, false, false, true, false, true, false] coupledSpindleIsoTree 68809 69291 69687 equiv_ULL_RLRLL equiv_ULL_RLRLR) (checkEquivPath_merge [true, false, false, true, false, true, true] coupledSpindleIsoTree 69687 70113 70513 equiv_ULL_RLRRL equiv_ULL_RLRRR))) (checkEquivPath_merge [true, false, false, true, true] coupledSpindleIsoTree 70513 72056 73623 (checkEquivPath_merge [true, false, false, true, true, false] coupledSpindleIsoTree 70513 71251 72056 (checkEquivPath_merge [true, false, false, true, true, false, false] coupledSpindleIsoTree 70513 70882 71251 equiv_ULL_RRLLL equiv_ULL_RRLLR) (checkEquivPath_merge [true, false, false, true, true, false, true] coupledSpindleIsoTree 71251 71661 72056 equiv_ULL_RRLRL equiv_ULL_RRLRR)) (checkEquivPath_merge [true, false, false, true, true, true] coupledSpindleIsoTree 72056 72890 73623 (checkEquivPath_merge [true, false, false, true, true, true, false] coupledSpindleIsoTree 72056 72448 72890 equiv_ULL_RRRLL equiv_ULL_RRRLR) (checkEquivPath_merge [true, false, false, true, true, true, true] coupledSpindleIsoTree 72890 73266 73623 equiv_ULL_RRRRL equiv_ULL_RRRRR)))))

end TruthMines.UnitEquilateralTriangleDensity
