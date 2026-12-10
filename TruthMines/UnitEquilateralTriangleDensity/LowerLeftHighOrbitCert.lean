import TruthMines.UnitEquilateralTriangleDensity.DiscreteMaskChecker

/-!
# Planar Isometry Orbit and Bijection Certificate Octant `[false, false, true]`

Certifies zero-sum planar-isometry congruence orbits and bijective `PolyBucketTree` lookup across
all `32` depth-`8` leaves (`indices 20173 .. 34415`) in octant `[false, false, true]`.
-/

set_option autoImplicit false

namespace TruthMines.UnitEquilateralTriangleDensity

private theorem orbit_LLH_LLLLL :
    checkIsoPath [false, false, true, false, false, false, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLH_LLLLR :
    checkIsoPath [false, false, true, false, false, false, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLH_LLLRL :
    checkIsoPath [false, false, true, false, false, false, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLH_LLLRR :
    checkIsoPath [false, false, true, false, false, false, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLH_LLRLL :
    checkIsoPath [false, false, true, false, false, true, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLH_LLRLR :
    checkIsoPath [false, false, true, false, false, true, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLH_LLRRL :
    checkIsoPath [false, false, true, false, false, true, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLH_LLRRR :
    checkIsoPath [false, false, true, false, false, true, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLH_LRLLL :
    checkIsoPath [false, false, true, false, true, false, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLH_LRLLR :
    checkIsoPath [false, false, true, false, true, false, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLH_LRLRL :
    checkIsoPath [false, false, true, false, true, false, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLH_LRLRR :
    checkIsoPath [false, false, true, false, true, false, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLH_LRRLL :
    checkIsoPath [false, false, true, false, true, true, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLH_LRRLR :
    checkIsoPath [false, false, true, false, true, true, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLH_LRRRL :
    checkIsoPath [false, false, true, false, true, true, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLH_LRRRR :
    checkIsoPath [false, false, true, false, true, true, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLH_RLLLL :
    checkIsoPath [false, false, true, true, false, false, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLH_RLLLR :
    checkIsoPath [false, false, true, true, false, false, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLH_RLLRL :
    checkIsoPath [false, false, true, true, false, false, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLH_RLLRR :
    checkIsoPath [false, false, true, true, false, false, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLH_RLRLL :
    checkIsoPath [false, false, true, true, false, true, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLH_RLRLR :
    checkIsoPath [false, false, true, true, false, true, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLH_RLRRL :
    checkIsoPath [false, false, true, true, false, true, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLH_RLRRR :
    checkIsoPath [false, false, true, true, false, true, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLH_RRLLL :
    checkIsoPath [false, false, true, true, true, false, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLH_RRLLR :
    checkIsoPath [false, false, true, true, true, false, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLH_RRLRL :
    checkIsoPath [false, false, true, true, true, false, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLH_RRLRR :
    checkIsoPath [false, false, true, true, true, false, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLH_RRRLL :
    checkIsoPath [false, false, true, true, true, true, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLH_RRRLR :
    checkIsoPath [false, false, true, true, true, true, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLH_RRRRL :
    checkIsoPath [false, false, true, true, true, true, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LLH_RRRRR :
    checkIsoPath [false, false, true, true, true, true, true, true] coupledSpindleIsoTree = true := by
  decide +kernel

private theorem equiv_LLH_LLLLL :
    checkEquivPath [false, false, true, false, false, false, false, false] coupledSpindleIsoTree 20173 = .some 20625 := by
  decide +kernel
private theorem equiv_LLH_LLLLR :
    checkEquivPath [false, false, true, false, false, false, false, true] coupledSpindleIsoTree 20625 = .some 21065 := by
  decide +kernel
private theorem equiv_LLH_LLLRL :
    checkEquivPath [false, false, true, false, false, false, true, false] coupledSpindleIsoTree 21065 = .some 21511 := by
  decide +kernel
private theorem equiv_LLH_LLLRR :
    checkEquivPath [false, false, true, false, false, false, true, true] coupledSpindleIsoTree 21511 = .some 22083 := by
  decide +kernel
private theorem equiv_LLH_LLRLL :
    checkEquivPath [false, false, true, false, false, true, false, false] coupledSpindleIsoTree 22083 = .some 22514 := by
  decide +kernel
private theorem equiv_LLH_LLRLR :
    checkEquivPath [false, false, true, false, false, true, false, true] coupledSpindleIsoTree 22514 = .some 22946 := by
  decide +kernel
private theorem equiv_LLH_LLRRL :
    checkEquivPath [false, false, true, false, false, true, true, false] coupledSpindleIsoTree 22946 = .some 23377 := by
  decide +kernel
private theorem equiv_LLH_LLRRR :
    checkEquivPath [false, false, true, false, false, true, true, true] coupledSpindleIsoTree 23377 = .some 23826 := by
  decide +kernel
private theorem equiv_LLH_LRLLL :
    checkEquivPath [false, false, true, false, true, false, false, false] coupledSpindleIsoTree 23826 = .some 24210 := by
  decide +kernel
private theorem equiv_LLH_LRLLR :
    checkEquivPath [false, false, true, false, true, false, false, true] coupledSpindleIsoTree 24210 = .some 24683 := by
  decide +kernel
private theorem equiv_LLH_LRLRL :
    checkEquivPath [false, false, true, false, true, false, true, false] coupledSpindleIsoTree 24683 = .some 25156 := by
  decide +kernel
private theorem equiv_LLH_LRLRR :
    checkEquivPath [false, false, true, false, true, false, true, true] coupledSpindleIsoTree 25156 = .some 25585 := by
  decide +kernel
private theorem equiv_LLH_LRRLL :
    checkEquivPath [false, false, true, false, true, true, false, false] coupledSpindleIsoTree 25585 = .some 25992 := by
  decide +kernel
private theorem equiv_LLH_LRRLR :
    checkEquivPath [false, false, true, false, true, true, false, true] coupledSpindleIsoTree 25992 = .some 26385 := by
  decide +kernel
private theorem equiv_LLH_LRRRL :
    checkEquivPath [false, false, true, false, true, true, true, false] coupledSpindleIsoTree 26385 = .some 26877 := by
  decide +kernel
private theorem equiv_LLH_LRRRR :
    checkEquivPath [false, false, true, false, true, true, true, true] coupledSpindleIsoTree 26877 = .some 27272 := by
  decide +kernel
private theorem equiv_LLH_RLLLL :
    checkEquivPath [false, false, true, true, false, false, false, false] coupledSpindleIsoTree 27272 = .some 27764 := by
  decide +kernel
private theorem equiv_LLH_RLLLR :
    checkEquivPath [false, false, true, true, false, false, false, true] coupledSpindleIsoTree 27764 = .some 28138 := by
  decide +kernel
private theorem equiv_LLH_RLLRL :
    checkEquivPath [false, false, true, true, false, false, true, false] coupledSpindleIsoTree 28138 = .some 28650 := by
  decide +kernel
private theorem equiv_LLH_RLLRR :
    checkEquivPath [false, false, true, true, false, false, true, true] coupledSpindleIsoTree 28650 = .some 29079 := by
  decide +kernel
private theorem equiv_LLH_RLRLL :
    checkEquivPath [false, false, true, true, false, true, false, false] coupledSpindleIsoTree 29079 = .some 29542 := by
  decide +kernel
private theorem equiv_LLH_RLRLR :
    checkEquivPath [false, false, true, true, false, true, false, true] coupledSpindleIsoTree 29542 = .some 29953 := by
  decide +kernel
private theorem equiv_LLH_RLRRL :
    checkEquivPath [false, false, true, true, false, true, true, false] coupledSpindleIsoTree 29953 = .some 30411 := by
  decide +kernel
private theorem equiv_LLH_RLRRR :
    checkEquivPath [false, false, true, true, false, true, true, true] coupledSpindleIsoTree 30411 = .some 30832 := by
  decide +kernel
private theorem equiv_LLH_RRLLL :
    checkEquivPath [false, false, true, true, true, false, false, false] coupledSpindleIsoTree 30832 = .some 31267 := by
  decide +kernel
private theorem equiv_LLH_RRLLR :
    checkEquivPath [false, false, true, true, true, false, false, true] coupledSpindleIsoTree 31267 = .some 31772 := by
  decide +kernel
private theorem equiv_LLH_RRLRL :
    checkEquivPath [false, false, true, true, true, false, true, false] coupledSpindleIsoTree 31772 = .some 32231 := by
  decide +kernel
private theorem equiv_LLH_RRLRR :
    checkEquivPath [false, false, true, true, true, false, true, true] coupledSpindleIsoTree 32231 = .some 32761 := by
  decide +kernel
private theorem equiv_LLH_RRRLL :
    checkEquivPath [false, false, true, true, true, true, false, false] coupledSpindleIsoTree 32761 = .some 33156 := by
  decide +kernel
private theorem equiv_LLH_RRRLR :
    checkEquivPath [false, false, true, true, true, true, false, true] coupledSpindleIsoTree 33156 = .some 33576 := by
  decide +kernel
private theorem equiv_LLH_RRRRL :
    checkEquivPath [false, false, true, true, true, true, true, false] coupledSpindleIsoTree 33576 = .some 33983 := by
  decide +kernel
private theorem equiv_LLH_RRRRR :
    checkEquivPath [false, false, true, true, true, true, true, true] coupledSpindleIsoTree 33983 = .some 34416 := by
  decide +kernel

theorem lowerLeftHigh_orbits_ok :
    checkIsoPath [false, false, true] coupledSpindleIsoTree = true :=
  (checkIsoPath_merge [false, false, true] coupledSpindleIsoTree (checkIsoPath_merge [false, false, true, false] coupledSpindleIsoTree (checkIsoPath_merge [false, false, true, false, false] coupledSpindleIsoTree (checkIsoPath_merge [false, false, true, false, false, false] coupledSpindleIsoTree (checkIsoPath_merge [false, false, true, false, false, false, false] coupledSpindleIsoTree orbit_LLH_LLLLL orbit_LLH_LLLLR) (checkIsoPath_merge [false, false, true, false, false, false, true] coupledSpindleIsoTree orbit_LLH_LLLRL orbit_LLH_LLLRR)) (checkIsoPath_merge [false, false, true, false, false, true] coupledSpindleIsoTree (checkIsoPath_merge [false, false, true, false, false, true, false] coupledSpindleIsoTree orbit_LLH_LLRLL orbit_LLH_LLRLR) (checkIsoPath_merge [false, false, true, false, false, true, true] coupledSpindleIsoTree orbit_LLH_LLRRL orbit_LLH_LLRRR))) (checkIsoPath_merge [false, false, true, false, true] coupledSpindleIsoTree (checkIsoPath_merge [false, false, true, false, true, false] coupledSpindleIsoTree (checkIsoPath_merge [false, false, true, false, true, false, false] coupledSpindleIsoTree orbit_LLH_LRLLL orbit_LLH_LRLLR) (checkIsoPath_merge [false, false, true, false, true, false, true] coupledSpindleIsoTree orbit_LLH_LRLRL orbit_LLH_LRLRR)) (checkIsoPath_merge [false, false, true, false, true, true] coupledSpindleIsoTree (checkIsoPath_merge [false, false, true, false, true, true, false] coupledSpindleIsoTree orbit_LLH_LRRLL orbit_LLH_LRRLR) (checkIsoPath_merge [false, false, true, false, true, true, true] coupledSpindleIsoTree orbit_LLH_LRRRL orbit_LLH_LRRRR)))) (checkIsoPath_merge [false, false, true, true] coupledSpindleIsoTree (checkIsoPath_merge [false, false, true, true, false] coupledSpindleIsoTree (checkIsoPath_merge [false, false, true, true, false, false] coupledSpindleIsoTree (checkIsoPath_merge [false, false, true, true, false, false, false] coupledSpindleIsoTree orbit_LLH_RLLLL orbit_LLH_RLLLR) (checkIsoPath_merge [false, false, true, true, false, false, true] coupledSpindleIsoTree orbit_LLH_RLLRL orbit_LLH_RLLRR)) (checkIsoPath_merge [false, false, true, true, false, true] coupledSpindleIsoTree (checkIsoPath_merge [false, false, true, true, false, true, false] coupledSpindleIsoTree orbit_LLH_RLRLL orbit_LLH_RLRLR) (checkIsoPath_merge [false, false, true, true, false, true, true] coupledSpindleIsoTree orbit_LLH_RLRRL orbit_LLH_RLRRR))) (checkIsoPath_merge [false, false, true, true, true] coupledSpindleIsoTree (checkIsoPath_merge [false, false, true, true, true, false] coupledSpindleIsoTree (checkIsoPath_merge [false, false, true, true, true, false, false] coupledSpindleIsoTree orbit_LLH_RRLLL orbit_LLH_RRLLR) (checkIsoPath_merge [false, false, true, true, true, false, true] coupledSpindleIsoTree orbit_LLH_RRLRL orbit_LLH_RRLRR)) (checkIsoPath_merge [false, false, true, true, true, true] coupledSpindleIsoTree (checkIsoPath_merge [false, false, true, true, true, true, false] coupledSpindleIsoTree orbit_LLH_RRRLL orbit_LLH_RRRLR) (checkIsoPath_merge [false, false, true, true, true, true, true] coupledSpindleIsoTree orbit_LLH_RRRRL orbit_LLH_RRRRR)))))

theorem lowerLeftHigh_equiv_ok :
    checkEquivPath [false, false, true] coupledSpindleIsoTree 20173 = .some 34416 :=
  (checkEquivPath_merge [false, false, true] coupledSpindleIsoTree 20173 27272 34416 (checkEquivPath_merge [false, false, true, false] coupledSpindleIsoTree 20173 23826 27272 (checkEquivPath_merge [false, false, true, false, false] coupledSpindleIsoTree 20173 22083 23826 (checkEquivPath_merge [false, false, true, false, false, false] coupledSpindleIsoTree 20173 21065 22083 (checkEquivPath_merge [false, false, true, false, false, false, false] coupledSpindleIsoTree 20173 20625 21065 equiv_LLH_LLLLL equiv_LLH_LLLLR) (checkEquivPath_merge [false, false, true, false, false, false, true] coupledSpindleIsoTree 21065 21511 22083 equiv_LLH_LLLRL equiv_LLH_LLLRR)) (checkEquivPath_merge [false, false, true, false, false, true] coupledSpindleIsoTree 22083 22946 23826 (checkEquivPath_merge [false, false, true, false, false, true, false] coupledSpindleIsoTree 22083 22514 22946 equiv_LLH_LLRLL equiv_LLH_LLRLR) (checkEquivPath_merge [false, false, true, false, false, true, true] coupledSpindleIsoTree 22946 23377 23826 equiv_LLH_LLRRL equiv_LLH_LLRRR))) (checkEquivPath_merge [false, false, true, false, true] coupledSpindleIsoTree 23826 25585 27272 (checkEquivPath_merge [false, false, true, false, true, false] coupledSpindleIsoTree 23826 24683 25585 (checkEquivPath_merge [false, false, true, false, true, false, false] coupledSpindleIsoTree 23826 24210 24683 equiv_LLH_LRLLL equiv_LLH_LRLLR) (checkEquivPath_merge [false, false, true, false, true, false, true] coupledSpindleIsoTree 24683 25156 25585 equiv_LLH_LRLRL equiv_LLH_LRLRR)) (checkEquivPath_merge [false, false, true, false, true, true] coupledSpindleIsoTree 25585 26385 27272 (checkEquivPath_merge [false, false, true, false, true, true, false] coupledSpindleIsoTree 25585 25992 26385 equiv_LLH_LRRLL equiv_LLH_LRRLR) (checkEquivPath_merge [false, false, true, false, true, true, true] coupledSpindleIsoTree 26385 26877 27272 equiv_LLH_LRRRL equiv_LLH_LRRRR)))) (checkEquivPath_merge [false, false, true, true] coupledSpindleIsoTree 27272 30832 34416 (checkEquivPath_merge [false, false, true, true, false] coupledSpindleIsoTree 27272 29079 30832 (checkEquivPath_merge [false, false, true, true, false, false] coupledSpindleIsoTree 27272 28138 29079 (checkEquivPath_merge [false, false, true, true, false, false, false] coupledSpindleIsoTree 27272 27764 28138 equiv_LLH_RLLLL equiv_LLH_RLLLR) (checkEquivPath_merge [false, false, true, true, false, false, true] coupledSpindleIsoTree 28138 28650 29079 equiv_LLH_RLLRL equiv_LLH_RLLRR)) (checkEquivPath_merge [false, false, true, true, false, true] coupledSpindleIsoTree 29079 29953 30832 (checkEquivPath_merge [false, false, true, true, false, true, false] coupledSpindleIsoTree 29079 29542 29953 equiv_LLH_RLRLL equiv_LLH_RLRLR) (checkEquivPath_merge [false, false, true, true, false, true, true] coupledSpindleIsoTree 29953 30411 30832 equiv_LLH_RLRRL equiv_LLH_RLRRR))) (checkEquivPath_merge [false, false, true, true, true] coupledSpindleIsoTree 30832 32761 34416 (checkEquivPath_merge [false, false, true, true, true, false] coupledSpindleIsoTree 30832 31772 32761 (checkEquivPath_merge [false, false, true, true, true, false, false] coupledSpindleIsoTree 30832 31267 31772 equiv_LLH_RRLLL equiv_LLH_RRLLR) (checkEquivPath_merge [false, false, true, true, true, false, true] coupledSpindleIsoTree 31772 32231 32761 equiv_LLH_RRLRL equiv_LLH_RRLRR)) (checkEquivPath_merge [false, false, true, true, true, true] coupledSpindleIsoTree 32761 33576 34416 (checkEquivPath_merge [false, false, true, true, true, true, false] coupledSpindleIsoTree 32761 33156 33576 equiv_LLH_RRRLL equiv_LLH_RRRLR) (checkEquivPath_merge [false, false, true, true, true, true, true] coupledSpindleIsoTree 33576 33983 34416 equiv_LLH_RRRRL equiv_LLH_RRRRR)))))

end TruthMines.UnitEquilateralTriangleDensity
