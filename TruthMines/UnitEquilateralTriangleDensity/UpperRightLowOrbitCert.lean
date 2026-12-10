import TruthMines.UnitEquilateralTriangleDensity.DiscreteMaskChecker

/-!
# Planar Isometry Orbit and Bijection Certificate Octant `[true, true, false]`

Certifies zero-sum planar-isometry congruence orbits and bijective `PolyBucketTree` lookup across
all `32` depth-`8` leaves (`indices 86381 .. 98807`) in octant `[true, true, false]`.
-/

set_option autoImplicit false

namespace TruthMines.UnitEquilateralTriangleDensity

private theorem orbit_URL_LLLLL :
    checkIsoPath [true, true, false, false, false, false, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URL_LLLLR :
    checkIsoPath [true, true, false, false, false, false, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URL_LLLRL :
    checkIsoPath [true, true, false, false, false, false, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URL_LLLRR :
    checkIsoPath [true, true, false, false, false, false, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URL_LLRLL :
    checkIsoPath [true, true, false, false, false, true, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URL_LLRLR :
    checkIsoPath [true, true, false, false, false, true, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URL_LLRRL :
    checkIsoPath [true, true, false, false, false, true, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URL_LLRRR :
    checkIsoPath [true, true, false, false, false, true, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URL_LRLLL :
    checkIsoPath [true, true, false, false, true, false, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URL_LRLLR :
    checkIsoPath [true, true, false, false, true, false, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URL_LRLRL :
    checkIsoPath [true, true, false, false, true, false, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URL_LRLRR :
    checkIsoPath [true, true, false, false, true, false, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URL_LRRLL :
    checkIsoPath [true, true, false, false, true, true, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URL_LRRLR :
    checkIsoPath [true, true, false, false, true, true, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URL_LRRRL :
    checkIsoPath [true, true, false, false, true, true, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URL_LRRRR :
    checkIsoPath [true, true, false, false, true, true, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URL_RLLLL :
    checkIsoPath [true, true, false, true, false, false, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URL_RLLLR :
    checkIsoPath [true, true, false, true, false, false, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URL_RLLRL :
    checkIsoPath [true, true, false, true, false, false, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URL_RLLRR :
    checkIsoPath [true, true, false, true, false, false, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URL_RLRLL :
    checkIsoPath [true, true, false, true, false, true, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URL_RLRLR :
    checkIsoPath [true, true, false, true, false, true, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URL_RLRRL :
    checkIsoPath [true, true, false, true, false, true, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URL_RLRRR :
    checkIsoPath [true, true, false, true, false, true, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URL_RRLLL :
    checkIsoPath [true, true, false, true, true, false, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URL_RRLLR :
    checkIsoPath [true, true, false, true, true, false, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URL_RRLRL :
    checkIsoPath [true, true, false, true, true, false, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URL_RRLRR :
    checkIsoPath [true, true, false, true, true, false, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URL_RRRLL :
    checkIsoPath [true, true, false, true, true, true, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URL_RRRLR :
    checkIsoPath [true, true, false, true, true, true, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URL_RRRRL :
    checkIsoPath [true, true, false, true, true, true, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_URL_RRRRR :
    checkIsoPath [true, true, false, true, true, true, true, true] coupledSpindleIsoTree = true := by
  decide +kernel

private theorem equiv_URL_LLLLL :
    checkEquivPath [true, true, false, false, false, false, false, false] coupledSpindleIsoTree 86381 = .some 86738 := by
  decide +kernel
private theorem equiv_URL_LLLLR :
    checkEquivPath [true, true, false, false, false, false, false, true] coupledSpindleIsoTree 86738 = .some 87121 := by
  decide +kernel
private theorem equiv_URL_LLLRL :
    checkEquivPath [true, true, false, false, false, false, true, false] coupledSpindleIsoTree 87121 = .some 87529 := by
  decide +kernel
private theorem equiv_URL_LLLRR :
    checkEquivPath [true, true, false, false, false, false, true, true] coupledSpindleIsoTree 87529 = .some 87932 := by
  decide +kernel
private theorem equiv_URL_LLRLL :
    checkEquivPath [true, true, false, false, false, true, false, false] coupledSpindleIsoTree 87932 = .some 88326 := by
  decide +kernel
private theorem equiv_URL_LLRLR :
    checkEquivPath [true, true, false, false, false, true, false, true] coupledSpindleIsoTree 88326 = .some 88745 := by
  decide +kernel
private theorem equiv_URL_LLRRL :
    checkEquivPath [true, true, false, false, false, true, true, false] coupledSpindleIsoTree 88745 = .some 89150 := by
  decide +kernel
private theorem equiv_URL_LLRRR :
    checkEquivPath [true, true, false, false, false, true, true, true] coupledSpindleIsoTree 89150 = .some 89530 := by
  decide +kernel
private theorem equiv_URL_LRLLL :
    checkEquivPath [true, true, false, false, true, false, false, false] coupledSpindleIsoTree 89530 = .some 89918 := by
  decide +kernel
private theorem equiv_URL_LRLLR :
    checkEquivPath [true, true, false, false, true, false, false, true] coupledSpindleIsoTree 89918 = .some 90282 := by
  decide +kernel
private theorem equiv_URL_LRLRL :
    checkEquivPath [true, true, false, false, true, false, true, false] coupledSpindleIsoTree 90282 = .some 90634 := by
  decide +kernel
private theorem equiv_URL_LRLRR :
    checkEquivPath [true, true, false, false, true, false, true, true] coupledSpindleIsoTree 90634 = .some 90988 := by
  decide +kernel
private theorem equiv_URL_LRRLL :
    checkEquivPath [true, true, false, false, true, true, false, false] coupledSpindleIsoTree 90988 = .some 91342 := by
  decide +kernel
private theorem equiv_URL_LRRLR :
    checkEquivPath [true, true, false, false, true, true, false, true] coupledSpindleIsoTree 91342 = .some 91699 := by
  decide +kernel
private theorem equiv_URL_LRRRL :
    checkEquivPath [true, true, false, false, true, true, true, false] coupledSpindleIsoTree 91699 = .some 92065 := by
  decide +kernel
private theorem equiv_URL_LRRRR :
    checkEquivPath [true, true, false, false, true, true, true, true] coupledSpindleIsoTree 92065 = .some 92417 := by
  decide +kernel
private theorem equiv_URL_RLLLL :
    checkEquivPath [true, true, false, true, false, false, false, false] coupledSpindleIsoTree 92417 = .some 92835 := by
  decide +kernel
private theorem equiv_URL_RLLLR :
    checkEquivPath [true, true, false, true, false, false, false, true] coupledSpindleIsoTree 92835 = .some 93232 := by
  decide +kernel
private theorem equiv_URL_RLLRL :
    checkEquivPath [true, true, false, true, false, false, true, false] coupledSpindleIsoTree 93232 = .some 93619 := by
  decide +kernel
private theorem equiv_URL_RLLRR :
    checkEquivPath [true, true, false, true, false, false, true, true] coupledSpindleIsoTree 93619 = .some 94021 := by
  decide +kernel
private theorem equiv_URL_RLRLL :
    checkEquivPath [true, true, false, true, false, true, false, false] coupledSpindleIsoTree 94021 = .some 94378 := by
  decide +kernel
private theorem equiv_URL_RLRLR :
    checkEquivPath [true, true, false, true, false, true, false, true] coupledSpindleIsoTree 94378 = .some 94773 := by
  decide +kernel
private theorem equiv_URL_RLRRL :
    checkEquivPath [true, true, false, true, false, true, true, false] coupledSpindleIsoTree 94773 = .some 95171 := by
  decide +kernel
private theorem equiv_URL_RLRRR :
    checkEquivPath [true, true, false, true, false, true, true, true] coupledSpindleIsoTree 95171 = .some 95560 := by
  decide +kernel
private theorem equiv_URL_RRLLL :
    checkEquivPath [true, true, false, true, true, false, false, false] coupledSpindleIsoTree 95560 = .some 95966 := by
  decide +kernel
private theorem equiv_URL_RRLLR :
    checkEquivPath [true, true, false, true, true, false, false, true] coupledSpindleIsoTree 95966 = .some 96372 := by
  decide +kernel
private theorem equiv_URL_RRLRL :
    checkEquivPath [true, true, false, true, true, false, true, false] coupledSpindleIsoTree 96372 = .some 96848 := by
  decide +kernel
private theorem equiv_URL_RRLRR :
    checkEquivPath [true, true, false, true, true, false, true, true] coupledSpindleIsoTree 96848 = .some 97262 := by
  decide +kernel
private theorem equiv_URL_RRRLL :
    checkEquivPath [true, true, false, true, true, true, false, false] coupledSpindleIsoTree 97262 = .some 97644 := by
  decide +kernel
private theorem equiv_URL_RRRLR :
    checkEquivPath [true, true, false, true, true, true, false, true] coupledSpindleIsoTree 97644 = .some 98050 := by
  decide +kernel
private theorem equiv_URL_RRRRL :
    checkEquivPath [true, true, false, true, true, true, true, false] coupledSpindleIsoTree 98050 = .some 98454 := by
  decide +kernel
private theorem equiv_URL_RRRRR :
    checkEquivPath [true, true, false, true, true, true, true, true] coupledSpindleIsoTree 98454 = .some 98808 := by
  decide +kernel

theorem upperRightLow_orbits_ok :
    checkIsoPath [true, true, false] coupledSpindleIsoTree = true :=
  (checkIsoPath_merge [true, true, false] coupledSpindleIsoTree (checkIsoPath_merge [true, true, false, false] coupledSpindleIsoTree (checkIsoPath_merge [true, true, false, false, false] coupledSpindleIsoTree (checkIsoPath_merge [true, true, false, false, false, false] coupledSpindleIsoTree (checkIsoPath_merge [true, true, false, false, false, false, false] coupledSpindleIsoTree orbit_URL_LLLLL orbit_URL_LLLLR) (checkIsoPath_merge [true, true, false, false, false, false, true] coupledSpindleIsoTree orbit_URL_LLLRL orbit_URL_LLLRR)) (checkIsoPath_merge [true, true, false, false, false, true] coupledSpindleIsoTree (checkIsoPath_merge [true, true, false, false, false, true, false] coupledSpindleIsoTree orbit_URL_LLRLL orbit_URL_LLRLR) (checkIsoPath_merge [true, true, false, false, false, true, true] coupledSpindleIsoTree orbit_URL_LLRRL orbit_URL_LLRRR))) (checkIsoPath_merge [true, true, false, false, true] coupledSpindleIsoTree (checkIsoPath_merge [true, true, false, false, true, false] coupledSpindleIsoTree (checkIsoPath_merge [true, true, false, false, true, false, false] coupledSpindleIsoTree orbit_URL_LRLLL orbit_URL_LRLLR) (checkIsoPath_merge [true, true, false, false, true, false, true] coupledSpindleIsoTree orbit_URL_LRLRL orbit_URL_LRLRR)) (checkIsoPath_merge [true, true, false, false, true, true] coupledSpindleIsoTree (checkIsoPath_merge [true, true, false, false, true, true, false] coupledSpindleIsoTree orbit_URL_LRRLL orbit_URL_LRRLR) (checkIsoPath_merge [true, true, false, false, true, true, true] coupledSpindleIsoTree orbit_URL_LRRRL orbit_URL_LRRRR)))) (checkIsoPath_merge [true, true, false, true] coupledSpindleIsoTree (checkIsoPath_merge [true, true, false, true, false] coupledSpindleIsoTree (checkIsoPath_merge [true, true, false, true, false, false] coupledSpindleIsoTree (checkIsoPath_merge [true, true, false, true, false, false, false] coupledSpindleIsoTree orbit_URL_RLLLL orbit_URL_RLLLR) (checkIsoPath_merge [true, true, false, true, false, false, true] coupledSpindleIsoTree orbit_URL_RLLRL orbit_URL_RLLRR)) (checkIsoPath_merge [true, true, false, true, false, true] coupledSpindleIsoTree (checkIsoPath_merge [true, true, false, true, false, true, false] coupledSpindleIsoTree orbit_URL_RLRLL orbit_URL_RLRLR) (checkIsoPath_merge [true, true, false, true, false, true, true] coupledSpindleIsoTree orbit_URL_RLRRL orbit_URL_RLRRR))) (checkIsoPath_merge [true, true, false, true, true] coupledSpindleIsoTree (checkIsoPath_merge [true, true, false, true, true, false] coupledSpindleIsoTree (checkIsoPath_merge [true, true, false, true, true, false, false] coupledSpindleIsoTree orbit_URL_RRLLL orbit_URL_RRLLR) (checkIsoPath_merge [true, true, false, true, true, false, true] coupledSpindleIsoTree orbit_URL_RRLRL orbit_URL_RRLRR)) (checkIsoPath_merge [true, true, false, true, true, true] coupledSpindleIsoTree (checkIsoPath_merge [true, true, false, true, true, true, false] coupledSpindleIsoTree orbit_URL_RRRLL orbit_URL_RRRLR) (checkIsoPath_merge [true, true, false, true, true, true, true] coupledSpindleIsoTree orbit_URL_RRRRL orbit_URL_RRRRR)))))

theorem upperRightLow_equiv_ok :
    checkEquivPath [true, true, false] coupledSpindleIsoTree 86381 = .some 98808 :=
  (checkEquivPath_merge [true, true, false] coupledSpindleIsoTree 86381 92417 98808 (checkEquivPath_merge [true, true, false, false] coupledSpindleIsoTree 86381 89530 92417 (checkEquivPath_merge [true, true, false, false, false] coupledSpindleIsoTree 86381 87932 89530 (checkEquivPath_merge [true, true, false, false, false, false] coupledSpindleIsoTree 86381 87121 87932 (checkEquivPath_merge [true, true, false, false, false, false, false] coupledSpindleIsoTree 86381 86738 87121 equiv_URL_LLLLL equiv_URL_LLLLR) (checkEquivPath_merge [true, true, false, false, false, false, true] coupledSpindleIsoTree 87121 87529 87932 equiv_URL_LLLRL equiv_URL_LLLRR)) (checkEquivPath_merge [true, true, false, false, false, true] coupledSpindleIsoTree 87932 88745 89530 (checkEquivPath_merge [true, true, false, false, false, true, false] coupledSpindleIsoTree 87932 88326 88745 equiv_URL_LLRLL equiv_URL_LLRLR) (checkEquivPath_merge [true, true, false, false, false, true, true] coupledSpindleIsoTree 88745 89150 89530 equiv_URL_LLRRL equiv_URL_LLRRR))) (checkEquivPath_merge [true, true, false, false, true] coupledSpindleIsoTree 89530 90988 92417 (checkEquivPath_merge [true, true, false, false, true, false] coupledSpindleIsoTree 89530 90282 90988 (checkEquivPath_merge [true, true, false, false, true, false, false] coupledSpindleIsoTree 89530 89918 90282 equiv_URL_LRLLL equiv_URL_LRLLR) (checkEquivPath_merge [true, true, false, false, true, false, true] coupledSpindleIsoTree 90282 90634 90988 equiv_URL_LRLRL equiv_URL_LRLRR)) (checkEquivPath_merge [true, true, false, false, true, true] coupledSpindleIsoTree 90988 91699 92417 (checkEquivPath_merge [true, true, false, false, true, true, false] coupledSpindleIsoTree 90988 91342 91699 equiv_URL_LRRLL equiv_URL_LRRLR) (checkEquivPath_merge [true, true, false, false, true, true, true] coupledSpindleIsoTree 91699 92065 92417 equiv_URL_LRRRL equiv_URL_LRRRR)))) (checkEquivPath_merge [true, true, false, true] coupledSpindleIsoTree 92417 95560 98808 (checkEquivPath_merge [true, true, false, true, false] coupledSpindleIsoTree 92417 94021 95560 (checkEquivPath_merge [true, true, false, true, false, false] coupledSpindleIsoTree 92417 93232 94021 (checkEquivPath_merge [true, true, false, true, false, false, false] coupledSpindleIsoTree 92417 92835 93232 equiv_URL_RLLLL equiv_URL_RLLLR) (checkEquivPath_merge [true, true, false, true, false, false, true] coupledSpindleIsoTree 93232 93619 94021 equiv_URL_RLLRL equiv_URL_RLLRR)) (checkEquivPath_merge [true, true, false, true, false, true] coupledSpindleIsoTree 94021 94773 95560 (checkEquivPath_merge [true, true, false, true, false, true, false] coupledSpindleIsoTree 94021 94378 94773 equiv_URL_RLRLL equiv_URL_RLRLR) (checkEquivPath_merge [true, true, false, true, false, true, true] coupledSpindleIsoTree 94773 95171 95560 equiv_URL_RLRRL equiv_URL_RLRRR))) (checkEquivPath_merge [true, true, false, true, true] coupledSpindleIsoTree 95560 97262 98808 (checkEquivPath_merge [true, true, false, true, true, false] coupledSpindleIsoTree 95560 96372 97262 (checkEquivPath_merge [true, true, false, true, true, false, false] coupledSpindleIsoTree 95560 95966 96372 equiv_URL_RRLLL equiv_URL_RRLLR) (checkEquivPath_merge [true, true, false, true, true, false, true] coupledSpindleIsoTree 96372 96848 97262 equiv_URL_RRLRL equiv_URL_RRLRR)) (checkEquivPath_merge [true, true, false, true, true, true] coupledSpindleIsoTree 97262 98050 98808 (checkEquivPath_merge [true, true, false, true, true, true, false] coupledSpindleIsoTree 97262 97644 98050 equiv_URL_RRRLL equiv_URL_RRRLR) (checkEquivPath_merge [true, true, false, true, true, true, true] coupledSpindleIsoTree 98050 98454 98808 equiv_URL_RRRRL equiv_URL_RRRRR)))))

end TruthMines.UnitEquilateralTriangleDensity
