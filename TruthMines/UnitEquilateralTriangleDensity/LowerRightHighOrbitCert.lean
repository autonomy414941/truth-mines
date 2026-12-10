import TruthMines.UnitEquilateralTriangleDensity.DiscreteMaskChecker

/-!
# Planar Isometry Orbit and Bijection Certificate Octant `[false, true, true]`

Certifies zero-sum planar-isometry congruence orbits and bijective `PolyBucketTree` lookup across
all `32` depth-`8` leaves (`indices 48123 .. 60875`) in octant `[false, true, true]`.
-/

set_option autoImplicit false

namespace TruthMines.UnitEquilateralTriangleDensity

private theorem orbit_LRH_LLLLL :
    checkIsoPath [false, true, true, false, false, false, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRH_LLLLR :
    checkIsoPath [false, true, true, false, false, false, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRH_LLLRL :
    checkIsoPath [false, true, true, false, false, false, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRH_LLLRR :
    checkIsoPath [false, true, true, false, false, false, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRH_LLRLL :
    checkIsoPath [false, true, true, false, false, true, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRH_LLRLR :
    checkIsoPath [false, true, true, false, false, true, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRH_LLRRL :
    checkIsoPath [false, true, true, false, false, true, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRH_LLRRR :
    checkIsoPath [false, true, true, false, false, true, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRH_LRLLL :
    checkIsoPath [false, true, true, false, true, false, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRH_LRLLR :
    checkIsoPath [false, true, true, false, true, false, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRH_LRLRL :
    checkIsoPath [false, true, true, false, true, false, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRH_LRLRR :
    checkIsoPath [false, true, true, false, true, false, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRH_LRRLL :
    checkIsoPath [false, true, true, false, true, true, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRH_LRRLR :
    checkIsoPath [false, true, true, false, true, true, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRH_LRRRL :
    checkIsoPath [false, true, true, false, true, true, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRH_LRRRR :
    checkIsoPath [false, true, true, false, true, true, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRH_RLLLL :
    checkIsoPath [false, true, true, true, false, false, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRH_RLLLR :
    checkIsoPath [false, true, true, true, false, false, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRH_RLLRL :
    checkIsoPath [false, true, true, true, false, false, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRH_RLLRR :
    checkIsoPath [false, true, true, true, false, false, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRH_RLRLL :
    checkIsoPath [false, true, true, true, false, true, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRH_RLRLR :
    checkIsoPath [false, true, true, true, false, true, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRH_RLRRL :
    checkIsoPath [false, true, true, true, false, true, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRH_RLRRR :
    checkIsoPath [false, true, true, true, false, true, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRH_RRLLL :
    checkIsoPath [false, true, true, true, true, false, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRH_RRLLR :
    checkIsoPath [false, true, true, true, true, false, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRH_RRLRL :
    checkIsoPath [false, true, true, true, true, false, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRH_RRLRR :
    checkIsoPath [false, true, true, true, true, false, true, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRH_RRRLL :
    checkIsoPath [false, true, true, true, true, true, false, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRH_RRRLR :
    checkIsoPath [false, true, true, true, true, true, false, true] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRH_RRRRL :
    checkIsoPath [false, true, true, true, true, true, true, false] coupledSpindleIsoTree = true := by
  decide +kernel
private theorem orbit_LRH_RRRRR :
    checkIsoPath [false, true, true, true, true, true, true, true] coupledSpindleIsoTree = true := by
  decide +kernel

private theorem equiv_LRH_LLLLL :
    checkEquivPath [false, true, true, false, false, false, false, false] coupledSpindleIsoTree 48123 = .some 48482 := by
  decide +kernel
private theorem equiv_LRH_LLLLR :
    checkEquivPath [false, true, true, false, false, false, false, true] coupledSpindleIsoTree 48482 = .some 48898 := by
  decide +kernel
private theorem equiv_LRH_LLLRL :
    checkEquivPath [false, true, true, false, false, false, true, false] coupledSpindleIsoTree 48898 = .some 49304 := by
  decide +kernel
private theorem equiv_LRH_LLLRR :
    checkEquivPath [false, true, true, false, false, false, true, true] coupledSpindleIsoTree 49304 = .some 49729 := by
  decide +kernel
private theorem equiv_LRH_LLRLL :
    checkEquivPath [false, true, true, false, false, true, false, false] coupledSpindleIsoTree 49729 = .some 50099 := by
  decide +kernel
private theorem equiv_LRH_LLRLR :
    checkEquivPath [false, true, true, false, false, true, false, true] coupledSpindleIsoTree 50099 = .some 50499 := by
  decide +kernel
private theorem equiv_LRH_LLRRL :
    checkEquivPath [false, true, true, false, false, true, true, false] coupledSpindleIsoTree 50499 = .some 50898 := by
  decide +kernel
private theorem equiv_LRH_LLRRR :
    checkEquivPath [false, true, true, false, false, true, true, true] coupledSpindleIsoTree 50898 = .some 51325 := by
  decide +kernel
private theorem equiv_LRH_LRLLL :
    checkEquivPath [false, true, true, false, true, false, false, false] coupledSpindleIsoTree 51325 = .some 51846 := by
  decide +kernel
private theorem equiv_LRH_LRLLR :
    checkEquivPath [false, true, true, false, true, false, false, true] coupledSpindleIsoTree 51846 = .some 52283 := by
  decide +kernel
private theorem equiv_LRH_LRLRL :
    checkEquivPath [false, true, true, false, true, false, true, false] coupledSpindleIsoTree 52283 = .some 52743 := by
  decide +kernel
private theorem equiv_LRH_LRLRR :
    checkEquivPath [false, true, true, false, true, false, true, true] coupledSpindleIsoTree 52743 = .some 53187 := by
  decide +kernel
private theorem equiv_LRH_LRRLL :
    checkEquivPath [false, true, true, false, true, true, false, false] coupledSpindleIsoTree 53187 = .some 53564 := by
  decide +kernel
private theorem equiv_LRH_LRRLR :
    checkEquivPath [false, true, true, false, true, true, false, true] coupledSpindleIsoTree 53564 = .some 53917 := by
  decide +kernel
private theorem equiv_LRH_LRRRL :
    checkEquivPath [false, true, true, false, true, true, true, false] coupledSpindleIsoTree 53917 = .some 54273 := by
  decide +kernel
private theorem equiv_LRH_LRRRR :
    checkEquivPath [false, true, true, false, true, true, true, true] coupledSpindleIsoTree 54273 = .some 54659 := by
  decide +kernel
private theorem equiv_LRH_RLLLL :
    checkEquivPath [false, true, true, true, false, false, false, false] coupledSpindleIsoTree 54659 = .some 55033 := by
  decide +kernel
private theorem equiv_LRH_RLLLR :
    checkEquivPath [false, true, true, true, false, false, false, true] coupledSpindleIsoTree 55033 = .some 55422 := by
  decide +kernel
private theorem equiv_LRH_RLLRL :
    checkEquivPath [false, true, true, true, false, false, true, false] coupledSpindleIsoTree 55422 = .some 55812 := by
  decide +kernel
private theorem equiv_LRH_RLLRR :
    checkEquivPath [false, true, true, true, false, false, true, true] coupledSpindleIsoTree 55812 = .some 56175 := by
  decide +kernel
private theorem equiv_LRH_RLRLL :
    checkEquivPath [false, true, true, true, false, true, false, false] coupledSpindleIsoTree 56175 = .some 56534 := by
  decide +kernel
private theorem equiv_LRH_RLRLR :
    checkEquivPath [false, true, true, true, false, true, false, true] coupledSpindleIsoTree 56534 = .some 56887 := by
  decide +kernel
private theorem equiv_LRH_RLRRL :
    checkEquivPath [false, true, true, true, false, true, true, false] coupledSpindleIsoTree 56887 = .some 57243 := by
  decide +kernel
private theorem equiv_LRH_RLRRR :
    checkEquivPath [false, true, true, true, false, true, true, true] coupledSpindleIsoTree 57243 = .some 57599 := by
  decide +kernel
private theorem equiv_LRH_RRLLL :
    checkEquivPath [false, true, true, true, true, false, false, false] coupledSpindleIsoTree 57599 = .some 57973 := by
  decide +kernel
private theorem equiv_LRH_RRLLR :
    checkEquivPath [false, true, true, true, true, false, false, true] coupledSpindleIsoTree 57973 = .some 58326 := by
  decide +kernel
private theorem equiv_LRH_RRLRL :
    checkEquivPath [false, true, true, true, true, false, true, false] coupledSpindleIsoTree 58326 = .some 58711 := by
  decide +kernel
private theorem equiv_LRH_RRLRR :
    checkEquivPath [false, true, true, true, true, false, true, true] coupledSpindleIsoTree 58711 = .some 59097 := by
  decide +kernel
private theorem equiv_LRH_RRRLL :
    checkEquivPath [false, true, true, true, true, true, false, false] coupledSpindleIsoTree 59097 = .some 59583 := by
  decide +kernel
private theorem equiv_LRH_RRRLR :
    checkEquivPath [false, true, true, true, true, true, false, true] coupledSpindleIsoTree 59583 = .some 60037 := by
  decide +kernel
private theorem equiv_LRH_RRRRL :
    checkEquivPath [false, true, true, true, true, true, true, false] coupledSpindleIsoTree 60037 = .some 60461 := by
  decide +kernel
private theorem equiv_LRH_RRRRR :
    checkEquivPath [false, true, true, true, true, true, true, true] coupledSpindleIsoTree 60461 = .some 60876 := by
  decide +kernel

theorem lowerRightHigh_orbits_ok :
    checkIsoPath [false, true, true] coupledSpindleIsoTree = true :=
  (checkIsoPath_merge [false, true, true] coupledSpindleIsoTree (checkIsoPath_merge [false, true, true, false] coupledSpindleIsoTree (checkIsoPath_merge [false, true, true, false, false] coupledSpindleIsoTree (checkIsoPath_merge [false, true, true, false, false, false] coupledSpindleIsoTree (checkIsoPath_merge [false, true, true, false, false, false, false] coupledSpindleIsoTree orbit_LRH_LLLLL orbit_LRH_LLLLR) (checkIsoPath_merge [false, true, true, false, false, false, true] coupledSpindleIsoTree orbit_LRH_LLLRL orbit_LRH_LLLRR)) (checkIsoPath_merge [false, true, true, false, false, true] coupledSpindleIsoTree (checkIsoPath_merge [false, true, true, false, false, true, false] coupledSpindleIsoTree orbit_LRH_LLRLL orbit_LRH_LLRLR) (checkIsoPath_merge [false, true, true, false, false, true, true] coupledSpindleIsoTree orbit_LRH_LLRRL orbit_LRH_LLRRR))) (checkIsoPath_merge [false, true, true, false, true] coupledSpindleIsoTree (checkIsoPath_merge [false, true, true, false, true, false] coupledSpindleIsoTree (checkIsoPath_merge [false, true, true, false, true, false, false] coupledSpindleIsoTree orbit_LRH_LRLLL orbit_LRH_LRLLR) (checkIsoPath_merge [false, true, true, false, true, false, true] coupledSpindleIsoTree orbit_LRH_LRLRL orbit_LRH_LRLRR)) (checkIsoPath_merge [false, true, true, false, true, true] coupledSpindleIsoTree (checkIsoPath_merge [false, true, true, false, true, true, false] coupledSpindleIsoTree orbit_LRH_LRRLL orbit_LRH_LRRLR) (checkIsoPath_merge [false, true, true, false, true, true, true] coupledSpindleIsoTree orbit_LRH_LRRRL orbit_LRH_LRRRR)))) (checkIsoPath_merge [false, true, true, true] coupledSpindleIsoTree (checkIsoPath_merge [false, true, true, true, false] coupledSpindleIsoTree (checkIsoPath_merge [false, true, true, true, false, false] coupledSpindleIsoTree (checkIsoPath_merge [false, true, true, true, false, false, false] coupledSpindleIsoTree orbit_LRH_RLLLL orbit_LRH_RLLLR) (checkIsoPath_merge [false, true, true, true, false, false, true] coupledSpindleIsoTree orbit_LRH_RLLRL orbit_LRH_RLLRR)) (checkIsoPath_merge [false, true, true, true, false, true] coupledSpindleIsoTree (checkIsoPath_merge [false, true, true, true, false, true, false] coupledSpindleIsoTree orbit_LRH_RLRLL orbit_LRH_RLRLR) (checkIsoPath_merge [false, true, true, true, false, true, true] coupledSpindleIsoTree orbit_LRH_RLRRL orbit_LRH_RLRRR))) (checkIsoPath_merge [false, true, true, true, true] coupledSpindleIsoTree (checkIsoPath_merge [false, true, true, true, true, false] coupledSpindleIsoTree (checkIsoPath_merge [false, true, true, true, true, false, false] coupledSpindleIsoTree orbit_LRH_RRLLL orbit_LRH_RRLLR) (checkIsoPath_merge [false, true, true, true, true, false, true] coupledSpindleIsoTree orbit_LRH_RRLRL orbit_LRH_RRLRR)) (checkIsoPath_merge [false, true, true, true, true, true] coupledSpindleIsoTree (checkIsoPath_merge [false, true, true, true, true, true, false] coupledSpindleIsoTree orbit_LRH_RRRLL orbit_LRH_RRRLR) (checkIsoPath_merge [false, true, true, true, true, true, true] coupledSpindleIsoTree orbit_LRH_RRRRL orbit_LRH_RRRRR)))))

theorem lowerRightHigh_equiv_ok :
    checkEquivPath [false, true, true] coupledSpindleIsoTree 48123 = .some 60876 :=
  (checkEquivPath_merge [false, true, true] coupledSpindleIsoTree 48123 54659 60876 (checkEquivPath_merge [false, true, true, false] coupledSpindleIsoTree 48123 51325 54659 (checkEquivPath_merge [false, true, true, false, false] coupledSpindleIsoTree 48123 49729 51325 (checkEquivPath_merge [false, true, true, false, false, false] coupledSpindleIsoTree 48123 48898 49729 (checkEquivPath_merge [false, true, true, false, false, false, false] coupledSpindleIsoTree 48123 48482 48898 equiv_LRH_LLLLL equiv_LRH_LLLLR) (checkEquivPath_merge [false, true, true, false, false, false, true] coupledSpindleIsoTree 48898 49304 49729 equiv_LRH_LLLRL equiv_LRH_LLLRR)) (checkEquivPath_merge [false, true, true, false, false, true] coupledSpindleIsoTree 49729 50499 51325 (checkEquivPath_merge [false, true, true, false, false, true, false] coupledSpindleIsoTree 49729 50099 50499 equiv_LRH_LLRLL equiv_LRH_LLRLR) (checkEquivPath_merge [false, true, true, false, false, true, true] coupledSpindleIsoTree 50499 50898 51325 equiv_LRH_LLRRL equiv_LRH_LLRRR))) (checkEquivPath_merge [false, true, true, false, true] coupledSpindleIsoTree 51325 53187 54659 (checkEquivPath_merge [false, true, true, false, true, false] coupledSpindleIsoTree 51325 52283 53187 (checkEquivPath_merge [false, true, true, false, true, false, false] coupledSpindleIsoTree 51325 51846 52283 equiv_LRH_LRLLL equiv_LRH_LRLLR) (checkEquivPath_merge [false, true, true, false, true, false, true] coupledSpindleIsoTree 52283 52743 53187 equiv_LRH_LRLRL equiv_LRH_LRLRR)) (checkEquivPath_merge [false, true, true, false, true, true] coupledSpindleIsoTree 53187 53917 54659 (checkEquivPath_merge [false, true, true, false, true, true, false] coupledSpindleIsoTree 53187 53564 53917 equiv_LRH_LRRLL equiv_LRH_LRRLR) (checkEquivPath_merge [false, true, true, false, true, true, true] coupledSpindleIsoTree 53917 54273 54659 equiv_LRH_LRRRL equiv_LRH_LRRRR)))) (checkEquivPath_merge [false, true, true, true] coupledSpindleIsoTree 54659 57599 60876 (checkEquivPath_merge [false, true, true, true, false] coupledSpindleIsoTree 54659 56175 57599 (checkEquivPath_merge [false, true, true, true, false, false] coupledSpindleIsoTree 54659 55422 56175 (checkEquivPath_merge [false, true, true, true, false, false, false] coupledSpindleIsoTree 54659 55033 55422 equiv_LRH_RLLLL equiv_LRH_RLLLR) (checkEquivPath_merge [false, true, true, true, false, false, true] coupledSpindleIsoTree 55422 55812 56175 equiv_LRH_RLLRL equiv_LRH_RLLRR)) (checkEquivPath_merge [false, true, true, true, false, true] coupledSpindleIsoTree 56175 56887 57599 (checkEquivPath_merge [false, true, true, true, false, true, false] coupledSpindleIsoTree 56175 56534 56887 equiv_LRH_RLRLL equiv_LRH_RLRLR) (checkEquivPath_merge [false, true, true, true, false, true, true] coupledSpindleIsoTree 56887 57243 57599 equiv_LRH_RLRRL equiv_LRH_RLRRR))) (checkEquivPath_merge [false, true, true, true, true] coupledSpindleIsoTree 57599 59097 60876 (checkEquivPath_merge [false, true, true, true, true, false] coupledSpindleIsoTree 57599 58326 59097 (checkEquivPath_merge [false, true, true, true, true, false, false] coupledSpindleIsoTree 57599 57973 58326 equiv_LRH_RRLLL equiv_LRH_RRLLR) (checkEquivPath_merge [false, true, true, true, true, false, true] coupledSpindleIsoTree 58326 58711 59097 equiv_LRH_RRLRL equiv_LRH_RRLRR)) (checkEquivPath_merge [false, true, true, true, true, true] coupledSpindleIsoTree 59097 60037 60876 (checkEquivPath_merge [false, true, true, true, true, true, false] coupledSpindleIsoTree 59097 59583 60037 equiv_LRH_RRRLL equiv_LRH_RRRLR) (checkEquivPath_merge [false, true, true, true, true, true, true] coupledSpindleIsoTree 60037 60461 60876 equiv_LRH_RRRRL equiv_LRH_RRRRR)))))

end TruthMines.UnitEquilateralTriangleDensity
