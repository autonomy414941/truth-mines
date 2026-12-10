import TruthMines.UnitEquilateralTriangleDensity.DiscreteMaskChecker
import TruthMines.UnitEquilateralTriangleDensity.LowerLeftLowOrbitCert
import TruthMines.UnitEquilateralTriangleDensity.LowerLeftHighOrbitCert
import TruthMines.UnitEquilateralTriangleDensity.LowerRightLowOrbitCert
import TruthMines.UnitEquilateralTriangleDensity.LowerRightHighOrbitCert
import TruthMines.UnitEquilateralTriangleDensity.UpperLeftLowOrbitCert
import TruthMines.UnitEquilateralTriangleDensity.UpperLeftHighOrbitCert
import TruthMines.UnitEquilateralTriangleDensity.UpperRightLowOrbitCert
import TruthMines.UnitEquilateralTriangleDensity.UpperRightHighOrbitCert

/-!
# Complete Planar Isometry Orbit Decomposition and Polynomial Bijection Certificate

Combines the eight depth-`3` tree-octant certificates, the singleton and pair equivalence check,
and the `PolyBucketTree` well-formedness & absolute-magnitude sum check (`110,655` entries,
`∑ |c_S| = 32,136,943,955`).
-/

set_option autoImplicit false

namespace TruthMines.UnitEquilateralTriangleDensity

theorem coupledSpindleIsoTree_decomp_ok :
    checkIsoTree coupledSpindleIsoTree = true :=
  checkIsoPath_merge [] coupledSpindleIsoTree
    (checkIsoPath_merge [false] coupledSpindleIsoTree
      (checkIsoPath_merge [false, false] coupledSpindleIsoTree
        lowerLeftLow_orbits_ok lowerLeftHigh_orbits_ok)
      (checkIsoPath_merge [false, true] coupledSpindleIsoTree
        lowerRightLow_orbits_ok lowerRightHigh_orbits_ok))
    (checkIsoPath_merge [true] coupledSpindleIsoTree
      (checkIsoPath_merge [true, false] coupledSpindleIsoTree
        upperLeftLow_orbits_ok upperLeftHigh_orbits_ok)
      (checkIsoPath_merge [true, true] coupledSpindleIsoTree
        upperRightLow_orbits_ok upperRightHigh_orbits_ok))

theorem coupledSpindle_baseRawEquiv_ok :
    checkBaseRawEquiv = .some 276 := by
  decide +kernel

theorem coupledSpindle_isoEquiv_ok :
    checkEquivTreeOf coupledSpindlePolyTree coupledSpindleIsoTree 276 = .some 110655 :=
  checkEquivPath_merge [] coupledSpindleIsoTree 276 60876 110655
    (checkEquivPath_merge [false] coupledSpindleIsoTree 276 34416 60876
      (checkEquivPath_merge [false, false] coupledSpindleIsoTree 276 20173 34416
        lowerLeftLow_equiv_ok lowerLeftHigh_equiv_ok)
      (checkEquivPath_merge [false, true] coupledSpindleIsoTree 34416 48123 60876
        lowerRightLow_equiv_ok lowerRightHigh_equiv_ok))
    (checkEquivPath_merge [true] coupledSpindleIsoTree 60876 86381 110655
      (checkEquivPath_merge [true, false] coupledSpindleIsoTree 60876 73623 86381
        upperLeftLow_equiv_ok upperLeftHigh_equiv_ok)
      (checkEquivPath_merge [true, true] coupledSpindleIsoTree 86381 98808 110655
        upperRightLow_equiv_ok upperRightHigh_equiv_ok))

theorem coupledSpindlePolyTree_wf_ok :
    checkPolyTreeWF 13 coupledSpindlePolyTree = .some (110655, 32136943955) := by
  decide +kernel

end TruthMines.UnitEquilateralTriangleDensity
