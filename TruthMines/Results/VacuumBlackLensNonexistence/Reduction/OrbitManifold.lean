module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.Interfaces
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.OrbitQuotient
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.CircularEnd
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.BoundaryAndRods
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.DegenerateCollar

/-!
# Seam C1: Orbit Manifold, Intrinsic 5D Circularity, Bochner Charts, Horizon Topology & Degenerate Collar

Assembles the unconditional Seam C1 theorem
```lean
theorem orbitManifoldData_exists (S : SmoothVacuumBlackHoleExterior) :
    Nonempty (OrbitManifoldData S)
```
combining:
1. Smooth simply connected 2D orbit-space interior `BReg S`, `projReg S`, `gramOnB S`, and the
   connected local circular block-diagonal chart atlas (`OrbitManifold.OrbitQuotient`).
2. Asymptotically circularized end diffeomorphism `CircularEndChart S` (`OrbitManifold.CircularEnd`).
3. Finite ordered unimodular rod chains, circularized axis-corner and open-axis Bochner charts,
   `U(1)²`-equivariant horizon homeomorphism `S.H ≃ₜ TorusGluedSpace vL_hor vR_hor`, and smooth
   proper horizon meridian data (`OrbitManifold.BoundaryAndRods`).
4. Smooth circular 5D Gaussian-null collar `DegenerateCollarData S vL_hor vR_hor horizonMeridian`
   in the degenerate (`S.κ = 0`) regime (`OrbitManifold.DegenerateCollar`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction

noncomputable section

/-- Unconditional existence of the Seam C1 orbit-manifold, circularity, Bochner-chart, horizon
topology, and degenerate Gaussian-null collar package for every smooth 5D vacuum black-hole
exterior `S`. -/
theorem orbitManifoldData_exists (S : SmoothVacuumBlackHoleExterior) :
    Nonempty (OrbitManifoldData S) := by
  obtain ⟨endC⟩ := OrbitManifold.circularEndChart_exists S
  obtain ⟨rod⟩ := OrbitManifold.rodChainData_exists S
  exact ⟨{
    B_reg := OrbitManifold.BReg S
    proj := OrbitManifold.projReg S
    proj_smooth := OrbitManifold.projReg_smooth S
    proj_surj := OrbitManifold.projReg_surj S
    proj_station := fun s _ hp => OrbitManifold.projReg_station S s hp
    proj_axial := fun θ₁ θ₂ _ hp => OrbitManifold.projReg_axial S θ₁ θ₂ hp
    proj_fiber_eq := fun _ hp _ hp' => OrbitManifold.projReg_fiber_eq S hp hp'
    gramOnB := OrbitManifold.gramOnB S
    gramOnB_eq := fun _ hp => OrbitManifold.gramOnB_eq S hp
    atlas := OrbitManifold.localCircularAtlas S
    endCirc := endC
    vL_hor := rod.vL_hor
    vR_hor := rod.vR_hor
    vL_hor_prim := rod.vL_hor_prim
    vR_hor_prim := rod.vR_hor_prim
    horizonHomeoRaw := rod.horizonHomeoRaw
    horizonHomeoRaw_equiv := rod.horizonHomeoRaw_equiv
    horizonMeridian := rod.horizonMeridian.shrinkEps
    degCollar := fun hκ =>
      OrbitManifold.degenerateCollarData_exists S rod.vL_hor_prim rod.vR_hor_prim
        rod.horizonMeridian hκ
    nLeft := rod.nLeft
    nRight := rod.nRight
    rodLeft := rod.rodLeft
    rodRight := rod.rodRight
    rodLeft_zero := rod.rodLeft_zero
    rodRight_zero := rod.rodRight_zero
    rodLeft_outer := rod.rodLeft_outer
    rodRight_outer := rod.rodRight_outer
    rodLeft_prim := rod.rodLeft_prim
    rodRight_prim := rod.rodRight_prim
    rodLeft_unimod := rod.rodLeft_unimod
    rodRight_unimod := rod.rodRight_unimod
    cornerLeft := rod.cornerLeft
    cornerRight := rod.cornerRight
    cornerLeft_mem := rod.cornerLeft_mem
    cornerRight_mem := rod.cornerRight_mem
    cornerLeft_inj := rod.cornerLeft_inj
    cornerRight_inj := rod.cornerRight_inj
    corners_disjoint := rod.corners_disjoint
    corners_cover := rod.corners_cover
    cornerLeftChart := rod.cornerLeftChart
    cornerRightChart := rod.cornerRightChart
    openAxisCharts := rod.openAxisCharts }⟩

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction
