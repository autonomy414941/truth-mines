module

public import TruthMines.VacuumTrappedSurfaces.SpatialGaussianChange

/-! # The genuine initial tensors under spatial atlas transitions -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter Finset Bundle Matrix
open scoped ContDiff Manifold Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian TruthMines.BlackHoleUniqueness
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveEvolution
open TruthMines.VacuumTrappedSurfaces.GaussianData
open TruthMines.VacuumTrappedSurfaces.WaveCoordinates
open TruthMines.BlackHoleUniqueness.ManifoldKilling.OpenModel
open TruthMines.BlackHoleUniqueness.ManifoldVacuum
namespace TruthMines.VacuumTrappedSurfaces.CoordinateGaussian
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "M" => Matrix (Fin 4) (Fin 4) ℝ
variable {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]

omit [IsManifold I₃ ∞ S] in
/-- Every actual smooth spatial atlas transition has smooth forward and
inverse maps on its true domain. -/
theorem initialTransition_smooth (c d : OpenPartialHomeomorph S Vec3)
    (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S) (hd : d ∈ IsManifold.maximalAtlas I₃ ∞ S) :
    ContDiffOn ℝ ∞ (c.symm.trans d : Vec3 → Vec3) (c.symm.trans d).source := by
  intro y hy
  exact (((contMDiffAt_of_mem_maximalAtlas hd hy.2).comp y
    (contMDiffAt_symm_of_mem_maximalAtlas hc hy.1)).contDiffAt).contDiffWithinAt

/-- The differential of the real atlas transition sends a coordinate vector
to the coordinate components of the same tangent vector, not a new vector. -/
theorem initialTransition_field (c d : OpenPartialHomeomorph S Vec3)
    (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S) (hd : d ∈ IsManifold.maximalAtlas I₃ ∞ S)
    {y : Vec3} (hy : y∈(c.symm.trans d).source) (v : Vec3) :
    AtlasChart.field d (fderiv ℝ (c.symm.trans d : Vec3 → Vec3) y v) (c.symm y) =
      AtlasChart.field c v (c.symm y) := by
  let p := c.symm y
  have cp : p∈c.source := c.map_target hy.1
  have inv := inverse_chart_derivative c hc hy.1 v
  have eq : mfderiv I₃ I₃ c.symm y v = AtlasChart.field c v p := by
    apply (AtlasChart.deriv_invertible c hc cp).injective
    exact inv.trans (AtlasChart.push_field c hc v cp).symm
  have chain := mfderiv_comp_apply (g := (d : S → Vec3)) (f := (c.symm : Vec3 → S)) y
    ((contMDiffAt_of_mem_maximalAtlas hd hy.2).mdifferentiableAt (by simp))
    ((contMDiffAt_symm_of_mem_maximalAtlas hc hy.1).mdifferentiableAt (by simp)) v
  change mfderiv I₃ I₃ (c.symm.trans d : Vec3 → Vec3) y v = _ at chain
  rw [mfderiv_eq_fderiv,eq] at chain
  change fderiv ℝ (c.symm.trans d : Vec3 → Vec3) y v = mfderiv I₃ I₃ d p (AtlasChart.field c v p) at chain
  rw [chain]
  exact (AtlasChart.deriv_invertible d hd hy.2).inverse_apply_self _

/-- Its derivative is injective, as it compares two invertible true tangent
chart derivatives. -/
theorem initialTransition_injective (c d : OpenPartialHomeomorph S Vec3)
    (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S) (hd : d ∈ IsManifold.maximalAtlas I₃ ∞ S)
    {y : Vec3} (hy : y∈(c.symm.trans d).source) :
    Function.Injective (fderiv ℝ (c.symm.trans d : Vec3 → Vec3) y) := by
  intro v w H
  have E := congrArg (fun z => AtlasChart.field d z (c.symm y)) H
  rw [initialTransition_field c d hc hd hy,initialTransition_field c d hc hd hy] at E
  have P := congrArg (mfderiv I₃ I₃ c (c.symm y)) E
  rw [AtlasChart.push_field c hc v (c.map_target hy.1),AtlasChart.push_field c hc w (c.map_target hy.1)] at P
  exact P

/-- A native covariant two-tensor represented in genuine spatial chart
coordinates. -/
def tensorMatrix (K : ∀ s : S,TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ)
    (c : OpenPartialHomeomorph S Vec3) (y : Vec3) : Mat3 :=
  fun i j => AtlasChart.formInChart c K y (basisVec3 i) (basisVec3 j)

@[simp] theorem tensorMatrix_metric (a : VacuumInitialData Vec3 S) (c : OpenPartialHomeomorph S Vec3) :
    tensorMatrix a.metric.form c = InitialDataChart.metric a c := by
  funext y; ext i j
  unfold tensorMatrix InitialDataChart.metric AtlasChart.chartGram
  rw [show InitialDataChart.basis3 i = basisVec3 i from EuclideanSpace.basisFun_apply (Fin 3) ℝ i,
    show InitialDataChart.basis3 j = basisVec3 j from EuclideanSpace.basisFun_apply (Fin 3) ℝ j]
  rfl

@[simp] theorem tensorMatrix_second (a : VacuumInitialData Vec3 S) (c : OpenPartialHomeomorph S Vec3) :
    tensorMatrix a.second c = InitialDataChart.second a c := by
  funext y; ext i j
  unfold tensorMatrix InitialDataChart.second
  rw [show InitialDataChart.basis3 i = basisVec3 i from EuclideanSpace.basisFun_apply (Fin 3) ℝ i,
    show InitialDataChart.basis3 j = basisVec3 j from EuclideanSpace.basisFun_apply (Fin 3) ℝ j]

/-- Native initial tensors transform with the true spatial Jacobian,
without a condition on the original coordinates or metric components. -/
theorem initialTransition_tensor (K : ∀ s : S,TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ)
    (c d : OpenPartialHomeomorph S Vec3)
    (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S) (hd : d ∈ IsManifold.maximalAtlas I₃ ∞ S)
    {y : Vec3} (hy : y∈(c.symm.trans d).source) (i j : Fin 3) :
    tensorMatrix K c y i j = ∑ a : Fin 3,∑ b : Fin 3,tensorMatrix K d (c.symm.trans d y) a b *
      (fderiv ℝ (c.symm.trans d : Vec3 → Vec3) y (basisVec3 i)) a *
      (fderiv ℝ (c.symm.trans d : Vec3 → Vec3) y (basisVec3 j)) b := by
  let p := c.symm y
  let L := fderiv ℝ (c.symm.trans d : Vec3 → Vec3) y
  let F := fun v : Vec3 => AtlasChart.field d v p
  have same (v : Vec3) : AtlasChart.field c v p = F (L v) := (initialTransition_field c d hc hd hy v).symm
  have pb : d.symm (c.symm.trans d y) = p := d.left_inv hy.2
  let β := InitialDataChart.basis3
  have repr (v : Vec3) (a : Fin 3) : β.repr v a = v a := by
    rw [OrthonormalBasis.coe_toBasis_repr_apply,EuclideanSpace.basisFun_repr]
  have exp (v : Vec3) : ∑ a : Fin 3, v a • basisVec3 a = v := by
    simpa only [repr,show ∀ a : Fin 3, β a = basisVec3 a from fun a => EuclideanSpace.basisFun_apply (Fin 3) ℝ a]
      using β.sum_repr v
  have mapp (v : Vec3) : F v = ∑ a : Fin 3,v a • F (basisVec3 a) := by
    conv_lhs => rw [←exp v]
    change (mfderiv I₃ I₃ d p).inverse (∑ a : Fin 3,v a • basisVec3 a) =
      ∑ a : Fin 3,v a • (mfderiv I₃ I₃ d p).inverse (basisVec3 a)
    simp only [map_sum,map_smul]
  unfold tensorMatrix AtlasChart.formInChart
  rw [same,same,mapp,mapp,pb]
  change K p (∑ a : Fin 3,(L (basisVec3 i)) a • F (basisVec3 a))
    (∑ b : Fin 3,(L (basisVec3 j)) b • F (basisVec3 b)) = _
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  ring

end TruthMines.VacuumTrappedSurfaces.CoordinateGaussian
