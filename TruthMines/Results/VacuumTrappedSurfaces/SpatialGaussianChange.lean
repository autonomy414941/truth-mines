module

public import TruthMines.Results.VacuumTrappedSurfaces.GaussianGaugeUniqueness

/-! # Spatial changes of coordinates in the Gaussian gauge

Time-independent changes of the spatial atlas preserve the true normalized
normal direction. Both first and second fundamental forms transform as
covariant two-tensors, directly from the metric and connection pullback laws.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter Finset Matrix Bundle
open scoped ContDiff Manifold Topology BigOperators
open TruthMines.BlackHoleUniqueness TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveEvolution
open TruthMines.BlackHoleUniqueness.ManifoldKilling.OpenModel
open TruthMines.BlackHoleUniqueness.ManifoldVacuum
open TruthMines.VacuumTrappedSurfaces.GaussianData
open TruthMines.VacuumTrappedSurfaces.WaveCoordinates
namespace TruthMines.VacuumTrappedSurfaces.CoordinateGaussian
local notation "M" => Matrix (Fin 4) (Fin 4) ℝ

/-- Lift any spatial coordinate change without changing time. -/
def liftSpatial (φ : Vec3 → Vec3) (z : Vec4) : Vec4 :=
  splitChart.symm ((splitChart z).1,φ (splitChart z).2)

@[simp] theorem liftSpatial_split (φ : Vec3 → Vec3) (z : Vec4) :
    splitChart (liftSpatial φ z) = ((splitChart z).1,φ (splitChart z).2) := splitChart.apply_symm_apply _

@[simp] theorem liftSpatial_slice (φ : Vec3 → Vec3) (y : Vec3) :
    liftSpatial φ (initialSlice y) = initialSlice (φ y) := by
  apply splitChart.injective
  rw [liftSpatial_split,split_initial,split_initial]

/-- Its full differential is block diagonal. -/
theorem liftSpatial_hasFDerivAt {φ : Vec3 → Vec3} {z : Vec4}
    (hφ : DifferentiableAt ℝ φ (splitChart z).2) :
    HasFDerivAt (liftSpatial φ)
      (splitChart.symm.toContinuousLinearMap.comp
        (((ContinuousLinearMap.fst ℝ ℝ Vec3).comp splitChart.toContinuousLinearMap).prod
          ((fderiv ℝ φ (splitChart z).2).comp ((ContinuousLinearMap.snd ℝ ℝ Vec3).comp splitChart.toContinuousLinearMap)))) z := by
  let P := (ContinuousLinearMap.fst ℝ ℝ Vec3).comp splitChart.toContinuousLinearMap
  let Q := (ContinuousLinearMap.snd ℝ ℝ Vec3).comp splitChart.toContinuousLinearMap
  have hP : HasFDerivAt (fun z : Vec4 => (splitChart z).1) P z := P.hasFDerivAt
  have hQ : HasFDerivAt (fun z : Vec4 => (splitChart z).2) Q z := Q.hasFDerivAt
  exact splitChart.symm.toContinuousLinearMap.hasFDerivAt.comp z (hP.prodMk (hφ.hasFDerivAt.comp z hQ))

theorem liftSpatial_derivative {φ : Vec3 → Vec3} {z : Vec4}
    (hφ : DifferentiableAt ℝ φ (splitChart z).2) (v : Vec4) :
    fderiv ℝ (liftSpatial φ) z v = splitChart.symm ((splitChart v).1,fderiv ℝ φ (splitChart z).2 (splitChart v).2) := by
  rw [(liftSpatial_hasFDerivAt hφ).fderiv]
  rfl

/-- The genuine Jacobian entries, including the two off-diagonal zero blocks. -/
theorem liftSpatial_jacobian {φ : Vec3 → Vec3} {z : Vec4}
    (hφ : DifferentiableAt ℝ φ (splitChart z).2) :
    jacobianMat4 (liftSpatial φ) z = border 1 0 (fun i j => (fderiv ℝ φ (splitChart z).2 (basisVec3 j)) i) := by
  have hd := (liftSpatial_hasFDerivAt hφ).differentiableAt
  ext i j
  rw [jacobianMat4_eq_fderiv_apply hd,liftSpatial_derivative hφ]
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
  · rw [basisVec4,split_time_axis,←WaveEvolution.split_time,splitChart.apply_symm_apply]
    simp
  · rw [basisVec4,split_spatial_axis,←WaveEvolution.split_time,splitChart.apply_symm_apply]
    rfl
  · rw [basisVec4,split_time_axis,map_zero,←WaveEvolution.split_space,splitChart.apply_symm_apply]
    rfl
  · rw [basisVec4,split_spatial_axis,←WaveEvolution.split_space,splitChart.apply_symm_apply]
    rfl

/-- No tangential Hessian of the time coordinate can appear in the
connection transformation law. -/
theorem liftSpatial_time_hessian (φ : Vec3 → Vec3) (z : Vec4) (i j : Fin 4) :
    pderiv4 i (pderiv4 j (fun x => liftSpatial φ x 0)) z = 0 := by
  have eq : (fun x => liftSpatial φ x 0) = fun x : Vec4 => x 0 := by
    funext x
    rw [←WaveEvolution.split_time,liftSpatial_split,WaveEvolution.split_time]
  have dd : pderiv4 j (fun x : Vec4 => x 0) = fun _ => basisVec4 j 0 := by
    funext x
    change (fderiv ℝ (EuclideanSpace.proj 0 : Vec4 →L[ℝ] ℝ) x (basisVec4 j)) = _
    rw [ContinuousLinearMap.fderiv]
    rfl
  rw [eq,dd]
  simp [pderiv4]

/-- A spatial open coordinate change lifted to the actual four-space. -/
def spatialChart (e : OpenPartialHomeomorph Vec3 Vec3) : OpenPartialHomeomorph Vec4 Vec4 :=
  splitChart.toHomeomorph.toOpenPartialHomeomorph.trans
    (((OpenPartialHomeomorph.refl ℝ).prod e).trans splitChart.symm.toHomeomorph.toOpenPartialHomeomorph)

@[simp] theorem spatialChart_apply (e : OpenPartialHomeomorph Vec3 Vec3) :
    (spatialChart e : Vec4 → Vec4) = liftSpatial e := rfl

@[simp] theorem spatialChart_symm_apply (e : OpenPartialHomeomorph Vec3 Vec3) :
    ((spatialChart e).symm : Vec4 → Vec4) = liftSpatial e.symm := rfl

@[simp] theorem spatialChart_source (e : OpenPartialHomeomorph Vec3 Vec3) :
    (spatialChart e).source = {z | (splitChart z).2∈e.source} := by
  ext z
  change (z∈(Set.univ : Set Vec4) ∧ ((splitChart z).1∈(Set.univ : Set ℝ) ∧ (splitChart z).2∈e.source) ∧
    liftSpatial e z∈(Set.univ : Set Vec4)) ↔ _
  simp

theorem liftSpatial_smooth {φ : Vec3 → Vec3} {O : Set Vec3} (sm : ContDiffOn ℝ ∞ φ O) :
    ContDiffOn ℝ ∞ (liftSpatial φ) {z | (splitChart z).2∈O} := by
  have P : ContDiff ℝ ∞ (fun z : Vec4 => (splitChart z).1) := contDiff_fst.comp splitChart.contDiff
  have Q : ContDiff ℝ ∞ (fun z : Vec4 => (splitChart z).2) := contDiff_snd.comp splitChart.contDiff
  exact splitChart.symm.contDiff.comp_contDiffOn (P.contDiffOn.prodMk (sm.comp Q.contDiffOn (fun _ h => h)))

theorem spatialChart_smooth (e : OpenPartialHomeomorph Vec3 Vec3)
    (se : ContDiffOn ℝ ∞ (e : Vec3 → Vec3) e.source) (si : ContDiffOn ℝ ∞ (e.symm : Vec3 → Vec3) e.target) :
    ContDiffOn ℝ ∞ (spatialChart e : Vec4 → Vec4) (spatialChart e).source ∧
    ContDiffOn ℝ ∞ ((spatialChart e).symm : Vec4 → Vec4) (spatialChart e).target := by
  refine ⟨by simpa only [spatialChart_apply,spatialChart_source] using liftSpatial_smooth se,?_⟩
  have eq : (spatialChart e).target = {z | (splitChart z).2∈e.target} := by
    change ((spatialChart e).symm).source = _
    ext z
    change (z∈(Set.univ : Set Vec4) ∧ ((splitChart z).1∈(Set.univ : Set ℝ) ∧ (splitChart z).2∈e.target)) ∧
      liftSpatial e.symm z∈(Set.univ : Set Vec4) ↔ _
    simp
  simpa only [spatialChart_symm_apply,eq] using liftSpatial_smooth si

/-- Matrix entries of the pulled-back spatial block are the usual two
covariant factors, with neither time component contributing. -/
theorem liftSpatial_pullback_spatial {φ : Vec3 → Vec3} {z : Vec4}
    (hφ : DifferentiableAt ℝ φ (splitChart z).2) (h : Sym2Field4) (i j : Fin 3) :
    pullbackSym2_4 (liftSpatial φ) h z i.succ j.succ =
      ∑ a : Fin 3,∑ b : Fin 3,h (liftSpatial φ z) a.succ b.succ *
        (fderiv ℝ φ (splitChart z).2 (basisVec3 i)) a * (fderiv ℝ φ (splitChart z).2 (basisVec3 j)) b := by
  rw [pullbackSym2_4_apply,liftSpatial_jacobian hφ]
  simp_rw [GaussianData.split_time]
  simp only [border_0s,border_ss,Pi.zero_apply,zero_mul,mul_zero,sum_const_zero,zero_add,add_zero]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  ring

/-- The inverse Jacobian has the same time row, even for arbitrary
non-orthogonal spatial coordinate transitions. -/
theorem liftSpatial_inverse_time {φ : Vec3 → Vec3} {z : Vec4}
    (hφ : DifferentiableAt ℝ φ (splitChart z).2) (jd : IsUnit (jacobianMat4 (liftSpatial φ) z).det) (s : Fin 4) :
    (jacobianMat4 (liftSpatial φ) z)⁻¹ 0 s = (1 : M) 0 s := by
  have E := congrArg (fun A : M => A 0 s) (Matrix.mul_nonsing_inv (jacobianMat4 (liftSpatial φ) z) jd)
  change (∑ a, jacobianMat4 (liftSpatial φ) z 0 a * (jacobianMat4 (liftSpatial φ) z)⁻¹ a s) = _ at E
  conv_lhs at E => rw [GaussianData.split_time]
  simp [liftSpatial_jacobian hφ] at E ⊢
  exact E

/-- The true time Christoffel symbol, and hence minus the ambient second
form, transforms by the same spatial covariant factors. -/
theorem liftSpatial_second {φ : Vec3 → Vec3} {O V : Set Vec4} {h : Sym2Field4}
    (vac : SatisfiesEinsteinVacuum4 h V) (oO : IsOpen O) (maps : MapsTo (liftSpatial φ) O V)
    (sm : ContDiffOn ℝ ∞ (liftSpatial φ) O) {z : Vec4} (hz : z∈O)
    (hφ : DifferentiableAt ℝ φ (splitChart z).2) (jd : IsUnit (jacobianMat4 (liftSpatial φ) z).det) (i j : Fin 3) :
    -christoffel4 (pullbackSym2_4 (liftSpatial φ) h) z 0 i.succ j.succ =
      ∑ a : Fin 3,∑ b : Fin 3,-christoffel4 h (liftSpatial φ z) 0 a.succ b.succ *
        (fderiv ℝ φ (splitChart z).2 (basisVec3 i)) a * (fderiv ℝ φ (splitChart z).2 (basisVec3 j)) b := by
  rw [christoffel4_pullback_on oO vac.isOpen_domain maps (sm.of_le (by norm_num))
    (fun a b => (vac.smooth a b).of_le (by norm_num)) (fun x hx => (vac.lorentzian x hx).isSymm)
    hz jd (isUnit_iff_ne_zero.2 (ne_of_lt (vac.lorentzian _ (maps hz)).det_neg))]
  simp_rw [liftSpatial_inverse_time hφ jd]
  rw [GaussianData.split_time]
  simp [Matrix.one_apply,liftSpatial_time_hessian]
  simp_rw [liftSpatial_jacobian hφ,GaussianData.split_time]
  have nz (a : Fin 3) : (0 : Fin 4) ≠ a.succ := ne_of_lt (Fin.succ_pos a)
  simp [←Finset.sum_neg_distrib,nz]

end TruthMines.VacuumTrappedSurfaces.CoordinateGaussian
