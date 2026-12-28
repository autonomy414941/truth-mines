/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeReferenceMeasure5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeStationaryPrincipal5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeScalarDivergence5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing IKFive

lemma rotT2Matrix5_transpose_neg5 (a b : ℝ) :
    (rotT2Matrix5 a b).transpose=rotT2Matrix5 (-a) (-b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotT2Matrix5,Real.cos_neg,Real.sin_neg]

lemma rotT2Matrix5_abs_det5 (a b : ℝ) : |(rotT2Matrix5 a b).det|=1 := by
  have he : (rotT2Matrix5 a b).transpose*rotT2Matrix5 a b=1 := by
    rw [rotT2Matrix5_transpose_neg5,←rotT2Matrix5_add,neg_add_cancel,neg_add_cancel,rotT2Matrix5_zero]
  have h:=congrArg Matrix.det he
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at h
  have hs : |(rotT2Matrix5 a b).det|^2=1 := by rw [sq_abs,pow_two,h]
  nlinarith [abs_nonneg (rotT2Matrix5 a b).det]

lemma nativeMetricDensity_stationaryFlow5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (t : ℝ)
    {x : Vec5} (hx : x∈S.collarDomain5) :
    nativeMetricDensity5 g (stationaryFlow5 Ω₁ Ω₂ t x)=nativeMetricDensity5 g x := by
  have h:=pullbackSym2_5_stationaryFlow5_eq S S.isOpen_collarDomain5 D.vacuum.smooth D.killing_T t x hx
  have he := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ=>Real.sqrt |M.det|) h
  change Real.sqrt |((jacobianMat5 (stationaryFlow5 Ω₁ Ω₂ t) x).transpose*g (stationaryFlow5 Ω₁ Ω₂ t x)*
    jacobianMat5 (stationaryFlow5 Ω₁ Ω₂ t) x).det|=nativeMetricDensity5 g x at he
  rw [ManifoldDivergence.sqrt_abs_det_congruence,jacobianMat5_stationaryFlow5_eq,jacobianMat5_rotT2_5_eq_matrix,
    rotT2Matrix5_abs_det5,one_mul] at he
  exact he

lemma nativeMetricDensity_time_flat5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) :
    AmbientFlat5 S.collarDomain5 S.horizonSet5 (pderiv5 0 (nativeMetricDensity5 g)) := by
  have hd : ∀ z∈S.collarDomain5,(g z).det≠0 := fun z hz=>(D.vacuum.lorentzian z hz).det_neg.ne
  have hs : ∀ z∈S.collarDomain5,(g z).IsSymm := fun z hz=>(D.vacuum.lorentzian z hz).isSymm
  have hμ := nativeMetricDensity_smooth5 D.vacuum.smooth hd
  have hI:=Coordinate.smooth_inv D.vacuum.smooth hd
  have hflat : AmbientFlat5 S.collarDomain5 S.horizonSet5
      (fun z=>nativeMetricDensity5 g z*((1/2:ℝ)*∑ k : Fin 5,∑ l : Fin 5,(g z)⁻¹ k l*
        pderiv5 0 (fun z=>g z l k) z)) :=
    ((AmbientFlat5.sum S.isOpen_collarDomain5 (fun _ h=>h.1) univ fun k _=>
      AmbientFlat5.sum S.isOpen_collarDomain5 (fun _ h=>h.1) univ fun l _=>
        (nativeMetric_time_flat5 D.toFiveDimJetHorizonCollarData l k).mul_left S.isOpen_collarDomain5
          (fun _ h=>h.1) (hI k l)).mul_left S.isOpen_collarDomain5 (fun _ h=>h.1) contDiffOn_const).mul_left
          S.isOpen_collarDomain5 (fun _ h=>h.1) hμ
  apply hflat.congr_on S.isOpen_collarDomain5 (fun _ h=>h.1)
  intro x hx
  rw [nativeMetricDensity_partial5 S.isOpen_collarDomain5 D.vacuum.smooth hs hd hx 0,
    christoffel_trace5 S.isOpen_collarDomain5 hs hx 0]

lemma nativeMetricDensity_drift_flat5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) :
    AmbientFlat5 S.collarDomain5 S.horizonSet5
      (fun x=>fderiv ℝ (nativeMetricDensity5 g) x (nativeTorusVector5 Ω₁ Ω₂ x)) := by
  have hμ := nativeMetricDensity_smooth5 D.vacuum.smooth (fun z hz=>(D.vacuum.lorentzian z hz).det_neg.ne)
  apply ((nativeMetricDensity_time_flat5 D).mul_left S.isOpen_collarDomain5 (fun _ h=>h.1)
    (contDiffOn_const (c:=(-1:ℝ)))).congr_on S.isOpen_collarDomain5 (fun _ h=>h.1)
  intro x hx
  have hf : DifferentiableAt ℝ (nativeMetricDensity5 g) (stationaryFlow5 Ω₁ Ω₂ 0 x) := by
    rw [stationaryFlow5_zero]
    exact ((hμ.contDiffAt (S.isOpen_collarDomain5.mem_nhds hx)).differentiableAt (by simp))
  have hvel : HasDerivAt (fun t=>stationaryFlow5 Ω₁ Ω₂ t x) (stationaryGen5 Ω₁ Ω₂ x) 0 :=
    hasDerivAt_vec5_of_coords fun i=>hasDerivAt_stationaryFlow5_zero Ω₁ Ω₂ x i
  have h := hf.hasFDerivAt.comp_hasDerivAt 0 hvel
  rw [stationaryFlow5_zero] at h
  change HasDerivAt (fun t=>nativeMetricDensity5 g (stationaryFlow5 Ω₁ Ω₂ t x)) _ 0 at h
  rw [show (fun t=>nativeMetricDensity5 g (stationaryFlow5 Ω₁ Ω₂ t x))=fun _=>nativeMetricDensity5 g x from
    funext fun t=>nativeMetricDensity_stationaryFlow5 D t hx] at h
  have hz:=h.unique (hasDerivAt_const (0:ℝ) _)
  have hZ : stationaryGen5 Ω₁ Ω₂ x=basisVec5 0+nativeTorusVector5 Ω₁ Ω₂ x := by
    unfold stationaryGen5 horizonNullGen5 nativeTorusVector5
    abel
  rw [hZ] at hz
  rw [map_add] at hz
  change -1*fderiv ℝ (nativeMetricDensity5 g) x (basisVec5 0)=_
  linarith

lemma stationaryChartJac_det_timeZero5 (Ω₁ Ω₂ : ℝ) {x : Vec5} (ht : x 0=0) :
    (jacobianMat5 (stationaryChart5 Ω₁ Ω₂) x).det=1 := by
  let F:=stationaryChart5 Ω₁ Ω₂
  let J:=jacobianMat5 F x
  have hd : DifferentiableAt ℝ F x := (stationaryChart5_smooth Ω₁ Ω₂).contDiffAt.differentiableAt (by simp)
  have hJ (i j : Fin 5) : J i j=(fderiv ℝ F x (basisVec5 j)) i := by
    unfold J jacobianMat5 Coordinate.jacobian Coordinate.partialAlong
    change fderiv ℝ ((proj5CLM i : Vec5→ℝ) ∘ F) x (basisVec5 j)=_
    rw [fderiv_comp x (proj5CLM i).differentiableAt hd,ContinuousLinearMap.comp_apply,ContinuousLinearMap.fderiv]
    rfl
  have h0 (j : Fin 4) : J 0 j.succ=0 := by
    rw [hJ,stationaryChart_deriv_spatial_zero5 Ω₁ Ω₂ ht j]
    simp [basisVec5,EuclideanSpace.single]
  have h1 : J 0 0=1 := by
    rw [hJ]
    change (fderiv ℝ (stationaryChart5 Ω₁ Ω₂) x (horizonNullGen5 x)) 0=1
    rw [stationaryChart5_push_time,stationaryChart_time_zero5 Ω₁ Ω₂ ht]
    simp [stationaryGen5,horizonNullGen5,torusGen1_5,torusGen2_5,basisVec5,EuclideanSpace.single]
  have hI : J.submatrix Fin.succ Fin.succ=1 := by
    ext i j
    change J i.succ j.succ=_
    rw [hJ,stationaryChart_deriv_spatial_zero5 Ω₁ Ω₂ ht j]
    simp [basisVec5,EuclideanSpace.single,Matrix.one_apply]
  change J.det=1
  rw [ManifoldDivergence.det_blockLowerTriangular _ h0,h1,hI,Matrix.det_one,one_mul]

lemma nativeMetricDensity_stationary_timeZero5 (g : Sym2Field5) (Ω₁ Ω₂ : ℝ) {x : Vec5} (ht : x 0=0) :
    nativeMetricDensity5 (stationaryChartMetric5 Ω₁ Ω₂ g) x=nativeMetricDensity5 g x := by
  unfold nativeMetricDensity5 stationaryChartMetric5 pullbackSym2_5
  rw [ManifoldDivergence.sqrt_abs_det_congruence,stationaryChartJac_det_timeZero5 Ω₁ Ω₂ ht,abs_one,one_mul,
    stationaryChart_time_zero5 Ω₁ Ω₂ ht]

/-- The smooth density discrepancy between the exact stationary wave
and the reference logarithmic measure. All singular radial dependence
is explicitly isolated as |rho|. -/
def nativePhysicalDensityCorrection4 (S : CompactT2HorizonShell3) (g : Sym2Field5) (X : Vec4) : ℝ :=
  nativeMetricDensity5 g (embed4_5 0 X)*|(nativeRayJacobianMatrix4 S X).det|

lemma nativePhysicalDensityCorrection_identity4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} (Ω₁ Ω₂ : ℝ)
    {X : Vec4} (hx : X∈nativeSignedShell4 S) :
    nativeMetricDensity5 (stationaryChartMetric5 Ω₁ Ω₂ g) (embed4_5 0 X)/collingFactor4 S g X=
      |calR4 S g X| * nativeLogDensity4 S X*nativePhysicalDensityCorrection4 S g X := by
  rw [nativeMetricDensity_stationary_timeZero5 g Ω₁ Ω₂ (embed4_5_zero _ _)]
  unfold calR4 nativeLogDensity4 nativePhysicalDensityCorrection4
  rw [abs_div,abs_of_pos (collingFactor4_pos S g X),abs_mul]
  field_simp [abs_ne_zero.mpr hx.2,abs_ne_zero.mpr (nativeRayJacobian_det4 S hx.1).1,
    (collingFactor4_pos S g X).ne']

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
