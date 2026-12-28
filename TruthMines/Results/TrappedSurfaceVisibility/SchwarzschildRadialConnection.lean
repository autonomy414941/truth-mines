module

public import TruthMines.Results.TrappedSurfaceVisibility.SchwarzschildAngularConnection

/-!
# Radial affine null field and nonzero Schwarzschild curvature

For the smooth incoming null field K=∂t−∂r and stationary field T=∂t,
the actual Levi-Civita connection satisfies
  ∇_K K=0,    ∇_T K=∇_K T=−K/(2r²).
Consequently the true Riemann tensor R(K,T)K=−K/r³ is nonzero everywhere
on the punctured ingoing manifold, including the trapped sphere.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Bundle
open scoped Topology Manifold ContDiff
open TruthMines.Core.Geometry.Lorentzian
open GeodesicExponential

namespace TruthMines.Results.TrappedSurfaceVisibility.Schwarzschild

local notation "I₄" => 𝓘(ℝ,V₄)
local notation "axis" => TruthMines.Results.StationaryKillingPrehorizonExclusion.vec4CoordCLM

def Tvec : V₄ := EuclideanSpace.single 0 1

def Kraw (x : V₄) : V₄ := WithLp.toLp 2 (Fin.cases 1 (fun i : Fin 3=>-radialDir x i))

@[simp] theorem Tvec_t : Tvec 0=1 := by simp [Tvec,PiLp.single_apply]
@[simp] theorem Tvec_sp (i : Fin 3) : Tvec i.succ=0 := by simp [Tvec,PiLp.single_apply]
@[simp] theorem Kraw_t (x : V₄) : Kraw x 0=1 := rfl
@[simp] theorem Kraw_sp (x : V₄) (i : Fin 3) : Kraw x i.succ= -radialDir x i := rfl

theorem radialCovector_T (x : V₄) : radialCovector x Tvec=0 := by simp [radialCovector_apply]
theorem radialCovector_K {x : V₄} (hx : x ∈ domain) : radialCovector x (Kraw x)= -1 := by
  rw [radialCovector_apply]
  simp only [Kraw_sp,mul_neg,← pow_two,Finset.sum_neg_distrib,radialDir_sq_sum hx]

theorem spatialDot_K (x v : V₄) : spatialDot (Kraw x) v= -radialCovector x v := by
  rw [spatialDot,radialCovector_apply,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp

theorem spatialDot_T (v : V₄) : spatialDot Tvec v=0 := by simp [spatialDot]

theorem metricForm_K (x : V₄) (hx : x∈domain) (v : V₄) :
    metricForm x (Kraw x) v = -(v 0+radialCovector x v) := by
  rw [metricForm_eval,← spatialDot,spatialDot_K,radialCovector_K hx,Kraw_t]
  ring

theorem Kraw_smooth {x : V₄} (hx : x∈domain) : ContDiffAt ℝ ∞ Kraw x := by
  unfold Kraw
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4=>ℝ)).symm.contDiff.comp_contDiffAt
  apply contDiffAt_pi.2
  intro i
  refine Fin.cases ?_ (fun j=>?_) i
  · exact contDiffAt_const
  · unfold radialDir
    exact (((axis j.succ).contDiff.contDiffAt).div (radius_smooth hx) (radius_pos hx).ne').neg

theorem radialDir_line_hasDeriv {x : V₄} (hx : x∈domain) (v : V₄) (i : Fin 3) :
    HasDerivAt (fun s : ℝ=>radialDir (x+s • v) i)
      ((v i.succ-radialCovector x v*radialDir x i)/radius x) 0 := by
  let w : V₄ := EuclideanSpace.single i.succ 1
  have hcov (z : V₄) : radialCovector z w=radialDir z i := by
    rw [radialCovector_apply]
    simp [w,PiLp.single_apply]
  have hdot : spatialDot v w=v i.succ := by simp [spatialDot,w,PiLp.single_apply]
  have h := radialCovector_line_deriv hx v w
  simpa only [hcov,hdot] using h

theorem Kraw_derivative {x : V₄} (hx : x∈domain) (v : V₄) :
    fderiv ℝ Kraw x v =
      WithLp.toLp 2 (Fin.cases 0 fun i : Fin 3=>
        -(v i.succ-radialCovector x v*radialDir x i)/radius x) := by
  have hl : HasDerivAt (fun s : ℝ=>x+s • v) v 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have hd : HasFDerivAt Kraw (fderiv ℝ Kraw x) (x+(0:ℝ) • v) := by
    simpa only [zero_smul,add_zero] using ((Kraw_smooth hx).differentiableAt (by simp)).hasFDerivAt
  have h := hd.comp_hasDerivAt 0 hl
  ext i
  refine Fin.cases ?_ (fun j=>?_) i
  · have he := (axis 0).hasFDerivAt.comp_hasDerivAt (0:ℝ) h
    change HasDerivAt (fun _ : ℝ=> (1:ℝ)) (fderiv ℝ Kraw x v 0) 0 at he
    exact he.unique (hasDerivAt_const 0 1)
  · have he := (axis j.succ).hasFDerivAt.comp_hasDerivAt (0:ℝ) h
    change HasDerivAt (fun s : ℝ=> -radialDir (x+s • v) j) (fderiv ℝ Kraw x v j.succ) 0 at he
    have ht := he.unique (radialDir_line_hasDeriv hx v j).neg
    rw [ht]
    change -((v j.succ-radialCovector x v*radialDir x j)/radius x)=-(v j.succ-radialCovector x v*radialDir x j)/radius x
    ring

theorem Kraw_derivative_K {x : V₄} (hx : x∈domain) : fderiv ℝ Kraw x (Kraw x)=0 := by
  rw [Kraw_derivative hx,radialCovector_K hx]
  ext i
  refine Fin.cases ?_ (fun j=>?_) i
  · rfl
  · change -(Kraw x j.succ-(-1)*radialDir x j)/radius x=0
    simp

theorem Kraw_derivative_T {x : V₄} (hx : x∈domain) : fderiv ℝ Kraw x Tvec=0 := by
  rw [Kraw_derivative hx,radialCovector_T]
  ext i
  refine Fin.cases ?_ (fun j=>?_) i
  · rfl
  · change -(Tvec j.succ-0*radialDir x j)/radius x=0
    simp

/-- Cartesian Christoffel term with two identical incoming directions. -/
theorem chart_radial_KK (p : domain) :
    connection (AtlasChart.field (chartAt V₄ p) (Kraw p.val)) p (Kraw p.val)=0 := by
  let k := Kraw p.val
  let e := chartAt V₄ p
  have hp : p∈e.source := mem_chart_source _ _
  have hk : k 0+radialCovector p.val k=0 := by simp [k,radialCovector_K p.property]
  have hs : spatialDot k k-radialCovector p.val k*radialCovector p.val k=0 := by
    rw [show k=Kraw p.val from rfl,spatialDot_K,radialCovector_K p.property]
    norm_num
  apply metric.toPseudoRiemannianMetric.nondegenerate p
  ext v
  have h := AtlasChart.koszul e (IsManifold.chart_mem_maximalAtlas p) metric.toPseudoRiemannianMetric
    connection connection_compatible connection_torsion hp k k v
  rw [coordinate_metric_rate,coordinate_metric_rate,coordinate_metric_rate] at h
  rw [metricForm_full_rate p.property,metricForm_full_rate p.property,metricForm_full_rate p.property] at h
  have hcross : spatialDot v k-radialCovector p.val v*radialCovector p.val k=0 := by
    rw [spatialDot_comm v k,show k=Kraw p.val from rfl,spatialDot_K,radialCovector_K p.property]
    ring
  rw [hk,hs,hcross] at h
  rw [coordinate_field p p k,coordinate_field p p v] at h
  change metric.form p (connection (AtlasChart.field e k) p k) v=metric.form p 0 v
  rw [map_zero,zero_apply]
  simp only [mul_zero,zero_mul,zero_div,add_zero,sub_zero] at h
  linarith

/-- Cartesian mixed Christoffel term. -/
theorem chart_radial_KT (p : domain) :
    connection (AtlasChart.field (chartAt V₄ p) Tvec) p (Kraw p.val) =
      (-(1/(2*(radius p.val)^2)):ℝ) • Kraw p.val := by
  let k := Kraw p.val
  let e := chartAt V₄ p
  have hp : p∈e.source := mem_chart_source _ _
  apply metric.toPseudoRiemannianMetric.nondegenerate p
  ext v
  have h := AtlasChart.koszul e (IsManifold.chart_mem_maximalAtlas p) metric.toPseudoRiemannianMetric
    connection connection_compatible connection_torsion hp k Tvec v
  rw [coordinate_metric_rate,coordinate_metric_rate,coordinate_metric_rate] at h
  rw [metricForm_full_rate p.property,metricForm_full_rate p.property,metricForm_full_rate p.property] at h
  have hk : k 0+radialCovector p.val k=0 := by simp [k,radialCovector_K p.property]
  have hcross : spatialDot v k-radialCovector p.val v*radialCovector p.val k=0 := by
    rw [spatialDot_comm v k,show k=Kraw p.val from rfl,spatialDot_K,radialCovector_K p.property]
    ring
  have hcross' := hcross
  rw [spatialDot_comm v k,mul_comm] at hcross'
  have hTk : spatialDot k Tvec=0 := by rw [spatialDot_comm,spatialDot_T]
  rw [hk,hcross,hcross',hTk] at h
  simp only [radialCovector_T,spatialDot_T,Tvec_t,
    show radialCovector p.val k= -1 from radialCovector_K p.property,
    mul_zero,zero_mul,zero_div,add_zero,zero_add,sub_zero,one_mul,mul_one] at h
  rw [coordinate_field p p k,coordinate_field p p v] at h
  change metric.form p (connection (AtlasChart.field e Tvec) p k) v =
    metric.form p ((-(1/(2*(radius p.val)^2)):ℝ) • k) v
  rw [map_smul,smul_apply,smul_eq_mul]
  simp only [metric_eval]
  change metricForm p.val (connection (AtlasChart.field e Tvec) p k) v =
    -(1/(2*radius p.val^2))*metricForm p.val (Kraw p.val) v
  rw [metricForm_K _ p.property]
  rw [metric_eval] at h
  field_simp [(radius_pos p.property).ne'] at h ⊢
  nlinarith [h]

/-- Native smooth vector fields. -/
def Kfield (p : domain) : TangentSpace I₄ p := Kraw p.val
def Tfield (p : domain) : TangentSpace I₄ p := Tvec

theorem Kfield_smooth : ContMDiff I₄ (𝓘(ℝ,V₄)).tangent ∞ (fun p : domain=>TotalSpace.mk' V₄ p (Kfield p)) := by
  intro p
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨contMDiffAt_id,?_⟩
  have hh : ContMDiffAt I₄ I₄ ∞ (fun q : domain=>Kraw q.val) p :=
    (Kraw_smooth p.property).contMDiffAt.comp p
      (TruthMines.Results.StationaryKillingPrehorizonExclusion.openSpacetime4_sub_val_smooth domain p)
  apply hh.congr_of_eventuallyEq
  filter_upwards with q
  exact (TruthMines.Results.StationaryKillingPrehorizonExclusion.openSpacetime4_triv_tangent_snd domain p q (Kfield q))

theorem Tfield_smooth : ContMDiff I₄ (𝓘(ℝ,V₄)).tangent ∞ (fun p : domain=>TotalSpace.mk' V₄ p (Tfield p)) := by
  intro p
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨contMDiffAt_id,?_⟩
  exact contMDiffAt_const.congr_of_eventuallyEq (Eventually.of_forall fun q=>
    (TruthMines.Results.StationaryKillingPrehorizonExclusion.openSpacetime4_triv_tangent_snd domain p q Tvec))

/-- The coordinate formula for the derivative of the native K-field. -/
theorem cov_Kfield (p : domain) (v : TangentSpace I₄ p) :
    (show V₄ from connection Kfield p v) =
      fderiv ℝ Kraw p.val v +
        (show V₄ from connection (AtlasChart.field (chartAt V₄ p) (Kraw p.val)) p v) := by
  let e := chartAt V₄ p
  have hp : p∈e.source := mem_chart_source _ _
  have h := AtlasChart.projected_covariant_action_vec (Module.finBasis ℝ V₄) e
    (IsManifold.chart_mem_maximalAtlas p) connection hp Kfield
    (Kfield_smooth.mdifferentiableAt (by simp)) v
  have he : AtlasConnection.coordinateVelocity e Kfield = (fun q : domain=>Kraw q.val) := by
    funext q
    unfold AtlasConnection.coordinateVelocity
    rw [coordinate_chart_deriv]
    rfl
  rw [he,coordinate_chart_deriv,AtlasChart.connectionSymbol_apply _ _ (IsManifold.chart_mem_maximalAtlas p)
    connection hp,coordinate_chart_deriv,coordinate_field] at h
  have hD := mvfderiv_comp p ((Kraw_smooth p.property).contMDiffAt.mdifferentiableAt (by simp))
    ((TruthMines.Results.StationaryKillingPrehorizonExclusion.openSpacetime4_sub_val_smooth domain).mdifferentiableAt (by simp))
  change mvfderiv I₄ (Kraw ∘ (Subtype.val : domain→V₄)) p = _ at hD
  rw [coordinate_val_deriv,mvfderiv_eq_fderiv] at hD
  have hD' := congrArg (fun L : V₄→L[ℝ] V₄=>L v) hD
  change mvfderiv I₄ (fun q : domain=>Kraw q.val) p v = fderiv ℝ Kraw p.val v at hD'
  rw [hD'] at h
  exact h

theorem cov_KK (p : domain) : connection Kfield p (Kfield p)=0 := by
  have h := cov_Kfield p (Kfield p)
  change (show V₄ from connection Kfield p (Kfield p)) =
    fderiv ℝ Kraw p.val (Kraw p.val) +
      (show V₄ from connection (AtlasChart.field (chartAt V₄ p) (Kraw p.val)) p (Kraw p.val)) at h
  rw [Kraw_derivative_K p.property,chart_radial_KK p] at h
  simpa only [zero_add] using h

theorem cov_KT (p : domain) :
    connection (fun q=>Tfield q) p (Kfield p) = (-(1/(2*(radius p.val)^2)):ℝ) • Kfield p := by
  have h : (fun q : domain => Tfield q) = AtlasChart.field (chartAt V₄ p) Tvec :=
    funext fun q=>(coordinate_field p q Tvec).symm
  rw [h]
  exact chart_radial_KT p

theorem cov_TK (p : domain) :
    connection Kfield p (Tfield p) = (-(1/(2*(radius p.val)^2)):ℝ) • Kfield p := by
  have h := cov_Kfield p (Tfield p)
  change _ = fderiv ℝ Kraw p.val Tvec +
      (show V₄ from connection (AtlasChart.field (chartAt V₄ p) (Kraw p.val)) p Tvec) at h
  rw [Kraw_derivative_T p.property,zero_add] at h
  let e := chartAt V₄ p
  have hp : p∈e.source := mem_chart_source _ _
  have hs := AtlasChart.connectionSymbol_symmetric connection connection_torsion
    e (IsManifold.chart_mem_maximalAtlas p) hp (Kraw p.val) Tvec
  rw [AtlasChart.connectionSymbol_apply _ _ (IsManifold.chart_mem_maximalAtlas p) connection hp,
    AtlasChart.connectionSymbol_apply _ _ (IsManifold.chart_mem_maximalAtlas p) connection hp,
    coordinate_chart_deriv,coordinate_field,coordinate_field] at hs
  exact h.trans (hs.trans (chart_radial_KT p))

/-- Scalar mixed radial connection coefficient. -/
def radialCoeffRaw (x : V₄) : ℝ := -1/(2*(radius x)^2)
def radialCoeff (p : domain) : ℝ := radialCoeffRaw p.val

theorem radialCoeffRaw_smooth {x : V₄} (hx : x∈domain) :
    ContDiffAt ℝ ∞ radialCoeffRaw x := by
  unfold radialCoeffRaw
  exact contDiffAt_const.div (contDiffAt_const.mul ((radius_smooth hx).pow 2))
    (by positivity [radius_pos hx])

theorem radialCoeff_smooth : ContMDiff I₄ 𝓘(ℝ,ℝ) ∞ radialCoeff := by
  intro p
  exact (radialCoeffRaw_smooth p.property).contMDiffAt.comp p
    (TruthMines.Results.StationaryKillingPrehorizonExclusion.openSpacetime4_sub_val_smooth domain p)

/-- Exact directional derivative of the radial coefficient along K. -/
theorem radialCoeffRaw_rate {x : V₄} (hx : x∈domain) :
    fderiv ℝ radialCoeffRaw x (Kraw x)= -1/(radius x)^3 := by
  let k := Kraw x
  have hl : HasDerivAt (fun s : ℝ=>x+s • k) k 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const k).const_add x
  have hD₀ : HasFDerivAt radialCoeffRaw (fderiv ℝ radialCoeffRaw x) (x+(0:ℝ) • k) := by
    simpa only [zero_smul,add_zero] using ((radialCoeffRaw_smooth hx).differentiableAt (by simp)).hasFDerivAt
  have hD := hD₀.comp_hasDerivAt 0 hl
  have hr₀ : HasFDerivAt radius (radialCovector x) (x+(0:ℝ) • k) := by
    simpa only [zero_smul,add_zero] using radius_hasFDerivAt hx
  have hr := hr₀.comp_hasDerivAt 0 hl
  have h := (hasDerivAt_const (0:ℝ) (-1:ℝ)).div ((hr.pow 2).const_mul 2)
    (by simp; positivity [radius_pos hx])
  change HasDerivAt (fun s : ℝ=>radialCoeffRaw (x+s • k))
    (fderiv ℝ radialCoeffRaw x k) 0 at hD
  have he : (fun s : ℝ=>radialCoeffRaw (x+s • k)) =
      (fun s : ℝ=> -1/(2*(radius (x+s • k))^2)) := rfl
  rw [he] at hD
  have hh := hD.unique h
  simp only [Function.comp_apply,Pi.mul_apply,Pi.pow_apply,zero_smul,add_zero,k,radialCovector_K hx] at hh
  rw [hh]
  field_simp [(radius_pos hx).ne']
  ring

theorem radialCoeff_rate (p : domain) :
    mfderiv I₄ 𝓘(ℝ,ℝ) radialCoeff p (Kfield p)= -1/(radius p.val)^3 := by
  have h := mfderiv_comp p ((radialCoeffRaw_smooth p.property).contMDiffAt.mdifferentiableAt (by simp))
    ((TruthMines.Results.StationaryKillingPrehorizonExclusion.openSpacetime4_sub_val_smooth domain).mdifferentiableAt (by simp))
  change mfderiv I₄ 𝓘(ℝ,ℝ) radialCoeff p = _ at h
  rw [h,coordinate_val_deriv,mfderiv_eq_fderiv]
  exact radialCoeffRaw_rate p.property

theorem radial_fields_bracket (p : domain) :
    VectorField.mlieBracket I₄ Kfield (fun q=>Tfield q) p=0 := by
  have hK := Kfield_smooth.mdifferentiableAt (x:=p) (by simp)
  have hT := Tfield_smooth.mdifferentiableAt (x:=p) (by simp)
  have ht := connection.torsion_eq_zero_iff.mp connection_torsion hK hT
  rw [cov_KT,cov_TK,sub_self] at ht
  exact ht.symm

/-- Exact native radial curvature. In particular this is not merely a
claim about a coordinate component or a curvature scalar. -/
theorem radial_curvature (p : domain) :
    CurvatureOperator.curvatureTensor connection connection_smooth connection_torsion p
      (Kfield p) (Tfield p) (Kfield p) = (-1/(radius p.val)^3:ℝ) • Kfield p := by
  rw [CurvatureOperator.curvatureTensor_apply connection connection_smooth connection_torsion
    isOpen_univ (mem_univ p) Kfield (fun q=>Tfield q) Kfield Kfield_smooth.contMDiffOn
    Tfield_smooth.contMDiffOn Kfield_smooth.contMDiffOn]
  have h1 : CurvatureOperator.along connection (fun q=>Tfield q) Kfield =
      radialCoeff • Kfield := by
    funext q
    change connection Kfield q (Tfield q) = radialCoeffRaw q.val • Kfield q
    rw [radialCoeffRaw,neg_div]
    exact cov_TK q
  have h2 : CurvatureOperator.along connection Kfield Kfield = 0 := by
    funext q
    exact cov_KK q
  unfold CurvatureOperator.curvature
  rw [h1,h2]
  change connection (radialCoeff • Kfield) p (Kfield p) -
    connection 0 p (Tfield p) - connection Kfield p (VectorField.mlieBracket I₄ Kfield (fun q=>Tfield q) p)=_
  rw [radial_fields_bracket,map_zero,connection.isCovariantDerivativeOnUniv.zero,zero_apply,sub_zero,sub_zero,
    connection.isCovariantDerivativeOnUniv.leibniz (Kfield_smooth.mdifferentiableAt (by simp))
      (radialCoeff_smooth.mdifferentiableAt (by simp))]
  rw [add_apply,smul_apply,cov_KK,smul_zero,zero_add,ContinuousLinearMap.smulRight_apply]
  exact congrArg (fun t : ℝ=>t • Kfield p) (radialCoeff_rate p)

theorem curvature_nonzero (p : domain) :
    CurvatureOperator.curvatureTensor connection connection_smooth connection_torsion p≠0 := by
  intro h
  have h' := radial_curvature p
  rw [h,zero_apply,zero_apply,zero_apply] at h'
  have h0 := congrArg (axis 0) h'
  change 0=(-1/(radius p.val)^3) * Kraw p.val 0 at h0
  rw [Kraw_t,mul_one] at h0
  exact (div_ne_zero (by norm_num) (pow_ne_zero _ (radius_pos p.property).ne')) h0.symm

end TruthMines.Results.TrappedSurfaceVisibility.Schwarzschild
