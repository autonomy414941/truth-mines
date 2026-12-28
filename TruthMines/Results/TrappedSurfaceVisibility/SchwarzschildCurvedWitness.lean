module

public import TruthMines.Results.TrappedSurfaceVisibility.SchwarzschildExteriorFamily
public import TruthMines.Results.TrappedSurfaceVisibility.SchwarzschildTrappedSphere

/-!
# Joint curved vacuum witness

The strictly trapped sphere and the exterior strips live in the
same connected ingoing Schwarzschild spacetime. A simple future
timelike radial curve joins each point of the trapped sphere to the
global Cauchy level. The nonzero radial curvature was proved for the
same intrinsic metric and connection above.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Bundle MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
open TruthMines.Core.Geometry.Lorentzian
open CurvatureOperator

namespace TruthMines.Results.TrappedSurfaceVisibility.Schwarzschild

local notation "I₄" => 𝓘(ℝ,V₄)
local notation "I₂" => 𝓘(ℝ,V₂)

private theorem spatial_radius_sq (x : V₄) :
    ‖(WithLp.toLp 2 (fun i : Fin 3=>x i.succ) : V₃)‖^2=radiusSq x := by
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _)]
  simp [radiusSq,Real.norm_eq_abs,sq_abs]

/-- The actual punctured Cartesian spacetime is connected. -/
instance : ConnectedSpace domain := by
  letI : ConnectedSpace (Ioi (0:ℝ)) := isConnected_iff_connectedSpace.mp isConnected_Ioi
  let F : ℝ × Ioi (0:ℝ) × Sphere → domain := fun q=>sphereAt q.1 q.2.1.val q.2.1.property q.2.2
  have hc : Continuous F := by
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    change Continuous (fun q : ℝ × Ioi (0:ℝ) × Sphere=>
      eventsRaw q.1 q.2.1.val q.2.2)
    unfold eventsRaw
    exact continuous_fst.smul continuous_const |>.add
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).smul
        (spatialInsert.continuous.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))
  have hs : Function.Surjective F := by
    intro x
    let r := radius x.val
    let z : V₃ := WithLp.toLp 2 (fun i : Fin 3=>x.val i.succ)
    have hr : 0<r := radius_pos x.property
    have hz : ‖z‖=r := by
      have h := spatial_radius_sq x.val
      rw [← radius_sq] at h
      exact (sq_eq_sq₀ (norm_nonneg _) hr.le).mp h
    let y : Sphere := ⟨r⁻¹ • z,by
      rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),hz,inv_mul_cancel₀ hr.ne']⟩
    refine ⟨(x.val 0,⟨r,hr⟩,y),?_⟩
    apply Subtype.ext
    change eventsRaw (x.val 0) r y=x.val
    ext i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp
    · rw [eventsRaw_sp]
      change r*(r⁻¹*x.val j.succ)=_
      rw [← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]
  exact hs.connectedSpace hc

instance : SigmaCompactSpace domain := by
  letI : LocallyCompactSpace domain := domain.isOpen.locallyCompactSpace
  exact sigmaCompactSpace_of_locallyCompact_secondCountable

/-- Genuine strictly trapped sphere, with the full two-dimensional
surface type. -/
def trappedSphere : WeaklyFutureTrappedSurface metric orientation connection Sphere where
  ι := sphereAt 1 (1/2) (by norm_num)
  smooth_ι := sphereAt_smooth 1 (1/2) (by norm_num)
  injective_ι := sphereAt_injective 1 (1/2) (by norm_num)
  spacelike := sphereAt_spacelike 1 (1/2) (by norm_num)
  nonpos_expansion := fun y ν hn γ₁ γ₂ hγ => (source_expansion_strict y ν hn γ₁ γ₂ hγ).le

theorem trappedSphere_strict : trappedSphere.IsStrictlyFutureTrapped :=
  source_expansion_strict

theorem trappedSphere_area_pos : 0 < inducedAreaMeasure metric trappedSphere.ι univ :=
  inducedAreaMeasure_univ_pos metric trappedSphere.ι trappedSphere.smooth_ι trappedSphere.spacelike

/-- Extend the radial time path outside the finite parameter interval
without leaving the manifold. The special branch is never used on a
neighborhood of [0,1]. -/
def sourceCurve (y : Sphere) (s : ℝ) : domain :=
  if h : 0<1-s/2 then sphereAt s (1-s/2) h y else sphereAt 0 1 (by norm_num) y

theorem sourceCurve_eq (y : Sphere) (s : ℝ) (h : 0<1-s/2) :
    sourceCurve y s=sphereAt s (1-s/2) h y := by simp [sourceCurve,h]

private theorem sourceCurve_raw_contDiff (y : Sphere) :
    ContDiff ℝ ∞ (fun s=>eventsRaw s (1-s/2) y) := by
  unfold eventsRaw
  exact (contDiff_id.smul contDiff_const).add ((contDiff_const.sub (contDiff_id.div_const 2)).smul contDiff_const)

theorem sourceCurve_smooth (y : Sphere) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    ContMDiffAt 𝓘(ℝ,ℝ) I₄ ∞ (sourceCurve y) s := by
  have h : 0<1-s/2 := by linarith [hs.2]
  apply TruthMines.Results.StationaryKillingPrehorizonExclusion.openSpacetime4_lift_smooth
  apply (sourceCurve_raw_contDiff y).contDiffAt.congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_const (continuous_const.sub (continuous_id.div_const 2))).mem_nhds h] with q hq
  rw [sourceCurve_eq y q hq]
  rfl

def sourceCurveVelocity (y : Sphere) : V₄ :=
    EuclideanSpace.single 0 1-(1/2:ℝ) • spatialInsert y.val

theorem sourceCurve_velocity (y : Sphere) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    curveVelocity (I:=I₄) (sourceCurve y) s=sourceCurveVelocity y := by
  have h : 0<1-s/2 := by linarith [hs.2]
  have hD : HasDerivAt (fun s=>eventsRaw s (1-s/2) y) (sourceCurveVelocity y) s := by
    have h₀ := (hasDerivAt_id s).smul_const (EuclideanSpace.single (0:Fin 4) (1:ℝ))
    have h₁ := ((hasDerivAt_const s (1:ℝ)).sub ((hasDerivAt_id s).div_const 2)).smul_const (spatialInsert y.val)
    convert h₀.add h₁ using 1
    · rfl
    · simp [sourceCurveVelocity,sub_eq_add_neg]
  have hloc : (fun s=>(sourceCurve y s).val)=ᶠ[𝓝 s] (fun s=>eventsRaw s (1-s/2) y) := by
    filter_upwards [(isOpen_lt continuous_const (continuous_const.sub (continuous_id.div_const 2))).mem_nhds h] with q hq
    rw [sourceCurve_eq y q hq]
    rfl
  rw [TruthMines.Results.StationaryKillingPrehorizonExclusion.openSpacetime4_curveVelocity_eq_deriv
    domain (sourceCurve_smooth y s hs),(hD.congr_of_eventuallyEq hloc).deriv]

theorem sourceCurve_timelike (y : Sphere) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    metric.form (sourceCurve y s) (sourceCurveVelocity y) (sourceCurveVelocity y)<0 := by
  have hr : 0<1-s/2 := by linarith [hs.2]
  rw [sourceCurve_eq y s hr,metric_eval,metricForm_eval]
  have ht : sourceCurveVelocity y 0=1 := by simp [sourceCurveVelocity,spatialInsert_zero]
  have hsp (i : Fin 3) : sourceCurveVelocity y i.succ= -(1/2:ℝ)*y.val i := by
    simp [sourceCurveVelocity,spatialInsert_succ]
  have hR : radialCovector (sphereAt s (1-s/2) hr y).val (sourceCurveVelocity y)= -(1/2:ℝ) := by
    rw [radialCovector_apply]
    simp only [radial_point_dir,hsp]
    calc
      (∑ i : Fin 3,y.val i*(-(1/2:ℝ)*y.val i))= -(1/2:ℝ)*∑ i : Fin 3,(y.val i)^2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _=_ := by rw [sphere_sq,mul_one]
  have hW : (∑ i : Fin 3,sourceCurveVelocity y i.succ*sourceCurveVelocity y i.succ)=1/4 := by
    simp only [hsp]
    calc
      (∑ i : Fin 3, (-(1/2:ℝ)*y.val i)*(-(1/2:ℝ)*y.val i)) = (1/4:ℝ)*∑ i : Fin 3,(y.val i)^2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _=_ := by rw [sphere_sq,mul_one]
  rw [ht,hW,hR,show radius (sphereAt s (1-s/2) hr y).val=1-s/2 from radial_point_radius s (1-s/2) y hr]
  have hInv : (1-s/2)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div]
    exact (div_le_iff₀ hr).2 (by linarith [hs.2])
  nlinarith

theorem trappedSphere_future_of_cauchy : range trappedSphere.ι ⊆ orientation.chronologicalFuture cauchySection := by
  rintro q ⟨y,rfl⟩
  let start := sphereAt 0 1 (by norm_num) y
  have hstart : start∈cauchySection := by
    change sectionTime (eventsRaw 0 1 y)=0
    rw [sectionTime,eventsRaw_t,radial_point_radius 0 1 y (by norm_num),Real.log_one]
    norm_num
  refine ⟨start,hstart,?_⟩
  let c : SmoothCurvePiece I₄ start (trappedSphere.ι y) :=
    { start:=0,finish:=1,ordered:=by norm_num,curve:=sourceCurve y,
      start_eq:=by rw [sourceCurve_eq y 0 (by norm_num)]; norm_num [start]
      finish_eq:=by rw [sourceCurve_eq y 1 (by norm_num)]; norm_num [trappedSphere],
      smooth:=sourceCurve_smooth y }
  apply Relation.TransGen.single
  refine ⟨c,?_⟩
  refine ⟨fun s hs=>(sourceCurve_smooth y s hs).contMDiffWithinAt,?_⟩
  intro s hs
  change metric.form (sourceCurve y s) (curveVelocity (I:=I₄) (sourceCurve y) s)
    (curveVelocity (I:=I₄) (sourceCurve y) s)<0 ∧ _
  rw [sourceCurve_velocity y s hs]
  have htim := sourceCurve_timelike y s hs
  refine ⟨htim,?_⟩
  have hc := (futureCausal_nonzero_iff (sourceCurve y s) (sourceCurveVelocity y)).2
    ⟨by rw [← metric_eval]; exact htim.le,by simp [sourceCurveVelocity,spatialInsert_zero]⟩
  have hT := orientation.timelike (sourceCurve y s)
  exact metric.pair_neg_of_future hT hT hT hc.1 hc.2

/-- The unchanged curved-vacuum existence clause of the main claim. -/
theorem curved_witness :
  (∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : ConnectedSpace M)
      (_ : SecondCountableTopology M) (_ : SigmaCompactSpace M)
      (_ : MeasurableSpace M) (_ : BorelSpace M) (_ : ChartedSpace V₄ M) (_ : IsManifold I₄ ∞ M)
      (g : LorentzianMetric I₄ M) (T : TimeOrientation g)
      (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
      (_ : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
      (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U)
      (A_cauchy : Set M)
      (B₀ : Type) (_ : TopologicalSpace B₀) (_ : T2Space B₀) (_ : CompactSpace B₀)
      (_ : ConnectedSpace B₀) (_ : SecondCountableTopology B₀) (_ : SigmaCompactSpace B₀)
      (_ : MeasurableSpace B₀) (_ : BorelSpace B₀) (_ : ChartedSpace V₂ B₀) (_ : IsManifold I₂ ∞ B₀)
      (F : CauchyExteriorStripFamily g T D A_cauchy B₀)
      (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : CompactSpace S)
      (_ : ConnectedSpace S) (_ : Nonempty S) (_ : SecondCountableTopology S)
      (_ : SigmaCompactSpace S) (_ : MeasurableSpace S) (_ : BorelSpace S)
      (_ : ChartedSpace V₂ S) (_ : IsManifold I₂ ∞ S)
      (W : WeaklyFutureTrappedSurface g T D S),
      IsGloballyHyperbolic T ∧
      g.IsVacuum ∧
      CauchySplitting.Achronal T A_cauchy ∧
      T.IsCauchyOn A_cauchy Set.univ ∧
      Tendsto F.u_minus atTop atBot ∧
      Tendsto F.u_plus atTop atTop ∧
      Set.range W.ι ⊆ T.chronologicalFuture A_cauchy ∧
      W.IsStrictlyFutureTrapped ∧
      0 < inducedAreaMeasure g W.ι Set.univ ∧
      (∀ x : S, curvatureTensor D hs ht (W.ι x) ≠ 0)) := by
  refine ⟨domain,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,metric,orientation,connection,
    connection_compatible,connection_torsion,connection_smooth,cauchySection,Sphere,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,exteriorFamily,Sphere,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,trappedSphere,
    globallyHyperbolic,isVacuum,cauchySection_achronal,cauchySection_isCauchy,
    stripLower_tendsto,stripUpper_tendsto,trappedSphere_future_of_cauchy,trappedSphere_strict,
    trappedSphere_area_pos,fun _=>curvature_nonzero _⟩

end TruthMines.Results.TrappedSurfaceVisibility.Schwarzschild
