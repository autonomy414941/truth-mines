module

public import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.Rescaling

/-! # The exponential map on its full maximal domain

The domain is exactly the set of genuine initial tangent vectors
whose maximal geodesic is defined at time one. The map is jointly
smooth in initial point and tangent vector; the exact rescaling law
characterizes its star-shaped fibers and recovers every maximal
geodesic. The previously constructed local normal exponential is
identified with this single global partial map.
-/

@[expose] public noncomputable section
open Set Filter Bundle Metric
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
open GeodesicExponential
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,E × E)
local notation "TM" => TangentBundle 𝓘(ℝ,E) M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2
variable (D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _))
variable (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)

/-- The maximal native domain of the geometric exponential map. -/
def exponentialDomain : Set TM :=
  {u | 1 ∈ geodesicTimeDomain D hreg u}

/-- The canonical exponential on its maximal domain, evaluated by
following the actual geodesic flow for affine time one. -/
def exponential (u : TM) : M :=
  maximalGeodesic D hreg u 1

/-- The exact domain criterion uses actual affine geodesics on
open intervals containing the whole unit time segment. -/
theorem exponentialDomain_iff (u : TM) :
    u ∈ exponentialDomain D hreg ↔
      ∃ (J : Set ℝ) (γ : ℝ → M), IsOpen J ∧ J.OrdConnected ∧
        (Icc (0:ℝ) 1 ⊆ J) ∧ IsGeodesicOn D γ J ∧ tangentLift (E := E) γ 0 = u := by
  constructor
  · intro h
    have hz := geodesicTimeDomain_zero D hreg u
    exact ⟨_,_,geodesicTimeDomain_open D hreg u,geodesicTimeDomain_interval D hreg u,
      (geodesicTimeDomain_interval D hreg u).out hz h,
      (maximalGeodesic_spec D hreg u).1,maximalGeodesic_initial D hreg u⟩
  · rintro ⟨J,γ,oJ,ord,inc,geo,init⟩
    exact (maximalGeodesic_maximal D hreg u oJ ord (inc (by simp)) geo init).1 (inc (by simp))

theorem exponentialDomain_open : IsOpen (exponentialDomain D hreg) :=
  (maximalGeodesicFlow D hreg).open_slice 1

theorem exponential_zero_mem (p : M) :
    TotalSpace.mk' E p (0 : TangentSpace I₀ p) ∈ exponentialDomain D hreg :=
  (zero_phase_fixed D hreg p 1).1

theorem exponentialDomain_scale_iff (u : TM) (a : ℝ) :
    scaleVector a u ∈ exponentialDomain D hreg ↔ a ∈ geodesicTimeDomain D hreg u := by
  change 1 ∈ geodesicTimeDomain D hreg (scaleVector a u) ↔ _
  simpa only [mul_one] using (rescale_domain D hreg a u 1).1

/-- Every radial fiber slice of the true maximal exponential domain
is star-shaped about its zero vector. -/
theorem exponentialDomain_star (u : TM) (hu : u ∈ exponentialDomain D hreg)
    {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    scaleVector a u ∈ exponentialDomain D hreg :=
  (exponentialDomain_scale_iff D hreg u a).2
    ((geodesicTimeDomain_interval D hreg u).out (geodesicTimeDomain_zero D hreg u) hu ha)

/-- The global partial exponential recovers the actual geodesic
at every admissible affine time. Its domain agrees with the whole
maximal geodesic domain, not only with shortened geodesic segments. -/
theorem exponential_radial (u : TM) {t : ℝ} (ht : t ∈ geodesicTimeDomain D hreg u) :
    scaleVector t u ∈ exponentialDomain D hreg ∧
      exponential D hreg (scaleVector t u) = maximalGeodesic D hreg u t := by
  refine ⟨(exponentialDomain_scale_iff D hreg u t).2 ht,?_⟩
  simpa only [exponential,mul_one] using maximalGeodesic_rescale D hreg t u
    (t := 1) (show t*1 ∈ geodesicTimeDomain D hreg u by simpa using ht)

theorem exponential_smooth :
    ContMDiffOn I₁ I₀ ∞ (exponential D hreg) (exponentialDomain D hreg) :=
  tangent_proj_smooth.comp_contMDiffOn ((maximalGeodesicFlow D hreg).smooth_slice 1)

/-- The original local normal exponential is the restriction of the
single canonical exponential to its ball at each point. In
particular its local smooth inverse and identity differential are
not independent, unrelated constructions. -/
theorem exponential_local_normal (p : M) :
    ∃ (e : OpenPartialHomeomorph E M) (r : ℝ),
      0 < r ∧ e.source = ball 0 r ∧ e 0 = p ∧
      ContMDiffOn I₀ I₀ ∞ (e : E → M) e.source ∧
      ContMDiffOn I₀ I₀ ∞ (e.symm : M → E) e.target ∧
      mfderiv I₀ I₀ (e : E → M) 0 = ContinuousLinearMap.id ℝ E ∧
      ∀ v ∈ e.source, TotalSpace.mk' E p v ∈ exponentialDomain D hreg ∧
        exponential D hreg (TotalSpace.mk' E p v) = e v := by
  obtain ⟨e,r,rp,src,e0,sm,smi,d,realize⟩ := geodesic_exp_radial_ball D hreg p
  refine ⟨e,r,rp,src,e0,sm,smi,d,?_⟩
  intro v hv
  obtain ⟨γ,geo,base,vel,endp,_⟩ := realize v hv
  have init : tangentLift (E := E) γ 0 = TotalSpace.mk' E p v :=
    TotalSpace.ext base (heq_of_eq vel)
  have ext := maximalGeodesic_maximal D hreg (TotalSpace.mk' E p v) isOpen_Ioo
    ordConnected_Ioo (by norm_num : (0:ℝ) ∈ Ioo (-2:ℝ) 2) geo init
  have h1 : (1:ℝ) ∈ Ioo (-2:ℝ) 2 := by norm_num
  exact ⟨ext.1 h1,(ext.2 h1).trans endp⟩

/-- The canonical exponential fixes the base event at the zero vector
and has identity fiber differential there. -/
theorem exponential_zero_and_derivative (p : M) :
    exponential D hreg (TotalSpace.mk' E p (0 : TangentSpace I₀ p)) = p ∧
      mfderiv I₀ I₀ (fun v : E => exponential D hreg (TotalSpace.mk' E p v)) 0 =
        ContinuousLinearMap.id ℝ E := by
  obtain ⟨e,r,rp,src,e0,_,_,hd,agree⟩ := exponential_local_normal D hreg p
  have hz : (0:E) ∈ e.source := by rw [src]; exact mem_ball_self rp
  refine ⟨(agree 0 hz).2.trans e0,?_⟩
  have eq : (fun v : E => exponential D hreg (TotalSpace.mk' E p v)) =ᶠ[𝓝 (0:E)] e := by
    filter_upwards [e.open_source.mem_nhds hz] with v hv
    exact (agree v hv).2
  rw [eq.mfderiv_eq (I := I₀) (I' := I₀),hd]
  ext v
  rfl

/-- Geodesic completeness is equivalent to the exponential being
defined on the entire actual tangent bundle. This follows from
the full rescaling law, including arbitrary negative affine times. -/
theorem geodesicComplete_iff_exponential_total :
    (∀ u : TM, geodesicTimeDomain D hreg u = univ) ↔ exponentialDomain D hreg = univ := by
  constructor
  · intro h
    ext u
    simp [exponentialDomain,h u]
  · intro h u
    apply eq_univ_of_forall
    intro t
    have hm : scaleVector t u ∈ exponentialDomain D hreg := by rw [h]; trivial
    exact (exponentialDomain_scale_iff D hreg u t).1 hm

end TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
