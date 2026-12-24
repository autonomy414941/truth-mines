module

public import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.Projection

/-! # The canonical maximal affine geodesic flow

Apply the existing fundamental theorem on intrinsic smooth manifold
flows to the actual smooth geodesic vector field on the actual tangent
bundle. The intervals of the base geodesics are the actual maximal
time intervals, not fixed or uniformly truncated intervals.
-/

@[expose] public noncomputable section
open Set Filter Bundle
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

include hreg

/-- The actual jointly smooth maximal phase flow, with the exact
partial flow law and maximality inherited from native manifold
flows. -/
def maximalGeodesicFlow : ManifoldFlow.NativeMaximalFlow (nativeSpray D) :=
  ManifoldFlow.fundamental_theorem_on_flows (nativeSpray_smooth D hreg)

/-- The genuine maximal domain for the prescribed initial vector. -/
def geodesicTimeDomain (u : TM) : Set ℝ :=
  {t | (t,u) ∈ (maximalGeodesicFlow D hreg).domain}

/-- The base geodesic. Its values outside geodesicTimeDomain carry
no mathematical meaning. -/
def maximalGeodesic (u : TM) (t : ℝ) : M :=
  ((maximalGeodesicFlow D hreg).flow t u).1

theorem geodesicTimeDomain_open (u : TM) : IsOpen (geodesicTimeDomain D hreg u) :=
  (maximalGeodesicFlow D hreg).open_domain.preimage (continuous_id.prodMk continuous_const)

theorem geodesicTimeDomain_interval (u : TM) : (geodesicTimeDomain D hreg u).OrdConnected :=
  (maximalGeodesicFlow D hreg).interval u

theorem geodesicTimeDomain_zero (u : TM) : 0 ∈ geodesicTimeDomain D hreg u :=
  (maximalGeodesicFlow D hreg).zero_mem u

/-- The true maximal native geodesic has exactly the maximal phase
flow as its actual tangent lift. -/
theorem maximalGeodesic_spec (u : TM) :
    IsGeodesicOn D (maximalGeodesic D hreg u) (geodesicTimeDomain D hreg u) ∧
    EqOn (tangentLift (E := E) (maximalGeodesic D hreg u))
      (fun t => (maximalGeodesicFlow D hreg).flow t u) (geodesicTimeDomain D hreg u) :=
  integral_projection D hreg ((maximalGeodesicFlow D hreg).integral u)
    (geodesicTimeDomain_open D hreg u)
    ((maximalGeodesicFlow D hreg).trajectory_smooth u)

/-- Both initial event and initial velocity are recovered together
in the genuine tangent bundle. -/
theorem maximalGeodesic_initial (u : TM) :
    tangentLift (E := E) (maximalGeodesic D hreg u) 0 = u := by
  exact ((maximalGeodesic_spec D hreg u).2 (geodesicTimeDomain_zero D hreg u)).trans
    ((maximalGeodesicFlow D hreg).initial u)

/-- Any actual affine geodesic through the same initial tangent
vector on any open interval containing zero is a restriction of
the constructed maximal geodesic. -/
theorem maximalGeodesic_maximal (u : TM) {J : Set ℝ} {γ : ℝ → M}
    (oJ : IsOpen J) (ord : J.OrdConnected) (hz : 0 ∈ J)
    (geo : IsGeodesicOn D γ J) (init : tangentLift (E := E) γ 0 = u) :
    J ⊆ geodesicTimeDomain D hreg u ∧ EqOn (maximalGeodesic D hreg u) γ J := by
  obtain ⟨dom,val⟩ := (maximalGeodesicFlow D hreg).maximal oJ ord hz init
    (tangentLift_integral D geo oJ)
  refine ⟨dom,?_⟩
  intro t ht
  exact congrArg (fun w : TM => w.1) (val ht)

/-- Any native integral curve of the spray on an open interval
containing zero is smooth there and is the actual tangent lift
of its genuine affine geodesic projection. -/
theorem integral_projection_open_interval {J : Set ℝ} {α : ℝ → TM}
    (oJ : IsOpen J) (ord : J.OrdConnected) (hz : 0 ∈ J)
    (integ : IsMIntegralCurveOn (I := I₁) α (nativeSpray D) J) :
    IsGeodesicOn D (fun t => (α t).1) J ∧
      EqOn (tangentLift (E := E) (fun t => (α t).1)) α J := by
  obtain ⟨dom,e⟩ := (maximalGeodesicFlow D hreg).maximal oJ ord hz rfl integ
  have sm : ContMDiffOn 𝓘(ℝ,ℝ) I₁ ∞ α J :=
    ((maximalGeodesicFlow D hreg).trajectory_smooth (α 0)).mono dom |>.congr
      (fun t ht => (e ht).symm)
  exact integral_projection D hreg integ oJ sm

omit [T2Space M] in
/-- Uniqueness of the geodesic vector field from its actual
geodesic tangent-lift correspondence, at every tangent vector. -/
theorem nativeSpray_unique (X : (u : TM) → TangentSpace I₁ u)
    (hx : ∀ (γ : ℝ → M) (J : Set ℝ), IsOpen J → IsGeodesicOn D γ J →
      IsMIntegralCurveOn (I := I₁) (tangentLift (E := E) γ) X J) :
    X = nativeSpray D := by
  funext u
  obtain ⟨r,rp,γ,geo,init⟩ := exists_initial_geodesic D hreg u
  have hz : (0:ℝ) ∈ Ioo (-r) r := ⟨by linarith,rp⟩
  have hd := (hx γ (Ioo (-r) r) isOpen_Ioo geo 0 hz).hasMFDerivAt
    (isOpen_Ioo.mem_nhds hz)
  have eq : (curveVelocity (I := I₁) (tangentLift (E := E) γ) 0 : E × E) = X (tangentLift (E := E) γ 0) := by
    change mfderiv 𝓘(ℝ,ℝ) I₁ (tangentLift (E := E) γ) 0 (1:ℝ) = X (tangentLift (E := E) γ 0)
    rw [hd.mfderiv]
    change (1:ℝ) • X (tangentLift (E := E) γ 0) = _
    rw [one_smul]
  rw [tangentLift_velocity D geo isOpen_Ioo hz,init] at eq
  exact eq.symm

/-- Existence and uniqueness of maximal affine geodesics for all
initial tangent vectors (Burtscher, Corollary 4.7; Meinrenken,
Theorem 16.5). The extension assertion includes the genuine
maximal domain and exact agreement on all restrictions. -/
theorem exists_unique_maximal_geodesic (u : TM) :
    ∃ (J : Set ℝ) (γ : ℝ → M),
      IsOpen J ∧ J.OrdConnected ∧ 0 ∈ J ∧ IsGeodesicOn D γ J ∧
      tangentLift (E := E) γ 0 = u ∧
      ∀ (K : Set ℝ) (η : ℝ → M), IsOpen K → K.OrdConnected → 0 ∈ K →
        IsGeodesicOn D η K → tangentLift (E := E) η 0 = u →
          K ⊆ J ∧ EqOn γ η K := by
  exact ⟨_,_,geodesicTimeDomain_open D hreg u,geodesicTimeDomain_interval D hreg u,
    geodesicTimeDomain_zero D hreg u,(maximalGeodesic_spec D hreg u).1,
    maximalGeodesic_initial D hreg u,
    fun _ _ => maximalGeodesic_maximal D hreg u⟩

end TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
