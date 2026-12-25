module

public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.ChartConnection
public import TruthMines.Core.Geometry.Lorentzian.CauchyChart
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Chart independence of the genuine geodesic equation

The transition formula is derived from the existing actual connection on
tangent fields and the differential of the actual transition map, rather
than postulating a transformation law for unrelated coefficient arrays.
-/
@[expose] public noncomputable section
open Filter Set Bundle
open scoped ContDiff Topology Manifold
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
local notation "I₀" => 𝓘(ℝ,E)
local notation "Field" => PseudoRiemannianMetric.TangentField I₀ M
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)

theorem transition_velocity (c d : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) {p : M} (hp : p ∈ c.source)
    (v : TangentSpace I₀ p) :
    fderiv ℝ (fun y => d (c.symm y)) (c p) (mvfderiv I₀ c p v) = mvfderiv I₀ d p v := by
  rw [← AtlasChart.rate c hc hp (d : M → E),AtlasConnection.frame_velocity c hc p hp]
  rfl

/-- The full inhomogeneous Christoffel transition law of the actual
connection, with its derivative term supplied by the coordinate change. -/
theorem transition_symbol (c d : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) (hd : d ∈ IsManifold.maximalAtlas I₀ ∞ M)
    (D : Conn) {p : M} (hp : p ∈ c.source) (hq : p ∈ d.source)
    (u v : E) :
    fderiv ℝ (fun y => d (c.symm y)) (c p) (AtlasChart.connectionSymbol b c D p u v) =
      fderiv ℝ (fun y => fderiv ℝ (fun z => d (c.symm z)) y u) (c p) v +
        AtlasChart.connectionSymbol b d D p
          (fderiv ℝ (fun y => d (c.symm y)) (c p) u)
          (fderiv ℝ (fun y => d (c.symm y)) (c p) v) := by
  let Y := AtlasChart.field c u
  let X := AtlasChart.field c v
  let H := AtlasConnection.coordinateVelocity d Y
  rw [AtlasChart.connectionSymbol_apply b c hc D hp]
  rw [transition_velocity c d hc hp (D Y p (X p))]
  rw [AtlasChart.projected_covariant_action_vec b d hd D hq Y
    (AtlasChart.field_mdifferentiable c hc u hp) (X p)]
  change mvfderiv I₀ H p (AtlasChart.field c v p) +
      AtlasChart.connectionSymbol b d D p (mvfderiv I₀ d p (AtlasChart.field c u p))
        (mvfderiv I₀ d p (AtlasChart.field c v p)) = _
  rw [show mvfderiv I₀ H p (AtlasChart.field c v p) =
      fderiv ℝ (fun y => H (c.symm y)) (c p) v from AtlasChart.rate c hc hp H v,
    show mvfderiv I₀ d p (AtlasChart.field c u p) =
      fderiv ℝ (fun y => d (c.symm y)) (c p) u from AtlasChart.rate c hc hp (d : M → E) u,
    show mvfderiv I₀ d p (AtlasChart.field c v p) =
      fderiv ℝ (fun y => d (c.symm y)) (c p) v from AtlasChart.rate c hc hp (d : M → E) v]
  have e : (fun y => H (c.symm y)) =ᶠ[𝓝 (c p)] fun y =>
      fderiv ℝ (fun z => d (c.symm z)) y u := by
    filter_upwards [c.open_target.mem_nhds (c.map_source hp)] with y hy
    have h := AtlasChart.rate c hc (c.map_target hy) (d : M → E) u
    rw [c.right_inv hy] at h
    exact h
  rw [e.fderiv_eq]

/-- Coordinate velocity of a manifold curve, using its actual tangent
velocity rather than a separate Euclidean path. -/
def chartVelocity (c : OpenPartialHomeomorph M E) (γ : ℝ → M) (t : ℝ) : E :=
  mvfderiv I₀ c (γ t) (curveVelocity (I := I₀) γ t)

/-- The intrinsic geodesic condition, formulated in all smooth charts via
the actual covariant derivative of the pulled-back constant field. It
does not depend on a choice of finite basis or reference connection. -/
def IsGeodesicOn (D : Conn) (γ : ℝ → M) (J : Set ℝ) : Prop :=
  ContMDiffOn 𝓘(ℝ,ℝ) I₀ ∞ γ J ∧
  ∀ (c : OpenPartialHomeomorph M E), c ∈ IsManifold.maximalAtlas I₀ ∞ M →
    ∀ t ∈ J, γ t ∈ c.source →
      HasDerivAt (chartVelocity c γ)
        (-mvfderiv I₀ c (γ t)
          (D (AtlasChart.field c (chartVelocity c γ t)) (γ t)
            (AtlasChart.field c (chartVelocity c γ t) (γ t)))) t

/-- Components of an arbitrary native tangent field along a curve. -/
def chartField (c : OpenPartialHomeomorph M E) (γ : ℝ → M)
    (V : (t : ℝ) → TangentSpace I₀ (γ t)) (t : ℝ) : E :=
  mvfderiv I₀ c (γ t) (V t)

/-- Covariant differentiation of an arbitrary field along a curve,
in components. The transition correction is the derivative of the
genuine chart transition; this is also the geodesic rate law. -/
theorem chart_field_rate_transfer (c d : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) (hd : d ∈ IsManifold.maximalAtlas I₀ ∞ M)
    (D : Conn) (γ : ℝ → M) (V : (t : ℝ) → TangentSpace I₀ (γ t))
    (t : ℝ) (hg : ContMDiffAt 𝓘(ℝ,ℝ) I₀ ∞ γ t)
    (hp : γ t ∈ c.source) (hq : γ t ∈ d.source) (w : E)
    (hr : HasDerivAt (chartField c γ V) w t) :
    HasDerivAt (chartField d γ V)
      (fderiv ℝ (fun y => d (c.symm y)) (c (γ t))
        (w + AtlasChart.connectionSymbol b c D (γ t) (chartField c γ V t) (chartVelocity c γ t)) -
        AtlasChart.connectionSymbol b d D (γ t) (chartField d γ V t) (chartVelocity d γ t)) t := by
  let f : E → E := fun y => d (c.symm y)
  let u := chartField c γ V t
  let v := chartVelocity c γ t
  let x := c (γ t)
  let L : E → E →L[ℝ] E := fderiv ℝ f
  have ev : ∀ᶠ s : ℝ in 𝓝 t, γ s ∈ c.source :=
    hg.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hp)
  have e : (fun s => L (c (γ s)) (chartField c γ V s)) =ᶠ[𝓝 t] chartField d γ V := by
    filter_upwards [ev] with s hs
    exact transition_velocity c d hc hs (V s)
  have hu : L x u = chartField d γ V t := transition_velocity c d hc hp (V t)
  have hv : L x v = chartVelocity d γ t :=
    transition_velocity c d hc hp (curveVelocity (I := I₀) γ t)
  have hchart : HasDerivAt (fun s => c (γ s)) v t :=
    chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas hc hp) hg
  have hs : ContMDiffAt I₀ I₀ ∞ d (c.symm x) := by
    dsimp [x]; rw [c.left_inv hp]
    exact contMDiffAt_of_mem_maximalAtlas hd hq
  have hf : ContDiffAt ℝ ∞ f x :=
    (hs.comp x (contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hp))).contDiffAt
  have hL : DifferentiableAt ℝ L x := (hf.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hLc : HasDerivAt (fun s => L (c (γ s))) (fderiv ℝ L x v) t :=
    hL.hasFDerivAt.comp_hasDerivAt t hchart
  have h := hLc.clm_apply hr
  have hEval' : fderiv ℝ (fun y => L y u) x v = fderiv ℝ L x v u := by
    have he := hL.hasFDerivAt.clm_apply (hasFDerivAt_const x (c := u))
    rw [he.fderiv]
    simp
  have law := transition_symbol b c d hc hd D hp hq u v
  change L x (AtlasChart.connectionSymbol b c D (γ t) u v) =
    fderiv ℝ (fun y => L y u) x v + AtlasChart.connectionSymbol b d D (γ t) (L x u) (L x v) at law
  rw [hEval',hu,hv] at law
  have heq : fderiv ℝ L x v u + L x w =
      L x (w + AtlasChart.connectionSymbol b c D (γ t) u v) -
        AtlasChart.connectionSymbol b d D (γ t) (chartField d γ V t) (chartVelocity d γ t) := by
    rw [map_add,law]
    abel
  rw [heq] at h
  exact h.congr_of_eventuallyEq e.symm

/-- The coordinate geodesic rate is independent of the chosen chart. -/
theorem chart_rate_transfer (c d : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) (hd : d ∈ IsManifold.maximalAtlas I₀ ∞ M)
    (D : Conn) (γ : ℝ → M) (t : ℝ) (hg : ContMDiffAt 𝓘(ℝ,ℝ) I₀ ∞ γ t)
    (hp : γ t ∈ c.source) (hq : γ t ∈ d.source)
    (hgeo : HasDerivAt (chartVelocity c γ)
      (-AtlasChart.connectionSymbol b c D (γ t) (chartVelocity c γ t) (chartVelocity c γ t)) t) :
    HasDerivAt (chartVelocity d γ)
      (-AtlasChart.connectionSymbol b d D (γ t) (chartVelocity d γ t) (chartVelocity d γ t)) t := by
  have h := chart_field_rate_transfer b c d hc hd D γ (curveVelocity (I := I₀) γ)
    t hg hp hq _ hgeo
  change HasDerivAt (chartVelocity d γ)
    (fderiv ℝ (fun y => d (c.symm y)) (c (γ t)) (-AtlasChart.connectionSymbol b c D (γ t) (chartVelocity c γ t) (chartVelocity c γ t) +
      AtlasChart.connectionSymbol b c D (γ t) (chartVelocity c γ t) (chartVelocity c γ t)) -
        AtlasChart.connectionSymbol b d D (γ t) (chartVelocity d γ t) (chartVelocity d γ t)) t at h
  simpa only [neg_add_cancel,map_zero,zero_sub] using h

end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
