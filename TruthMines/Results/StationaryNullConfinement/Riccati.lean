module

public import TruthMines.Results.StationaryNullConfinement.Optics

/-! The actual open domain of the geodesic spray provides common short
intervals, and the Killing first integral preserves horizontal orthogonality. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian CurvatureOperator GeodesicExponential GeodesicFlow
open TruthMines.Results.ErgoregionNullLifetime
namespace TruthMines.Results.StationaryNullConfinement

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)
local notation "TM" => TangentBundle I₀ M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

variable {g : PseudoRiemannianMetric 𝓘(ℝ,E) M}
  {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}
  {T N : PseudoRiemannianMetric.TangentField 𝓘(ℝ,E) M} {S : Set M}
  {hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn E ∞ D.toFun W}
  {Λ : ℝ}
variable {G : LorentzianMetric 𝓘(ℝ,E) M} {τ : M → ℝ} {Φ : ℝ → M ≃ₜ M}
local notation "g₀" => G.toPseudoRiemannianMetric
variable (met : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
  (hT : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞ (fun p => TotalSpace.mk' E p (T p)))
  (hk : G.toPseudoRiemannianMetric.IsIntrinsicKillingOn T univ)
  (leaf : NullLeaf G.toPseudoRiemannianMetric D hs T N S)
  (dim : Module.finrank ℝ E = 4)
  (pos : ∀ x ∈ S, 0 < G.form x (T x) (T x))
  (planes : TangentPlanes G.toPseudoRiemannianMetric D hs N S Φ)

open Jacobi
variable {z : TangentBundle 𝓘(ℝ,E) M} {s : ℝ} {K : Set M}

def orbit (D : Conn)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (z : TM) (s : ℝ) : TM := (maximalGeodesicFlow D hs).flow s z

theorem orbit_zero (D : Conn)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (z : TM) : orbit D hs z 0 = z := (maximalGeodesicFlow D hs).initial z

private theorem conserved (D : Conn)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (z : TM) (f : TM → ℝ) (ds : s ∈ geodesicTimeDomain D hs z)
    (d : ∀ t ∈ geodesicTimeDomain D hs z,
      HasDerivAt (fun u => f (tangentLift (E := E) (maximalGeodesic D hs z) u)) 0 t) :
    f (orbit D hs z s) = f z := by
  have eq := (geodesicTimeDomain_open D hs z).is_const_of_deriv_eq_zero
    (geodesicTimeDomain_interval D hs z).isPreconnected
    (fun _ h => (d _ h).differentiableAt.differentiableWithinAt)
    (fun _ h => (d _ h).deriv) ds (geodesicTimeDomain_zero D hs z)
  simpa only [orbit,(maximalGeodesic_spec D hs z).2 ds,maximalGeodesic_initial] using eq

include met ht hT hk in
theorem orbit_momentum (ds : s ∈ geodesicTimeDomain D hs z) :
    let w := orbit D hs z s
    G.form w.1 (T w.1) w.2 = G.form z.1 (T z.1) z.2 := by
  have geo := (maximalGeodesic_spec D hs z).1
  have op := geodesicTimeDomain_open D hs z
  refine conserved D hs z (fun w => G.form w.1 (T w.1) w.2) ds ?_
  intro t dt
  have d := velocity_rate met geo op dt T hT
  let γ := maximalGeodesic D hs z
  let v := curveVelocity (I := I₀) γ t
  have zero : G.form (γ t) (D T (γ t) v) v = 0 :=
    by linarith only [skew met ht hk v v]
  rw [show G.form (maximalGeodesic D hs z t)
      (D T (maximalGeodesic D hs z t) (curveVelocity (I := I₀) (maximalGeodesic D hs z) t))
      (curveVelocity (I := I₀) (maximalGeodesic D hs z) t) = 0 from zero] at d
  exact d

include met in
theorem orbit_square (ds : s ∈ geodesicTimeDomain D hs z) :
    square g₀ (orbit D hs z s) = square g₀ z := by
  have geo := (maximalGeodesic_spec D hs z).1
  have op := geodesicTimeDomain_open D hs z
  apply conserved D hs z (square g₀) ds
  intro t dt
  have sm := geo.1.contMDiffAt (op.mem_nhds dt)
  have d := metric_along_deriv g₀ D met sm (velocity_smooth sm) (velocity_smooth sm)
  rw [alongRate_geodesic_velocity_zero D geo op dt,map_zero,zero_apply,map_zero,add_zero] at d
  exact d

include met ht hT hk leaf planes in
theorem on_screen (sc : Screen g₀ T N S z) (ds : s ∈ geodesicTimeDomain D hs z) :
    Screen g₀ T N S (orbit D hs z s) := by
  obtain ⟨mem,ne,te,unit⟩ := sc
  refine ⟨((leaf _ mem).2.2.2.2 z.2 ne s ds).1,(planes _ mem z.2 ne).1 s ds,
    (orbit_momentum met ht hT hk ds).trans te, (orbit_square met ds).trans unit⟩

include met ht hT hk in
theorem along_leaf (h : Confined g₀ D hs T τ Φ K z) (ds : s ∈ geodesicTimeDomain D hs z) :
    Confined g₀ D hs T τ Φ K (orbit D hs z s) := by
  obtain ⟨N,S,l,pl,iv,sub,ps,sc⟩ := h
  exact ⟨N,S,l,pl,iv,sub,ps,on_screen met ht hT hk l pl sc ds⟩

theorem orbit_near {u : ℕ → TM} (cu : Tendsto u atTop (𝓝 z))
    (ds : s ∈ geodesicTimeDomain D hs z) :
    Tendsto (fun n => orbit D hs (u n) s) atTop (𝓝 (orbit D hs z s)) := by
  let F := maximalGeodesicFlow D hs
  have op : F.domain ∈ 𝓝 (s,z) := F.open_domain.mem_nhds ds
  exact (F.smooth.continuousOn.continuousAt op).tendsto.comp
    ((tendsto_const_nhds (x := s)).prodMk_nhds cu)

theorem near_zero {P : TM → Prop} (h : ∀ᶠ w in 𝓝 z, P w)
    (D : Conn) (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ w in 𝓝 z, ∀ t ∈ Icc 0 b,
      t ∈ geodesicTimeDomain D hs w ∧ P (orbit D hs w t) := by
  let F := maximalGeodesicFlow D hs
  have op : F.domain ∈ 𝓝 ((0 : ℝ),z) := F.open_domain.mem_nhds (F.zero_mem z)
  have h0 : ∀ᶠ w in 𝓝 (F.flow 0 z), P w := by rw [F.initial]; exact h
  have h' : ∀ᶠ u : ℝ × TM in 𝓝 ((0 : ℝ),z),
      u ∈ F.domain ∧ P (F.flow u.1 u.2) :=
    Eventually.and op ((F.smooth.continuousOn.continuousAt op).eventually h0)
  rw [nhds_prod_eq] at h'
  obtain ⟨I,hi,U,hu,sub⟩ := mem_prod_iff.mp h'
  obtain ⟨l,r,lr,inside⟩ := mem_nhds_iff_exists_Ioo_subset.mp hi
  obtain ⟨b,bp,br⟩ := exists_between lr.2
  refine ⟨b,bp,?_⟩
  filter_upwards [hu] with w hw t dt
  exact sub (show (t,w) ∈ I ×ˢ U from
    ⟨inside ⟨lr.1.trans_le dt.1,dt.2.trans_lt br⟩,hw⟩)

/-! The Riccati equation and transport equation on the maximal domain.
Both follow from the intrinsic vacuum equations and tangency. -/

private theorem quotient_test {x y : ℝ → ℝ} {t P : ℝ} (pos : 0 < x t)
    (dx : HasDerivAt x (-2*y t) t)
    (dy : HasDerivAt y (x t * (P-(-y t / x t)^2)) t) :
    HasDerivAt (fun s => -y s / x s) (-P - (-y t / x t)^2) t ∧
    HasDerivAt x (2 * (-y t / x t) * x t) t := by
  constructor
  · convert dy.neg.div dx pos.ne' using 1
    simp only [Pi.neg_apply]
    field_simp
    ring
  · convert dx using 1
    field_simp

include met ht hT hk leaf dim pos in
private theorem tangent_ode {γ : ℝ → M} {J : Set ℝ}
    (geo : IsGeodesicOn D γ J) (op : IsOpen J) (ds : s ∈ J)
    (sc : Screen g₀ T N S (tangentLift (E := E) γ s)) :
    let α := tangentLift (E := E) γ
    HasDerivAt (fun t => logRate g₀ D T (α t))
        (-(Λ - 2*normalRate g₀ D hs ht T Λ (α s)) - logRate g₀ D T (α s)^2) s ∧
      HasDerivAt (fun t => normT g₀ T (γ t))
        (2 * logRate g₀ D T (α s) * normT g₀ T (γ s)) s := by
  let x := fun t => normT g₀ T (γ t)
  let y := fun t => G.form (γ t) (along D T T (γ t)) (curveVelocity (I := I₀) γ t)
  let P := Λ - 2*normalRate g₀ D hs ht T Λ (tangentLift (E := E) γ s)
  have dx : HasDerivAt x (-2*y s) s := norm_rate met ht hT hk (geo.1.contMDiffAt (op.mem_nhds ds))
  have dy := velocity_rate met geo op ds (along D T T) (acceleration_smooth hs hT)
  have val : G.form (γ s) (D (along D T T) (γ s) (curveVelocity (I := I₀) γ s))
      (curveVelocity (I := I₀) γ s) = x s * (P-(-y s / x s)^2) :=
    screen_acceleration met ht hT hk leaf dim pos (Λ := Λ) sc
  rw [val] at dy
  exact quotient_test (x := x) (y := y) (pos _ sc.1) dx dy

include met ht hT hk dim in
theorem actual_ode (h : Confined g₀ D hs T τ Φ K z)
    (ds : s ∈ geodesicTimeDomain D hs z) :
    let α := orbit D hs z
    HasDerivAt (fun t => logRate g₀ D T (α t))
        (-(Λ - 2*normalRate g₀ D hs ht T Λ (α s)) - logRate g₀ D T (α s)^2) s ∧
      HasDerivAt (fun t => normT g₀ T (α t).1)
        (2 * logRate g₀ D T (α s) * normT g₀ T (α s).1) s := by
  obtain ⟨N,S,l,pl,_,_,ps,sc⟩ := h
  let γ := maximalGeodesic D hs z
  let α := tangentLift (E := E) γ
  let β := orbit D hs z
  have geo := maximalGeodesic_spec D hs z
  have op := geodesicTimeDomain_open D hs z
  have eq : α s = β s := geo.2 ds
  have here : Screen g₀ T N S (α s) := eq.symm ▸ on_screen met ht hT hk l pl sc ds
  obtain ⟨dw,dx⟩ := tangent_ode met ht hT hk l dim ps (Λ := Λ) geo.1 op ds here
  change HasDerivAt (fun t => logRate g₀ D T (α t))
    (-(Λ - 2*normalRate g₀ D hs ht T Λ (α s)) - logRate g₀ D T (α s)^2) s at dw
  change HasDerivAt (fun t => normT g₀ T (γ t))
    (2 * logRate g₀ D T (α s) * normT g₀ T (γ s)) s at dx
  rw [eq] at dw dx
  refine ⟨dw.congr_of_eventuallyEq ?_,dx⟩
  filter_upwards [op.mem_nhds ds] with t dt
  exact congrArg (logRate g₀ D T) (geo.2 dt).symm

end TruthMines.Results.StationaryNullConfinement
