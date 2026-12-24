module

public import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.Endpoint
public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.AffineEnergy
public import TruthMines.Core.Geometry.Lorentzian.CauchyTime.NonImprisonment

/-! # The causal character of actual maximal geodesics

The zero vectors are genuine fixed points of the maximal phase flow.
Thus a nonzero initial velocity cannot reach zero. For the true
compatible connection the established affine energy theorem
preserves the Lorentzian quadratic norm along the whole maximal
parameter interval. Continuity of the original time orientation
and the strict causal cone pairing rule then preserve the future
component, not just the nonpositive squared norm.
-/

@[expose] public noncomputable section
open Set Filter Bundle
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
open GeodesicExponential
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "TM" => TangentBundle 𝓘(ℝ,E) M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2
variable (D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _))
variable (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)

/-- A nonzero initial velocity never becomes zero anywhere on its
true maximal phase trajectory, by inversion of the native flow.
-/
theorem phase_nonzero (u : TM) (hu : u.2 ≠ 0) {t : ℝ}
    (ht : t ∈ geodesicTimeDomain D hreg u) :
    ((maximalGeodesicFlow D hreg).flow t u).2 ≠ 0 := by
  intro hz
  let v := (maximalGeodesicFlow D hreg).flow t u
  have vz : v = TotalSpace.mk' E v.1 (0 : TangentSpace I₀ v.1) :=
    TotalSpace.ext rfl (heq_of_eq hz)
  have inv := ((maximalGeodesicFlow D hreg).inverse_value ht).2
  have f := (zero_phase_fixed D hreg v.1 (-t)).2
  rw [←vz] at f
  have eq : u = v := inv.symm.trans f
  exact hu ((congrArg (fun w : TM => (w.2 : E)) eq).trans hz)

/-- A nonconstant maximal geodesic has nonzero actual velocity at
every parameter of its domain. -/
theorem geodesic_velocity_nonzero (u : TM) (hu : u.2 ≠ 0) {t : ℝ}
    (ht : t ∈ geodesicTimeDomain D hreg u) :
    curveVelocity (I := I₀) (maximalGeodesic D hreg u) t ≠ 0 := by
  have eq := congrArg (fun w : TM => (w.2 : E)) ((maximalGeodesic_spec D hreg u).2 ht)
  exact fun hz => phase_nonzero D hreg u hu ht (eq.symm.trans hz)

variable {G : LorentzianMetric 𝓘(ℝ,E) M} (T : TimeOrientation G)
variable (met : G.toPseudoRiemannianMetric.Compatible D)

include met

/-- The actual Lorentzian squared velocity of every maximal
affine geodesic remains equal to its initial value. -/
theorem geodesic_energy (u : TM) {t : ℝ} (ht : t ∈ geodesicTimeDomain D hreg u) :
    G.form (maximalGeodesic D hreg u t)
      (curveVelocity (I := I₀) (maximalGeodesic D hreg u) t)
      (curveVelocity (I := I₀) (maximalGeodesic D hreg u) t) =
    G.form u.1 u.2 u.2 := by
  let J := geodesicTimeDomain D hreg u
  let γ := maximalGeodesic D hreg u
  have oJ := geodesicTimeDomain_open D hreg u
  have ord := geodesicTimeDomain_interval D hreg u
  have geo := (maximalGeodesic_spec D hreg u).1
  have rate := fun s hs => geo.energy_deriv_zero (G := G) met oJ (t := s) hs
  have eq := oJ.is_const_of_deriv_eq_zero ord.isPreconnected
    (fun s hs => (rate s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (rate s hs).deriv) ht (geodesicTimeDomain_zero D hreg u)
  change G.form (γ t) (curveVelocity (I := I₀) γ t) (curveVelocity (I := I₀) γ t) =
    G.form (γ 0) (curveVelocity (I := I₀) γ 0) (curveVelocity (I := I₀) γ 0) at eq
  have init := maximalGeodesic_initial D hreg u
  have pair : G.form (γ 0) (curveVelocity (I := I₀) γ 0) (curveVelocity (I := I₀) γ 0) =
      G.form u.1 u.2 u.2 :=
    congrArg (fun w : TM => G.form w.1 w.2 w.2) init
  exact eq.trans pair

/-- Every nonzero future causal initial vector for the genuine
compatible connection generates a future causal nonzero
geodesic throughout its entire maximal domain. -/
theorem geodesic_future_causal (u : TM)
    (hu : G.FutureCausalAt (T.field u.1) u.2) (nz : u.2 ≠ 0)
    {t : ℝ} (ht : t ∈ geodesicTimeDomain D hreg u) :
    G.FutureCausalAt (T.field (maximalGeodesic D hreg u t))
      (curveVelocity (I := I₀) (maximalGeodesic D hreg u) t) ∧
      curveVelocity (I := I₀) (maximalGeodesic D hreg u) t ≠ 0 := by
  let J := geodesicTimeDomain D hreg u
  let γ := maximalGeodesic D hreg u
  let θ (s : ℝ) := G.form (γ s) (T.field (γ s)) (curveVelocity (I := I₀) γ s)
  have geo := (maximalGeodesic_spec D hreg u).1
  have ord := geodesicTimeDomain_interval D hreg u
  have oJ := geodesicTimeDomain_open D hreg u
  have energy (s : ℝ) (hs : s ∈ J) :
      G.form (γ s) (curveVelocity (I := I₀) γ s) (curveVelocity (I := I₀) γ s) ≤ 0 :=
    (geodesic_energy D hreg met u hs).trans_le hu.1
  have nonzero (s : ℝ) (hs : s ∈ J) :
      curveVelocity (I := I₀) γ s ≠ 0 := geodesic_velocity_nonzero D hreg u nz hs
  have θnonzero (s : ℝ) (hs : s ∈ J) : θ s ≠ 0 := by
    intro eq
    have orient : G.form (γ s) (T.field (γ s)) (curveVelocity (I := I₀) γ s) ≤ 0 := eq.le
    have neg := G.pair_neg_of_future (T.timelike (γ s)) (T.timelike (γ s)) (T.timelike (γ s))
      ⟨energy s hs,orient⟩ (nonzero s hs)
    exact (ne_of_lt neg) eq
  have h0 : θ 0 < 0 := by
    have init := maximalGeodesic_initial D hreg u
    have eq : θ 0 = G.form u.1 (T.field u.1) u.2 :=
      congrArg (fun w : TM => G.form w.1 (T.field w.1) w.2) init
    rw [eq]
    exact G.pair_neg_of_future (T.timelike u.1) (T.timelike u.1) (T.timelike u.1) hu nz
  have conγ : Continuous (fun s : J => γ s.1) :=
    continuousOn_iff_continuous_domRestrict.1 geo.1.continuousOn
  have smV : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,E × E) ∞ (tangentLift (E := E) γ) J :=
    fun s hs => (tangentLift_smoothAt (geo.1.contMDiffAt (oJ.mem_nhds hs))).contMDiffWithinAt
  have conV : Continuous (fun s : J => TotalSpace.mk' E (γ s.1) (curveVelocity (I := I₀) γ s.1)) :=
    continuousOn_iff_continuous_domRestrict.1 smV.continuousOn
  have conθ : ContinuousOn θ J := continuousOn_iff_continuous_domRestrict.2
    (G.toPseudoRiemannianMetric.continuous_pair conγ (T.continuous.comp conγ) conV)
  have neg : θ t < 0 := by
    by_contra! nn
    have connected := (ord.isPreconnected.image θ conθ).ordConnected
    have hz : 0 ∈ θ '' J := connected.out
      ⟨0,geodesicTimeDomain_zero D hreg u,rfl⟩ ⟨t,ht,rfl⟩ ⟨h0.le,nn⟩
    obtain ⟨s,hs,eq⟩ := hz
    exact θnonzero s hs eq
  exact ⟨⟨energy t ht,neg.le⟩,nonzero t ht⟩

/-- The entire actual timelike maximal geodesic remains future
timelike for a future timelike initial vector, and the statement
uses the existing genuine timelike curve predicate. -/
theorem geodesic_future_timelike (u : TM) (hu : T.FutureTimelikeAt u.1 u.2) :
    T.IsFutureTimelikeCurveOn (geodesicTimeDomain D hreg u) (maximalGeodesic D hreg u) := by
  refine ⟨(maximalGeodesic_spec D hreg u).1.1,?_⟩
  intro t ht
  have h := geodesic_future_causal D hreg T met u hu.causal hu.ne_zero ht
  refine ⟨(geodesic_energy D hreg met u ht).trans_lt hu.1,?_⟩
  exact G.pair_neg_of_future (T.timelike _) (T.timelike _) (T.timelike _) h.1 h.2

/-- Nondecreasing affine parameters of a nonzero future causal
maximal geodesic are related by the original native causal
relation; there is no separate causal order model. -/
theorem geodesic_causal_between (u : TM)
    (hu : G.FutureCausalAt (T.field u.1) u.2) (nz : u.2 ≠ 0)
    {s t : ℝ} (hs : s ∈ geodesicTimeDomain D hreg u) (ht : t ∈ geodesicTimeDomain D hreg u)
    (st : s ≤ t) :
    T.Causal (maximalGeodesic D hreg u s) (maximalGeodesic D hreg u t) := by
  rcases st.eq_or_lt with eq | lt
  · subst t
    exact Relation.ReflTransGen.refl
  · let J := geodesicTimeDomain D hreg u
    let γ := maximalGeodesic D hreg u
    have inc : Icc s t ⊆ J := (geodesicTimeDomain_interval D hreg u).out hs ht
    let c : SmoothCurvePiece I₀ (γ s) (γ t) :=
      ⟨s,t,lt,γ,rfl,rfl,fun _ hr => (maximalGeodesic_spec D hreg u).1.1.contMDiffAt
        ((geodesicTimeDomain_open D hreg u).mem_nhds (inc hr))⟩
    exact Relation.ReflTransGen.single ⟨c,fun _ hr =>
      geodesic_future_causal D hreg T met u hu nz (inc hr)⟩

end TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
