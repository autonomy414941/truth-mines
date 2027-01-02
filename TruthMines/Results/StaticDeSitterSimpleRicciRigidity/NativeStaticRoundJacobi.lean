/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Lorentzian.MGHD.ParallelFrame
public import TruthMines.Core.Geometry.Lorentzian.Jacobi.MetricRate
public import TruthMines.Core.Geometry.Lorentzian.Jacobi.Uniqueness
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # The actual normal Jacobi solution on a surface of constant curvature

The native covariant product rule for a varying scalar, metric
compatibility along a genuine affine geodesic, and the actual positive
constant curvature tensor give the classical sine Jacobi field.
Together with the existing native Jacobi uniqueness and initial
variation interface this is the geometric radial differential, not an
assumed polar metric.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Jacobi
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
open TruthMines.Core.Geometry.Lorentzian.MGHD

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity.RoundJacobi

variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ,E) ∞ N]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : N → Type _)

variable {γ : ℝ → N} {t : ℝ}

/-- Actual smoothness of a varying scalar multiple of a smooth
native field along the actual curve. -/
theorem smoothAt_smul_fun {f : ℝ → ℝ} {V : (r : ℝ) → TangentSpace I₀ (γ r)}
    (hf : ContDiffAt ℝ ∞ f t) (hg : ContMDiffAt 𝓘(ℝ,ℝ) I₀ ∞ γ t)
    (hV : SmoothAt (E := E) γ V t) : SmoothAt (E := E) γ (fun r => f r • V r) t := by
  let c := chartAt E (γ t)
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ N := IsManifold.chart_mem_maximalAtlas _
  have hp : γ t ∈ c.source := mem_chart_source _ _
  have he : chartField (E := E) c γ (fun r => f r • V r) = (fun r => f r • chartField (E := E) c γ V r) := by
    funext r
    exact map_smul _ _ _
  apply smoothAt_of_chartField hg
  rw [he]
  exact hf.smul (chartField_smoothAt c hc hp hV)

/-- Product rule for the actual covariant time derivative and a
nonconstant smooth scalar. -/
theorem alongRate_smul_fun (D : Conn) {f : ℝ → ℝ} {V : (r : ℝ) → TangentSpace I₀ (γ r)}
    (hf : DifferentiableAt ℝ f t) (hV : SmoothAt (E := E) γ V t) :
    alongRate D γ (fun r => f r • V r) t =
      deriv f t • V t + f t • alongRate D γ V t := by
  let c := chartAt E (γ t)
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ N := IsManifold.chart_mem_maximalAtlas _
  have hp : γ t ∈ c.source := mem_chart_source _ _
  have dV := (chartField_smoothAt c hc hp hV).differentiableAt (by simp)
  have he : chartField (E := E) c γ (fun r => f r • V r) = (fun r => f r • chartField (E := E) c γ V r) := by
    funext r
    exact map_smul _ _ _
  have hr := hf.hasDerivAt.smul dV.hasDerivAt
  change HasDerivAt (fun r => f r • chartField c γ V r)
    (f t • deriv (chartField c γ V) t + deriv f t • chartField c γ V t) t at hr
  let Γ := AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (γ t)
  let v := chartVelocity c γ t
  change AtlasChart.field c
    (deriv (chartField c γ (fun r=>f r • V r)) t +
      Γ (chartField c γ (fun r=>f r • V r) t) v) (γ t) =
    deriv f t • V t +
      f t • AtlasChart.field c (deriv (chartField c γ V) t + Γ (chartField c γ V t) v) (γ t)
  rw [he,hr.deriv]
  apply (AtlasChart.deriv_invertible c hc hp).injective
  rw [map_add,map_smul,map_smul,AtlasChart.push_field c hc _ hp,AtlasChart.push_field c hc _ hp]
  change f t • deriv (chartField c γ V) t + deriv f t • chartField c γ V t +
    Γ (f t • chartField c γ V t) v =
    deriv f t • chartField c γ V t +
      f t • (deriv (chartField c γ V) t + Γ (chartField c γ V t) v)
  rw [map_smul,ContinuousLinearMap.smul_apply,smul_add]
  abel

/-- The actual squared velocity vector is a parallel field along any
native affine geodesic defined on the whole real line. -/
theorem velocity_parallel_univ (D : Conn) (geo : IsGeodesicOn D γ univ) :
    IsParallelOn D γ (curveVelocity (I := I₀) γ) univ := by
  refine ⟨?_,fun s hs => alongRate_geodesic_velocity_zero D geo isOpen_univ hs⟩
  intro s hs
  have h := geo.1.contMDiffAt (isOpen_univ.mem_nhds hs)
  have sm : SmoothAt γ (curveVelocity (I := I₀) γ) s := by
    unfold SmoothAt fieldLift
    have h' := tangentLift_smoothAt h
    rw [modelWithCornersSelf_prod] at h'
    exact h'
  exact sm.contMDiffWithinAt

/-- Metric compatibility preserves the pairing of two actual parallel
fields on an entire native smooth geodesic, for any signature. -/
theorem parallel_pair_constant (g : PseudoRiemannianMetric I₀ N)
    (D : Conn) (hmet : g.Compatible D)
    (hg : ContMDiffOn 𝓘(ℝ,ℝ) I₀ ∞ γ univ)
    {P Q : (s : ℝ) → TangentSpace I₀ (γ s)}
    (hP : IsParallelOn D γ P univ) (hQ : IsParallelOn D γ Q univ)
    (s : ℝ) : g.form (γ s) (P s) (Q s) = g.form (γ 0) (P 0) (Q 0) := by
  have hd (r : ℝ) : HasDerivAt (fun z => g.form (γ z) (P z) (Q z)) 0 r := by
    have h := metric_along_deriv g D hmet (hg.contMDiffAt (isOpen_univ.mem_nhds (mem_univ r)))
      (hP.1.contMDiffAt (isOpen_univ.mem_nhds (mem_univ r)))
      (hQ.1.contMDiffAt (isOpen_univ.mem_nhds (mem_univ r)))
    simpa [hP.2 r (mem_univ r), hQ.2 r (mem_univ r)] using h
  exact isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
    (fun r _ => (hd r).differentiableAt.differentiableWithinAt)
    (fun r _ => (hd r).deriv) (mem_univ s) (mem_univ (0:ℝ))

/-- The actual sine normal Jacobi field along a unit affine geodesic of
constant positive curvature, with prescribed perpendicular initial
derivative. The parallel normal field is genuine. -/
theorem normal_sine_jacobi (g : PseudoRiemannianMetric I₀ N)
    (D : Conn) (hreg : ∀ U : Set N, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (htor : D.torsion = 0) (hmet : g.Compatible D)
    (K : ℝ) (hK : 0 < K) (geo : IsGeodesicOn D γ univ)
    (hcurv : ∀ (x : ℝ) (u v w : TangentSpace I₀ (γ x)),
      CurvatureOperator.curvatureTensor D hreg htor (γ x) u v w =
        K • ((g.form (γ x) v w) • u - (g.form (γ x) u w) • v))
    (P : (s : ℝ) → TangentSpace I₀ (γ s)) (hP : IsParallelOn D γ P univ)
    (hunit : g.form (γ 0) (curveVelocity (I := I₀) γ 0) (curveVelocity (I := I₀) γ 0) = 1)
    (horth : g.form (γ 0) (P 0) (curveVelocity (I := I₀) γ 0) = 0) :
    let f := fun s : ℝ => (Real.sqrt K)⁻¹ * Real.sin (Real.sqrt K*s)
    let W := fun s => f s • P s
    IsJacobiOn D hreg htor γ W univ ∧
      (∀ s, alongRate D γ W s = Real.cos (Real.sqrt K*s) • P s) ∧
      W 0 = 0 ∧ alongRate D γ W 0 = P 0 := by
  let k := Real.sqrt K
  let f := fun s : ℝ => k⁻¹ * Real.sin (k*s)
  let c := fun s : ℝ => Real.cos (k*s)
  let W := fun s => f s • P s
  have hk : 0 < k := Real.sqrt_pos.2 hK
  have hksq : k^2=K := Real.sq_sqrt hK.le
  have hvel := velocity_parallel_univ D geo
  have hunit' (s : ℝ) : g.form (γ s) (curveVelocity (I := I₀) γ s)
      (curveVelocity (I := I₀) γ s) = 1 :=
    (parallel_pair_constant g D hmet geo.1 hvel hvel s).trans hunit
  have horth' (s : ℝ) : g.form (γ s) (P s) (curveVelocity (I := I₀) γ s) = 0 :=
    (parallel_pair_constant g D hmet geo.1 hP hvel s).trans horth
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hc : ContDiff ℝ ∞ c := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hlin (s : ℝ) : HasDerivAt (fun r : ℝ => k*r) k s := by
    simpa only [mul_one,id_eq] using (hasDerivAt_id s).const_mul k
  have hf' (s : ℝ) : HasDerivAt f (c s) s := by
    have h := ((Real.hasDerivAt_sin (k*s)).comp s (hlin s)).const_mul k⁻¹
    change HasDerivAt f (k⁻¹*(Real.cos (k*s)*k)) s at h
    convert h using 1
    change Real.cos (k*s) = k⁻¹*(Real.cos (k*s)*k)
    field_simp [hk.ne']
  have hc' (s : ℝ) : HasDerivAt c (-Real.sin (k*s)*k) s :=
    (Real.hasDerivAt_cos (k*s)).comp s (hlin s)
  have hPsm (s : ℝ) : SmoothAt γ P s :=
    hP.1.contMDiffAt (isOpen_univ.mem_nhds (mem_univ s))
  have hWsm : SmoothOn γ W univ := by
    intro s hs
    exact (smoothAt_smul_fun hf.contDiffAt
      (geo.1.contMDiffAt (isOpen_univ.mem_nhds hs)) (hPsm s)).contMDiffWithinAt
  have hrate (s : ℝ) : alongRate D γ W s = c s • P s := by
    rw [alongRate_smul_fun D (hf' s).differentiableAt (hPsm s),(hf' s).deriv,
      hP.2 s (mem_univ s),smul_zero,add_zero]
  have hsecond (s : ℝ) : alongRate D γ (alongRate D γ W) s =
      (-Real.sin (k*s)*k) • P s := by
    rw [show alongRate D γ W=(fun r=>c r • P r) from funext hrate,
      alongRate_smul_fun D (hc' s).differentiableAt (hPsm s),(hc' s).deriv,
      hP.2 s (mem_univ s),smul_zero,add_zero]
  refine ⟨⟨hWsm,?_⟩,hrate,?_,?_⟩
  · intro s hs
    unfold jacobiForce
    rw [hsecond,hcurv,hunit']
    have hort : g.form (γ s) (W s) (curveVelocity (I := I₀) γ s) = 0 := by
      change g.form (γ s) (f s • P s) (curveVelocity (I := I₀) γ s)=0
      simp [map_smul,smul_apply,horth' s]
    rw [hort,one_smul,zero_smul,sub_zero]
    change (-Real.sin (k*s)*k) • P s + K • (f s • P s) = 0
    rw [smul_smul,←add_smul]
    have hz : -Real.sin (k*s)*k+K*f s=0 := by
      dsimp [f]
      rw [← hksq]
      field_simp [hk.ne']
      ; ring
    rw [hz,zero_smul]
  · change (f 0) • P 0 = 0
    simp [f]
  · rw [hrate]
    simp [c]

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity.RoundJacobi
