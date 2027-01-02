/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeCompactOpticalEndpoint
import all TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.CompactNormalFlow
import Mathlib.Tactic

/-! # Compact native phase from a bounded optical family on an admitted interval

The actual native maximal flow and the same literal exponential
family are used throughout. The coordinate velocity is identified
by the derivative of the true radial trajectory and its native
tangent lift. Compact phase along any admitted interval approaching
an endpoint suffices for the existing compact-escape criterion.
No product extension or restart is inferred. -/

@[expose] public noncomputable section
open Bundle Set Filter Metric
open scoped Topology ContDiff Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical

namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

local notation "Plane" => (ℝ × ℝ)
local notation "I₂" => 𝓘(ℝ,Plane)
local notation "TB" => TangentBundle I₂ Plane
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

variable (D : CovariantDerivative I₂ Plane (TangentSpace I₂ : Plane→Type))
variable (hreg:∀U:Set Plane,IsOpen U→ContMDiffCovariantDerivativeOn Plane ∞ D.toFun U)

/-- The genuine compact phase along a subset of the maximal
domain approaching the endpoint is enough. It is not necessary
to assume that the prescribed interval exhausts the domain. -/
theorem smooth_geodesic_family_near_subset_endpoint_of_compact_phase
    {q n:ℝ→Plane}{J I:Set ℝ}(Jo:IsOpen J)(Jsub:Icc (0:ℝ) 1⊆J)
    (hq:ContDiffOn ℝ ∞ q J)(hn:ContDiffOn ℝ ∞ n J)
    {τb:ℝ}(hcl:τb∈closure I)
    (hI:∀s∈Icc (0:ℝ) 1,I⊆geodesicTimeDomain D hreg (planeTangent (q s) (n s)))
    (hphase:∀s∈Icc (0:ℝ) 1,∃K:Set TB,IsCompact K∧
      ∀t∈I,(maximalGeodesicFlow D hreg).flow t (planeTangent (q s) (n s))∈K):
    NativeGeodesicFamilyAtTime D hreg q n J τb := by
  have hEnd:∀s∈Icc (0:ℝ) 1,τb∈geodesicTimeDomain D hreg (planeTangent (q s) (n s)):=by
    intro s hs
    let u:=planeTangent (q s) (n s)
    let :(𝓝[I] τb).NeBot:=mem_closure_iff_nhdsWithin_neBot.1 hcl
    by_contra he
    obtain ⟨K,hK,hφ⟩:=hphase s hs
    have missing:(τb,u)∉(maximalGeodesicFlow D hreg).domain:=he
    have escape:∀ᶠ t in 𝓝[geodesicTimeDomain D hreg u] τb,
        (maximalGeodesicFlow D hreg).flow t u∉K:=
      (maximalGeodesicFlow D hreg).eventually_escape_compact missing hK
    have escapeI:∀ᶠ t in 𝓝[I] τb,(maximalGeodesicFlow D hreg).flow t u∉K:=
      escape.filter_mono (nhdsWithin_mono τb (hI s hs))
    have inI:∀ᶠ t in 𝓝[I] τb,t∈I:=self_mem_nhdsWithin
    have phaseI:∀ᶠ t in 𝓝[I] τb,(maximalGeodesicFlow D hreg).flow t u∈K:=
      inI.mono (fun t ht=>hφ t ht)
    obtain ⟨t,ht,hnt⟩:=(phaseI.and escapeI).exists
    exact hnt ht
  exact smooth_geodesic_family_near_time D hreg Jo Jsub hq hn τb hEnd

/-- On the admitted actual open interval the native maximal phase
is exactly the position and actual optical-time coordinate derivative
of the literal native exponential family. -/
theorem native_geodesic_family_phase_eq {q n:ℝ→Plane}{J I:Set ℝ}
    (Jo:IsOpen J)(Io:IsOpen I)(Jsub:Icc (0:ℝ) 1⊆J)
    (hq:ContDiffOn ℝ ∞ q J)(hn:ContDiffOn ℝ ∞ n J)
    (hI:∀s∈Icc (0:ℝ) 1,I⊆geodesicTimeDomain D hreg (planeTangent (q s) (n s)))
    {z:Plane}(hz:z∈Icc (0:ℝ) 1×ˢ I):
    let φ:=geodesicNormalFamily D hreg q n
    (maximalGeodesicFlow D hreg).flow z.2 (planeTangent (q z.1) (n z.1))=
      planeTangent (φ z) (planeD 1 φ z) := by
  dsimp only
  let s:=z.1
  let t:=z.2
  let u:=planeTangent (q s) (n s)
  let γ:=maximalGeodesic D hreg u
  let φ:=geodesicNormalFamily D hreg q n
  have Dm(r:ℝ)(hr:r∈I):(s,r)∈geodesicFamilyDomain D hreg q n:=by
    change scaleVector r u∈exponentialDomain D hreg
    exact (exponentialDomain_scale_iff D hreg u r).2 (hI s hz.1 hr)
  have radial(r:ℝ)(hr:r∈I):φ (s,r)=γ r:=
    (family_radial D hreg q n (z:=(s,r)) (Dm r hr)).2
  let ψ:=fun w:Plane=>(q w.1,w.2•n w.1)
  have ψs:ContDiffOn ℝ ∞ ψ (J×ˢ(univ:Set ℝ)):=
    (hq.comp contDiffOn_fst (fun w hw=>hw.1)).prodMk
      (contDiffOn_snd.smul (hn.comp contDiffOn_fst (fun w hw=>hw.1)))
  have ψr:ContDiffAt ℝ ∞ ψ z:=ψs.contDiffAt ((Jo.prod isOpen_univ).mem_nhds
    ⟨Jsub hz.1,mem_univ _⟩)
  have domain:ψ z∈exponentialPlaneDomain D hreg:=Dm t hz.2
  have φr:ContDiffAt ℝ ∞ φ z:=
    ((exponentialPlane_smooth D hreg).contDiffAt ((exponentialPlaneDomain_open D hreg).mem_nhds domain)).comp z ψr
  have E:γ=ᶠ[𝓝 t] fun r=>φ (s,r):=
    (show ∀ᶠ r in 𝓝 t,r∈I from Io.mem_nhds hz.2).mono fun r hr=>(radial r hr).symm
  have hd:deriv γ t=planeD 1 φ z:=
    ((planeD_time_section (φr.differentiableAt (by simp))).congr_of_eventuallyEq E).deriv
  have vel:(curveVelocity (I:=I₂) γ t:Plane)=planeD 1 φ z:=by
    unfold curveVelocity
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ γ t (1:ℝ)=planeD 1 φ z
    rw [fderiv_apply_one_eq_deriv,hd]
  have lift:tangentLift (E:=Plane) γ t=planeTangent (φ z) (planeD 1 φ z):=by
    unfold tangentLift planeTangent
    exact TotalSpace.ext (radial t hz.2).symm (heq_of_eq vel)
  exact ((maximalGeodesic_spec D hreg u).2 (hI s hz.1 hz.2)).symm.trans lift

/-- A compact positional set and a genuine bounded coordinate
velocity give a compact set in the actual native tangent bundle
containing these same maximal phase trajectories. -/
theorem native_geodesic_family_phase_compact_of_box
    {q n:ℝ→Plane}{J I:Set ℝ}(Jo:IsOpen J)(Io:IsOpen I)(Jsub:Icc (0:ℝ) 1⊆J)
    (hq:ContDiffOn ℝ ∞ q J)(hn:ContDiffOn ℝ ∞ n J)
    (hI:∀s∈Icc (0:ℝ) 1,I⊆geodesicTimeDomain D hreg (planeTangent (q s) (n s)))
    {K:Set Plane}(hK:IsCompact K){R:ℝ}(_hR:0≤R)
    (hbox:∀z∈Icc (0:ℝ) 1×ˢ I,
      let φ:=geodesicNormalFamily D hreg q n
      φ z∈K∧‖planeD 1 φ z‖≤R):
    ∃P:Set TB,IsCompact P∧∀s∈Icc (0:ℝ) 1,∀t∈I,
      (maximalGeodesicFlow D hreg).flow t (planeTangent (q s) (n s))∈P := by
  let ψ:=fun w:Plane×Plane=>planeTangent w.1 w.2
  let P:=ψ '' (K×ˢclosedBall (0:Plane) R)
  have ψc:Continuous ψ:= planeTangent_smooth.continuous
  have Pc:IsCompact P:=(hK.prod (isCompact_closedBall (0:Plane) R)).image ψc
  refine ⟨P,Pc,?_⟩
  intro s hs t ht
  let φ:=geodesicNormalFamily D hreg q n
  have H:=hbox (s,t) ⟨hs,ht⟩
  have eq:=native_geodesic_family_phase_eq D hreg Jo Io Jsub hq hn hI (z:=(s,t)) ⟨hs,ht⟩
  refine ⟨(φ (s,t),planeD 1 φ (s,t)),⟨H.1,?_⟩,eq.symm⟩
  rw [mem_closedBall]
  change dist (planeD 1 φ (s,t)) (0:Plane)≤R
  rw [dist_eq_norm,sub_zero]
  exact H.2

/-- The actual box of positions and velocities along the admitted
literal native family gives a common native extension at the
finite endpoint of that interval. The domain inclusion and the
closure premise refer to the genuine affine parameter. -/
theorem smooth_geodesic_family_near_subset_endpoint_of_box
    {q n:ℝ→Plane}{J I:Set ℝ}(Jo:IsOpen J)(Io:IsOpen I)(Jsub:Icc (0:ℝ) 1⊆J)
    (hq:ContDiffOn ℝ ∞ q J)(hn:ContDiffOn ℝ ∞ n J)
    {τb:ℝ}(hcl:τb∈closure I)
    (hI:∀s∈Icc (0:ℝ) 1,I⊆geodesicTimeDomain D hreg (planeTangent (q s) (n s)))
    {K:Set Plane}(hK:IsCompact K){R:ℝ}(hR:0≤R)
    (hbox:∀z∈Icc (0:ℝ) 1×ˢ I,
      let φ:=geodesicNormalFamily D hreg q n
      φ z∈K∧‖planeD 1 φ z‖≤R):
    NativeGeodesicFamilyAtTime D hreg q n J τb := by
  obtain ⟨P,Pc,hP⟩:=native_geodesic_family_phase_compact_of_box D hreg Jo Io Jsub hq hn hI hK hR hbox
  exact smooth_geodesic_family_near_subset_endpoint_of_compact_phase D hreg Jo Jsub hq hn hcl hI
    (fun s hs=>⟨P,Pc,hP s hs⟩)

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
