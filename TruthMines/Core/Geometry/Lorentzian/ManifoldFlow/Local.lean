module

public import TruthMines.Core.Analysis.ODE.SmoothFlow
public import TruthMines.Core.Geometry.Lorentzian.ConnectionRegularity
public import TruthMines.Core.Geometry.Lorentzian.CauchyChart
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime

/-! # Joint smooth local flow of a native manifold tangent vector field

The existing autonomous Banach flow is transported through a genuine
smooth manifold chart. Its time derivatives are checked against the
native Mathlib integral curve definition, including the inverse chart
differential. Dependence on the initial event and time remains jointly
smooth on the actual open box.
-/

@[expose] public noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
namespace TruthMines.Core.Geometry.Lorentzian.ManifoldFlow
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Iₚ" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,E))
variable (X : (p : M) → TangentSpace 𝓘(ℝ,E) p)

/-- A true uniformly defined local flow of one smooth native field,
with joint smoothness on the initial point and time box. -/
structure LocalFlowAt (p : M) where
  radius : ℝ
  radius_pos : 0 < radius
  neighborhood : Set M
  open_neighborhood : IsOpen neighborhood
  point_mem : p ∈ neighborhood
  flow : ℝ → M → M
  zero : ∀ x ∈ neighborhood, flow 0 x = x
  integral : ∀ x ∈ neighborhood, IsMIntegralCurveOn (fun t => flow t x) X (Ioo (-radius) radius)
  smooth : ContMDiffOn Iₚ I₀ ∞ (fun z : ℝ × M => flow z.1 z.2)
    (Ioo (-radius) radius ×ˢ neighborhood)

/-- The fundamental local existence and parameter-dependence theorem
on real finite-dimensional boundaryless smooth manifolds. The native
integral curves are obtained by chart transport of the existing joint
smooth autonomous Banach flow. -/
theorem exists_localFlowAt
    (hX : ContMDiff I₀ (𝓘(ℝ,E)).tangent ∞ (fun p => TotalSpace.mk' E p (X p))) (p : M) :
    Nonempty (LocalFlowAt X p) := by
  let c := chartAt E p
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ c.source := mem_chart_source E p
  let V : E → E := fun y => AtlasConnection.coordinateVelocity c X (c.symm y)
  have smV : ContDiffOn ℝ ∞ V c.target := by
    intro y hy
    have hv := AtlasConnection.coordinateVelocity_smooth c hc (c.map_target hy) X hX.contMDiffAt
    exact ((hv.comp y (contMDiffAt_symm_of_mem_maximalAtlas hc hy)).contDiffAt).contDiffWithinAt
  obtain ⟨φ,δ,r,δp,rp,ballSub,into,zero,rate,_,_,sm⟩ :=
    TruthMines.Core.Analysis.ODE.exists_autonomous_smooth_flow
      (n := ∞) (by simp) le_rfl c.open_target smV (c.map_source hp)
  let W := c.source ∩ c ⁻¹' Metric.ball (c p) r
  let J := Ioo (-δ) δ
  have oW : IsOpen W := c.continuousOn_toFun.isOpen_inter_preimage c.open_source Metric.isOpen_ball
  have pW : p ∈ W := ⟨hp,Metric.mem_ball_self rp⟩
  let ψ : ℝ → M → M := fun t q => c.symm (φ t (c q))
  have ψ0 (q : M) (hq : q ∈ W) : ψ 0 q = q := by
    change c.symm (φ 0 (c q)) = q
    rw [zero hq.2,c.left_inv hq.1]
  have src (t : ℝ) (q : M) (ht : t ∈ J) (hq : q ∈ W) : ψ t q ∈ c.source :=
    c.map_target (into ht hq.2)
  have chart_eq (t : ℝ) (q : M) (ht : t ∈ J) (hq : q ∈ W) :
      c (ψ t q) = φ t (c q) := c.right_inv (into ht hq.2)
  have hs (q : M) (hq : q ∈ W) (t : ℝ) (ht : t ∈ J) :
      ContMDiffAt 𝓘(ℝ,ℝ) I₀ ∞ (fun s => ψ s q) t := by
    have hv : ContDiffOn ℝ ∞ (fun s => φ s (c q)) J :=
      sm.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ h => ⟨h,hq.2⟩)
    exact (contMDiffAt_symm_of_mem_maximalAtlas hc (into ht hq.2)).comp t
      ((hv.contDiffAt (isOpen_Ioo.mem_nhds ht)).contMDiffAt)
  have integral (q : M) (hq : q ∈ W) : IsMIntegralCurveOn (fun t => ψ t q) X J := by
    intro t ht
    let γ : ℝ → M := fun s => ψ s q
    have hγ := hs q hq t ht
    have cd := chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas hc (src t q ht hq)) hγ
    have ev : (c ∘ γ) =ᶠ[𝓝 t] fun s => φ s (c q) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs'
      exact chart_eq s q hs' hq
    have vd := cd.unique ((rate ht hq.2).congr_of_eventuallyEq ev)
    have vc : V (φ t (c q)) = mvfderiv I₀ c (γ t) (X (γ t)) := rfl
    have hv : curveVelocity (I := I₀) γ t = X (γ t) := by
      apply (AtlasConnection.mvfderiv_chart_isInvertible c hc (src t q ht hq)).injective
      exact vd.trans vc
    have dm := (hγ.mdifferentiableAt (by simp)).hasMFDerivAt
    apply HasMFDerivAt.hasMFDerivWithinAt
    convert dm using 1
    apply ContinuousLinearMap.ext
    intro a
    have eq : (a:ℝ) = a • (1:ℝ) := by simp
    conv_rhs => rw [eq,map_smul]
    change a • X (γ t) = a • curveVelocity (I := I₀) γ t
    rw [hv]
  have csm : ContMDiffOn I₀ I₀ ∞ (c : M → E) c.source :=
    fun y hy => (contMDiffAt_of_mem_maximalAtlas hc hy).contMDiffWithinAt
  have ism : ContMDiffOn I₀ I₀ ∞ (c.symm : E → M) c.target :=
    fun y hy => (contMDiffAt_symm_of_mem_maximalAtlas hc hy).contMDiffWithinAt
  have first : ContMDiffOn Iₚ (𝓘(ℝ,ℝ).prod I₀) ∞
      (fun z : ℝ × M => (z.1,c z.2)) (J ×ˢ W) :=
    contMDiff_fst.contMDiffOn.prodMk
      (csm.comp contMDiff_snd.contMDiffOn (fun _ h => h.2.1))
  have sm' : ContMDiffOn (𝓘(ℝ,ℝ).prod I₀) I₀ ∞
      (fun z : ℝ × E => φ z.1 z.2) (J ×ˢ Metric.ball (c p) r) := by
    have hsm := sm.contMDiffOn
    rw [modelWithCornersSelf_prod,←chartedSpaceSelf_prod] at hsm
    exact hsm
  have smooth : ContMDiffOn Iₚ I₀ ∞ (fun z : ℝ × M => ψ z.1 z.2) (J ×ˢ W) :=
    ism.comp (sm'.comp first (fun _ hz => ⟨hz.1,hz.2.2⟩)) (fun _ hz => into hz.1 hz.2.2)
  exact ⟨⟨δ,δp,W,oW,pW,ψ,ψ0,integral,smooth⟩⟩

end TruthMines.Core.Geometry.Lorentzian.ManifoldFlow
