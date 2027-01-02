/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticParallelFlowVariation
public import TruthMines.Core.Geometry.Lorentzian.ManifoldFlow.CompactEscape

/-! # The actual isometric flow of a Killing field

The covariant variation identity for the genuine native maximal flow,
with the Killing deformation rather than parallelism, and compact
escape on a closed smooth manifold.  In the pole-period proof this
operates on the actual induced horizon surface.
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
open TruthMines.Core.Geometry.Lorentzian.ManifoldFlow

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity.BoundaryKillingFlow
open TruthMines.Results.StaticDeSitterSimpleRicciRigidity.ParallelFlow
variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₂" => 𝓘(ℝ,ℝ×ℝ)
local notation "Fld" => PseudoRiemannianMetric.TangentField I₀ N

/-- Covariant differentiation of the parameter variation of the actual
integral curves of a smooth vector field is the field's covariant
derivative in the variation direction. -/
theorem variation_covariant
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : N→Type _)) (htor : D.torsion=0)
    (X : Fld) (hX : ContMDiff I₀ (I₀).tangent ∞ (T% X))
    {U : Set (ℝ×ℝ)} (hU : IsOpen U)
    (α : ℝ×ℝ→N) (hα : ContMDiffOn I₂ I₀ ∞ α U)
    (hODE : ∀ z∈U,mfderiv I₂ I₀ α z (1,0)=X (α z))
    (t : ℝ) (ht : (t,0)∈U) :
    alongRate D (centerCurve α) (variationField α) t =
      D X (centerCurve α t) (variationField α t) := by
  let γ := centerCurve α
  let V := variationField (E:=E) α
  let p := γ t
  let c := chartAt E p
  let F := fun z=>c (α z)
  let B := fun y=>AtlasConnection.coordinateVelocity c X (c.symm y)
  have hp : p∈c.source := mem_chart_source _ _
  have hc : c∈IsManifold.maximalAtlas I₀ ∞ N := IsManifold.chart_mem_maximalAtlas _
  have hαt := (hα (t,0) ht).contMDiffAt (hU.mem_nhds ht)
  have hF : ContDiffAt ℝ ∞ F (t,0) :=
    ((contMDiffAt_of_mem_maximalAtlas hc hp).comp (t,0) hαt).contDiffAt
  have hB : ContMDiffAt I₀ I₀ ∞ B (c p) := by
    have hback : c.symm (c p)=p := c.left_inv hp
    have hh : ContMDiffAt I₀ I₀ ∞ (AtlasConnection.coordinateVelocity c X) (c.symm (c p)) := by
      rw [hback]
      exact AtlasConnection.coordinateVelocity_smooth c hc hp X (hX p)
    exact hh.comp (c p) (contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hp))
  have hEq : (fun z=>fderiv ℝ F z (1,0)) =ᶠ[𝓝 (t,0)] B ∘ F := by
    filter_upwards [hU.mem_nhds ht,hαt.continuousAt.eventually (c.open_source.mem_nhds hp)] with z hz hz'
    have hcomp := mfderiv_comp z
      ((contMDiffAt_of_mem_maximalAtlas hc hz').mdifferentiableAt (by simp))
      (((hα z hz).contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp))
    have he := congrArg (fun L : (ℝ×ℝ)→L[ℝ]E=>L (1,0)) hcomp
    rw [mfderiv_eq_fderiv] at he
    change fderiv ℝ F z (1,0) = mfderiv I₀ I₀ c (α z) (mfderiv I₂ I₀ α z (1,0)) at he
    rw [hODE z hz] at he
    change _ = AtlasConnection.coordinateVelocity c X (α z) at he
    rw [he]
    change AtlasConnection.coordinateVelocity c X (α z) = AtlasConnection.coordinateVelocity c X (c.symm (c (α z)))
    rw [c.left_inv hz']
  have hlin := linearized_family F B t 0 hF (hB.contDiffAt.differentiableAt (by simp)) hEq
  have hγ : ContMDiffAt 𝓘(ℝ,ℝ) I₀ ∞ γ t :=
    hαt.comp t ((contDiffAt_id.prodMk contDiffAt_const).contMDiffAt)
  have hV : SmoothAt γ V t := variationField_smoothAt α t hαt
  have hev : (fun r=>fderiv ℝ F (r,0) (0,1)) =ᶠ[𝓝 t] chartField c γ V := by
    filter_upwards [((continuous_id.prodMk continuous_const : Continuous (fun r : ℝ=>(r,(0:ℝ)))).continuousAt.eventually
      (hU.mem_nhds ht)),hγ.continuousAt.eventually (c.open_source.mem_nhds hp)] with r hr hr'
    exact chart_variationField c hc α r ((hα (r,0) hr).contMDiffAt (hU.mem_nhds hr)) hr'
  have hrate := (hlin.congr_of_eventuallyEq hev.symm).deriv
  rw [chart_variationField c hc α t hαt hp] at hrate
  have hvel : chartVelocity c γ t=mvfderiv I₀ c p (X p) := by
    have hline : HasDerivAt (fun r : ℝ=>(r,(0:ℝ))) ((1:ℝ),(0:ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t (0:ℝ))
    have hh := mfderiv_comp t (hαt.mdifferentiableAt (by simp)) hline.differentiableAt.mdifferentiableAt
    have hγrate : curveVelocity (I:=I₀) γ t=X p := by
      change mfderiv 𝓘(ℝ,ℝ) I₀ (α ∘ fun r : ℝ=>(r,(0:ℝ))) t (1:ℝ)=_
      rw [hh,mfderiv_eq_fderiv,hline.hasFDerivAt.fderiv]
      change mfderiv I₂ I₀ α (t,0) ((1:ℝ) • ((1:ℝ),(0:ℝ)))=_
      rw [one_smul,hODE _ ht]
      rfl
    change mvfderiv I₀ c p (curveVelocity (I:=I₀) γ t)=_
    rw [hγrate]
  have hder : fderiv ℝ B (c p) (chartField c γ V t)=
      mvfderiv I₀ (AtlasConnection.coordinateVelocity c X) p (V t) := by
    have hcomp := mfderiv_comp p (hB.mdifferentiableAt (by simp))
      ((contMDiffAt_of_mem_maximalAtlas hc hp).mdifferentiableAt (by simp))
    have heq : B ∘ c =ᶠ[𝓝 p] AtlasConnection.coordinateVelocity c X := by
      filter_upwards [c.open_source.mem_nhds hp] with q hq
      change AtlasConnection.coordinateVelocity c X (c.symm (c q))=_
      rw [c.left_inv hq]
    have hm : mvfderiv I₀ (B ∘ c) p = mvfderiv I₀ (AtlasConnection.coordinateVelocity c X) p := by
      unfold mvfderiv
      rw [heq.mfderiv_eq]
      rfl
    rw [←hm]
    change fderiv ℝ B (c p) (mfderiv I₀ I₀ c p (V t)) =
      mfderiv I₀ I₀ (B ∘ c) p (V t)
    rw [hcomp,mfderiv_eq_fderiv]
    rfl
  have hpD := AtlasChart.projected_covariant_action_vec (Module.finBasis ℝ E) c hc D hp X
    ((hX p).mdifferentiableAt (by simp)) (V t)
  apply (AtlasConnection.mvfderiv_chart_isInvertible c hc hp).injective
  change chartField c γ (alongRate D γ V) t=mvfderiv I₀ c p (D X p (V t))
  change deriv (chartField c γ V) t = fderiv ℝ B (c p) (chartField c γ V t) at hrate
  rw [alongRate_chart D c hc hp hγ hV,hrate,hder,hvel]
  change mvfderiv I₀ (AtlasConnection.coordinateVelocity c X) p (V t) +
    AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D p
      (mvfderiv I₀ c p (V t)) (mvfderiv I₀ c p (X p))=mvfderiv I₀ c p (D X p (V t))
  rw [AtlasChart.connectionSymbol_symmetric D htor c hc hp]
  exact hpD.symm

variable [T2Space N]

omit [T2Space N] in
/-- The actual time slices of the smooth flow of a Killing field
preserve the true metric at every point in their domains. -/
theorem metric_isometry_of_killing
    (g : PseudoRiemannianMetric I₀ N)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : N→Type _)) (hmet : g.Compatible D)
    (htor : D.torsion=0) (X : Fld) (hX : ContMDiff I₀ (I₀).tangent ∞ (T% X))
    (hkill : ∀ p u v, g.form p (D X p u) v + g.form p u (D X p v) = 0) (F : NativeMaximalFlow X) {t : ℝ} {p : N}
    (ht : (t,p)∈F.domain) (u v : TangentSpace I₀ p) :
    g.form (F.flow t p) (mfderiv I₀ I₀ (F.flow t) p u) (mfderiv I₀ I₀ (F.flow t) p v) =
      g.form p u v := by
  obtain ⟨U,α,hU,hα,hODE,hcenter,hV⟩ := flow_variation X F p u
  obtain ⟨W,β,hW,hβ,hODE',hcenter',hW'⟩ := flow_variation X F p v
  let J := {s : ℝ | (s,p)∈F.domain}
  let γ := (fun r=>F.flow r p)
  let V (s : ℝ) : TangentSpace I₀ (γ s) := mfderiv I₀ I₀ (F.flow s) p u
  let Z (s : ℝ) : TangentSpace I₀ (γ s) := mfderiv I₀ I₀ (F.flow s) p v
  have hJ : IsOpen J := F.open_domain.preimage (continuous_id.prodMk continuous_const)
  have hOrd : J.OrdConnected := F.interval p
  have hzero : (0:ℝ)∈J := F.zero_mem p
  have hrate (s : ℝ) (hs : s∈J) :
      HasDerivAt (fun r=>g.form (γ r) (V r) (Z r)) 0 s := by
    have hγ := (F.trajectory_smooth p).contMDiffAt (hJ.mem_nhds hs)
    have hVsm := variationField_smoothAt α s ((hα (s,0) (hV s hs).1).contMDiffAt (hU.mem_nhds (hV s hs).1))
    have hZsm := variationField_smoothAt β s ((hβ (s,0) (hW' s hs).1).contMDiffAt (hW.mem_nhds (hW' s hs).1))
    have hVpar := variation_covariant D htor X hX hU α hα hODE s (hV s hs).1
    have hZpar := variation_covariant D htor X hX hW β hβ hODE' s (hW' s hs).1
    rw [hcenter] at hVsm hVpar
    rw [hcenter'] at hZsm hZpar
    have hvEq : (fun r=>(variationField (E:=E) α r : E)) =ᶠ[𝓝 s] fun r=>(V r : E) := by
      filter_upwards [hJ.mem_nhds hs] with r hr
      exact (hV r hr).2
    have hzEq : (fun r=>(variationField (E:=E) β r : E)) =ᶠ[𝓝 s] fun r=>(Z r : E) := by
      filter_upwards [hJ.mem_nhds hs] with r hr
      exact (hW' r hr).2
    have hV' : SmoothAt γ V s := by
      apply hVsm.congr_of_eventuallyEq
      filter_upwards [hvEq] with r hr
      exact congrArg (TotalSpace.mk' E (γ r)) hr.symm
    have hZ' : SmoothAt γ Z s := by
      apply hZsm.congr_of_eventuallyEq
      filter_upwards [hzEq] with r hr
      exact congrArg (TotalSpace.mk' E (γ r)) hr.symm
    have hV0 : alongRate D γ V s = D X (γ s) (V s) := by
      let c := chartAt E (γ s)
      have heq : chartField (chartAt E (γ s)) γ V =ᶠ[𝓝 s]
          chartField (chartAt E (γ s)) γ (variationField (E:=E) α) := by
        filter_upwards [hvEq] with r hr
        unfold chartField
        rw [hr]
      change AtlasChart.field c (deriv (chartField c γ V) s+
        AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (γ s)
          (chartField c γ V s) (chartVelocity c γ s)) (γ s)=D X (γ s) (V s)
      change chartField c γ V =ᶠ[𝓝 s] chartField c γ (variationField (E:=E) α) at heq
      rw [heq.deriv_eq,heq.self_of_nhds]
      have hv := hvEq.self_of_nhds
      change (variationField α s : E) = (V s : E) at hv
      exact hVpar.trans (congrArg (fun w : E => D X (γ s) w) hv)
    have hZ0 : alongRate D γ Z s = D X (γ s) (Z s) := by
      let c := chartAt E (γ s)
      have heq : chartField (chartAt E (γ s)) γ Z =ᶠ[𝓝 s]
          chartField (chartAt E (γ s)) γ (variationField (E:=E) β) := by
        filter_upwards [hzEq] with r hr
        unfold chartField
        rw [hr]
      change AtlasChart.field c (deriv (chartField c γ Z) s+
        AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (γ s)
          (chartField c γ Z s) (chartVelocity c γ s)) (γ s)=D X (γ s) (Z s)
      change chartField c γ Z =ᶠ[𝓝 s] chartField c γ (variationField (E:=E) β) at heq
      rw [heq.deriv_eq,heq.self_of_nhds]
      have hz := hzEq.self_of_nhds
      change (variationField β s : E) = (Z s : E) at hz
      exact hZpar.trans (congrArg (fun w : E => D X (γ s) w) hz)
    have h := metric_along_deriv g D hmet hγ hV' hZ'
    change HasDerivAt (fun r=>g.form (γ r) (V r) (Z r))
      (g.form (γ s) (alongRate D γ V s) (Z s)+g.form (γ s) (V s) (alongRate D γ Z s)) s at h
    rw [hV0,hZ0,hkill] at h
    exact h
  have heq := hJ.is_const_of_deriv_eq_zero hOrd.convex.isPreconnected
    (fun s hs=>(hrate s hs).differentiableAt.differentiableWithinAt)
    (fun s hs=>(hrate s hs).deriv) (show t∈J from ht) hzero
  have hF0 : F.flow 0=id := funext F.initial
  rw [show γ 0=p from F.initial p] at heq
  change g.form (F.flow t p) (mfderiv I₀ I₀ (F.flow t) p u) (mfderiv I₀ I₀ (F.flow t) p v) =
    g.form p (mfderiv I₀ I₀ (F.flow 0) p u) (mfderiv I₀ I₀ (F.flow 0) p v) at heq
  rw [hF0,mfderiv_id] at heq
  exact heq

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] in
/-- An actual maximal flow on a compact boundaryless manifold has
every time in its domain. This is the native compact-escape theorem,
not an assumed complete flow. -/
theorem maximalFlow_domain_univ [CompactSpace N] (X : Fld)
    (F : NativeMaximalFlow X) : F.domain = univ := by
  have ht (p : N) : {t : ℝ | (t,p) ∈ F.domain} = univ := by
    let J := {t : ℝ | (t,p) ∈ F.domain}
    have ho : IsOpen J := F.open_domain.preimage (continuous_id.prodMk continuous_const)
    have hc : IsClosed J := by
      apply isClosed_of_closure_subset
      intro b hb
      by_contra! hn
      let : (𝓝[J] b).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hb
      have he := F.eventually_escape_compact (p := p) (b := b) hn
        (K := (univ : Set N)) isCompact_univ
      have hfalse : ∀ᶠ t in 𝓝[J] b, False := he.mono (fun t ht => ht (mem_univ _))
      obtain ⟨_, h⟩ := hfalse.exists
      exact h
    exact IsClopen.eq_univ ⟨hc,ho⟩ ⟨0,F.zero_mem p⟩
  ext q
  rcases q with ⟨t,p⟩
  change t ∈ {t : ℝ | (t,p) ∈ F.domain} ↔ (t,p) ∈ (univ : Set (ℝ×N))
  rw [ht p]
  simp

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity.BoundaryKillingFlow
