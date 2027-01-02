/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Lorentzian.Jacobi.MetricRate
public import TruthMines.Core.Geometry.Lorentzian.Jacobi.Variation
public import TruthMines.Core.Geometry.Lorentzian.ManifoldFlow.FundamentalTheorem

/-! # Parameter derivatives of a genuine parallel-field flow

The linearized ordinary equation in any actual smooth atlas chart,
the symmetric connection symbol and the metric covariant product rule
show that the spatial variation is parallel along a parallel-field
flow. No completeness or global product assumption is involved. -/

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

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity.ParallelFlow
variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₂" => 𝓘(ℝ,ℝ×ℝ)
local notation "Fld" => PseudoRiemannianMetric.TangentField I₀ N

/-- An actual smooth two-parameter family of integral curves of a
parallel field has a parallel parameter derivative. -/
theorem variation_parallel
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : N→Type _)) (htor : D.torsion=0)
    (X : Fld) (hX : ContMDiff I₀ (I₀).tangent ∞ (T% X))
    (hpar : ∀ p u,D X p u=0) {U : Set (ℝ×ℝ)} (hU : IsOpen U)
    (α : ℝ×ℝ→N) (hα : ContMDiffOn I₂ I₀ ∞ α U)
    (hODE : ∀ z∈U,mfderiv I₂ I₀ α z (1,0)=X (α z))
    (t : ℝ) (ht : (t,0)∈U) :
    alongRate D (centerCurve α) (variationField α) t=0 := by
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
  rw [hpar,map_zero] at hpD
  apply (AtlasConnection.mvfderiv_chart_isInvertible c hc hp).injective
  rw [map_zero]
  change chartField c γ (alongRate D γ V) t=0
  change deriv (chartField c γ V) t = fderiv ℝ B (c p) (chartField c γ V t) at hrate
  rw [alongRate_chart D c hc hp hγ hV,hrate,hder,hvel]
  change mvfderiv I₀ (AtlasConnection.coordinateVelocity c X) p (V t) +
    AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D p
      (mvfderiv I₀ c p (V t)) (mvfderiv I₀ c p (X p))=0
  rw [AtlasChart.connectionSymbol_symmetric D htor c hc hp]
  exact hpD.symm

variable [T2Space N]

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space N] in
/-- A variation through a prescribed genuine tangent vector at the
starting point is obtained from its actual affine chart curve. -/
theorem flow_variation (X : Fld) (F : NativeMaximalFlow X) (p : N)
    (u : TangentSpace I₀ p) :
    ∃ (U : Set (ℝ×ℝ)) (α : ℝ×ℝ→N),IsOpen U ∧
      ContMDiffOn I₂ I₀ ∞ α U ∧
      (∀ z∈U,mfderiv I₂ I₀ α z (1,0)=X (α z)) ∧
      centerCurve α=(fun r=>F.flow r p) ∧
      ∀ t,(t,p)∈F.domain → (t,0)∈U ∧
        (variationField (E:=E) α t : E)=(mfderiv I₀ I₀ (F.flow t) p u : E) := by
  let c := chartAt E p
  have hc : c∈IsManifold.maximalAtlas I₀ ∞ N := IsManifold.chart_mem_maximalAtlas _
  have hp : p∈c.source := mem_chart_source _ _
  let v : E := mfderiv I₀ I₀ c p u
  let L (s : ℝ) : E := c p+s • v
  let η (s : ℝ) := c.symm (L s)
  let W := L ⁻¹' c.target
  have hL : ContDiff ℝ ∞ L := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hW : IsOpen W := c.open_target.preimage hL.continuous
  have h0W : (0:ℝ)∈W := by
    change c p+(0:ℝ) • v∈c.target
    simpa using c.map_source hp
  have hη : ContMDiffOn 𝓘(ℝ,ℝ) I₀ ∞ η W :=
    (contMDiffOn_symm_of_mem_maximalAtlas hc).comp hL.contMDiff.contMDiffOn (fun _ h=>h)
  have hη0 : η 0=p := by
    change c.symm (c p+(0:ℝ) • v)=p
    simpa using c.left_inv hp
  have hηvel : (mfderiv 𝓘(ℝ,ℝ) I₀ η 0 (1:ℝ) : E)=u := by
    have hcomp : c ∘ η =ᶠ[𝓝 (0:ℝ)] L := by
      filter_upwards [hW.mem_nhds h0W] with s hs
      exact c.right_inv hs
    have hd := mfderiv_comp (0:ℝ)
      ((contMDiffAt_of_mem_maximalAtlas hc (show η 0∈c.source by rw [hη0]; exact hp)).mdifferentiableAt (by simp))
      (((hη 0 h0W).contMDiffAt (hW.mem_nhds h0W)).mdifferentiableAt (by simp))
    rw [hη0] at hd
    have hd' := congrArg (fun T : ℝ→L[ℝ]E=>T 1) (hcomp.mfderiv_eq (I:=𝓘(ℝ,ℝ)) (I':=I₀))
    rw [hd] at hd'
    have hL' : HasDerivAt L v 0 := by
      change HasDerivAt ((fun _ : ℝ=>c p)+(fun y=>y • v)) v 0
      simpa only [zero_add,one_smul,id_eq] using (hasDerivAt_const (0:ℝ) (c p)).add ((hasDerivAt_id (0:ℝ)).smul_const v)
    rw [mfderiv_eq_fderiv,hL'.hasFDerivAt.fderiv] at hd'
    apply (AtlasChart.deriv_invertible c hc hp).injective
    change mfderiv I₀ I₀ c p (mfderiv 𝓘(ℝ,ℝ) I₀ η 0 (1:ℝ)) = (1:ℝ) • v at hd'
    rw [one_smul] at hd'
    exact hd'
  let U₀ : Set (ℝ×ℝ) := univ ×ˢ W
  let Ψ (z : ℝ×ℝ) := (z.1,η z.2)
  have hU₀ : IsOpen U₀ := isOpen_univ.prod hW
  have hΨ : ContMDiffOn I₂ (𝓘(ℝ,ℝ).prod I₀) ∞ Ψ U₀ := by
    have h₁ : ContMDiff I₂ 𝓘(ℝ,ℝ) ∞ Prod.fst := (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contMDiff
    have h₂ : ContMDiff I₂ 𝓘(ℝ,ℝ) ∞ Prod.snd := (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contMDiff
    exact h₁.contMDiffOn.prodMk (hη.comp h₂.contMDiffOn (fun _ h=>h.2))
  let U := U₀ ∩ Ψ ⁻¹' F.domain
  have hU : IsOpen U := hΨ.continuousOn.isOpen_inter_preimage hU₀ F.open_domain
  let α (z : ℝ×ℝ) := F.flow z.1 (η z.2)
  have hα : ContMDiffOn I₂ I₀ ∞ α U :=
    F.smooth.comp (hΨ.mono inter_subset_left) (fun _ h=>h.2)
  have hODE (z : ℝ×ℝ) (hz : z∈U) :
      mfderiv I₂ I₀ α z (1,0)=X (α z) := by
    let l (r : ℝ) := (r,z.2)
    have hl : HasDerivAt l ((1:ℝ),(0:ℝ)) z.1 := (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
    have he := mfderiv_comp z.1 (((hα z hz).contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp))
      hl.differentiableAt.mdifferentiableAt
    -- The preceding composition is the actual time-curve of the flow.
    have hJ : IsOpen {t : ℝ | (t,η z.2)∈F.domain} :=
      F.open_domain.preimage (continuous_id.prodMk continuous_const)
    have hd := (F.integral (η z.2) z.1 hz.2).hasMFDerivAt (hJ.mem_nhds hz.2)
    have hC := congrArg (fun T : ℝ→L[ℝ]E=>T 1) he
    rw [mfderiv_eq_fderiv,hl.hasFDerivAt.fderiv] at hC
    change mfderiv 𝓘(ℝ,ℝ) I₀ (fun r=>F.flow r (η z.2)) z.1 (1:ℝ)=
      mfderiv I₂ I₀ α z ((1:ℝ) • ((1:ℝ),(0:ℝ))) at hC
    rw [one_smul,hd.mfderiv] at hC
    change (1:ℝ) • X (α z)=mfderiv I₂ I₀ α z (1,0) at hC
    simpa using hC.symm
  have hcenter : centerCurve α=(fun r=>F.flow r p) := by
    funext t
    change F.flow t (η 0)=F.flow t p
    rw [hη0]
  refine ⟨U,α,hU,hα,hODE,hcenter,?_⟩
  intro t ht
  have htU : (t,0)∈U := ⟨⟨mem_univ _,h0W⟩,by change (t,η 0)∈F.domain; rwa [hη0]⟩
  refine ⟨htU,?_⟩
  let l (s : ℝ) := (t,s)
  have hl : HasDerivAt l ((0:ℝ),(1:ℝ)) 0 := (hasDerivAt_const (0:ℝ) t).prodMk (hasDerivAt_id (0:ℝ))
  have hoo := ((hα (t,0) htU).contMDiffAt (hU.mem_nhds htU)).mdifferentiableAt (by simp)
  have hm := mfderiv_comp (0:ℝ) hoo hl.differentiableAt.mdifferentiableAt
  have hC := congrArg (fun T : ℝ→L[ℝ]E=>T 1) hm
  rw [mfderiv_eq_fderiv,hl.hasFDerivAt.fderiv] at hC
  change mfderiv 𝓘(ℝ,ℝ) I₀ (F.flow t ∘ η) 0 (1:ℝ)=
    mfderiv I₂ I₀ α (t,0) ((1:ℝ) • ((0:ℝ),(1:ℝ))) at hC
  rw [one_smul] at hC
  have hs : MDifferentiableAt I₀ I₀ (F.flow t) (η 0) := by
    rw [hη0]
    exact (((F.smooth_slice t) p ht).contMDiffAt ((F.open_slice t).mem_nhds ht)).mdifferentiableAt (by simp)
  rw [mfderiv_comp (0:ℝ) hs (((hη 0 h0W).contMDiffAt (hW.mem_nhds h0W)).mdifferentiableAt (by simp))] at hC
  change mfderiv I₀ I₀ (F.flow t) (η 0) (mfderiv 𝓘(ℝ,ℝ) I₀ η 0 (1:ℝ)) =
    variationField (E:=E) α t at hC
  rw [hη0] at hC
  exact hC.symm.trans (congrArg (fun w : E=>mfderiv I₀ I₀ (F.flow t) p w) hηvel)

omit [T2Space N] in
/-- The actual time slices of the smooth flow of a parallel field
preserve the true metric at every point in their domains. -/
theorem metric_isometry
    (g : PseudoRiemannianMetric I₀ N)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : N→Type _)) (hmet : g.Compatible D)
    (htor : D.torsion=0) (X : Fld) (hX : ContMDiff I₀ (I₀).tangent ∞ (T% X))
    (hpar : ∀ p u,D X p u=0) (F : NativeMaximalFlow X) {t : ℝ} {p : N}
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
    have hVpar := variation_parallel D htor X hX hpar hU α hα hODE s (hV s hs).1
    have hZpar := variation_parallel D htor X hX hpar hW β hβ hODE' s (hW' s hs).1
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
    have hV0 : alongRate D γ V s=0 := by
      let c := chartAt E (γ s)
      have heq : chartField (chartAt E (γ s)) γ V =ᶠ[𝓝 s]
          chartField (chartAt E (γ s)) γ (variationField (E:=E) α) := by
        filter_upwards [hvEq] with r hr
        unfold chartField
        rw [hr]
      change AtlasChart.field c (deriv (chartField c γ V) s+
        AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (γ s)
          (chartField c γ V s) (chartVelocity c γ s)) (γ s)=0
      change chartField c γ V =ᶠ[𝓝 s] chartField c γ (variationField (E:=E) α) at heq
      rw [heq.deriv_eq,heq.self_of_nhds]
      exact hVpar
    have hZ0 : alongRate D γ Z s=0 := by
      let c := chartAt E (γ s)
      have heq : chartField (chartAt E (γ s)) γ Z =ᶠ[𝓝 s]
          chartField (chartAt E (γ s)) γ (variationField (E:=E) β) := by
        filter_upwards [hzEq] with r hr
        unfold chartField
        rw [hr]
      change AtlasChart.field c (deriv (chartField c γ Z) s+
        AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (γ s)
          (chartField c γ Z s) (chartVelocity c γ s)) (γ s)=0
      change chartField c γ Z =ᶠ[𝓝 s] chartField c γ (variationField (E:=E) β) at heq
      rw [heq.deriv_eq,heq.self_of_nhds]
      exact hZpar
    have h := metric_along_deriv g D hmet hγ hV' hZ'
    change HasDerivAt (fun r=>g.form (γ r) (V r) (Z r))
      (g.form (γ s) (alongRate D γ V s) (Z s)+g.form (γ s) (V s) (alongRate D γ Z s)) s at h
    rw [hV0,hZ0,map_zero,zero_apply,map_zero,add_zero] at h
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

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity.ParallelFlow
