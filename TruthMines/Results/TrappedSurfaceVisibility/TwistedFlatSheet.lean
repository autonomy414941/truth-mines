module

public import TruthMines.Results.TrappedSurfaceVisibility.TwistedFlatAreas
import all TruthMines.Results.TrappedSurfaceVisibility.TwistedFlatAtlas

/-!
# Achronal finite incoming sheet in the flat quotient

All geometry is computed on the actual covering map. In particular the
null generators are affine in every smooth atlas chart, the cut fields
are parallel, and achronality is tested against all true causal lifts,
including those that wind around the glide quotient.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
open TruthMines.Core.Geometry.Lorentzian
open GeodesicExponential GeodesicFlow

namespace TruthMines.Results.TrappedSurfaceVisibility.TwistedFlat

local notation "I₄" => 𝓘(ℝ,V₄)
local notation "I₂" => 𝓘(ℝ,V₂)
local notation "coverProj" => TruthMines.Results.TrappedSurfaceVisibility.TwistedFlat.π

/-- Constant lift velocity of the affine incoming generator. -/
def K : V₄ := WithLp.toLp 2 ![1,-1,0,0]

theorem incoming_affine (y : V₂) (t : ℝ) :
    incomingRaw y t = incomingRaw y 0 + t • K := by
  ext i; fin_cases i <;> simp [incomingRaw,K] <;> ring

theorem incoming_hasDerivAt (y : V₂) (t : ℝ) :
    HasDerivAt (incomingRaw y) K t := by
  have h : HasDerivAt (fun s => incomingRaw y 0+s • K) K t := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const K).const_add (incomingRaw y 0)
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun s => incoming_affine y s)

theorem generator_smooth (x : Torus) :
    ContMDiff 𝓘(ℝ,ℝ) I₄ ∞ (fun t => incoming (x,t)) :=
  incoming_smooth.comp (contMDiff_const.prodMk contMDiff_id)

theorem generator_velocity (x : Torus) (t : ℝ) :
    ∃ g : Deck, curveVelocity (I:=I₄) (fun s => incoming (x,s)) t = deckLinear g K := by
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective x
  change ∃ g : Deck, curveVelocity (I:=I₄) (fun s => incoming (torusProj y,s)) t = deckLinear g K
  simp_rw [incoming_proj]
  obtain ⟨g,hg⟩ := projection_mfderiv (incomingRaw y t)
  refine ⟨g,?_⟩
  have hsm : ContDiff ℝ ∞ (incomingRaw y) := by
    rw [show incomingRaw y = (fun s => incomingRaw y 0+s • K) from funext (incoming_affine y)]
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  unfold curveVelocity
  have hc := mfderiv_comp t (projection_smooth.mdifferentiableAt (by simp))
    (hsm.contMDiff.mdifferentiableAt (by simp))
  change (mfderiv 𝓘(ℝ,ℝ) I₄ (coverProj ∘ incomingRaw y) t) (1:ℝ) = _
  rw [hc]
  have hd : (mfderiv 𝓘(ℝ,ℝ) I₄ (incomingRaw y) t (1:ℝ) : V₄)=K := by
    rw [mfderiv_eq_fderiv]
    exact (incoming_hasDerivAt y t).deriv
  change mfderiv I₄ I₄ coverProj (incomingRaw y t) (mfderiv 𝓘(ℝ,ℝ) I₄ (incomingRaw y) t (1:ℝ)) = _
  rw [hg]
  exact congrArg (deckLinear g) hd

theorem generator_future_null (x : Torus) (t : ℝ) :
    let v := curveVelocity (I:=I₄) (fun s => incoming (x,s)) t
    v≠0 ∧ metric.FutureCausalAt (orientation.field (incoming (x,t))) v ∧
      metric.form (incoming (x,t)) v v=0 := by
  dsimp
  obtain ⟨g,hg⟩ := generator_velocity x t
  rw [hg]
  have ht : (deckLinear g K) 0=1 := by simp [deckLinear_eval,K]
  have hf : flatPair (deckLinear g K) (deckLinear g K)=0 := by
    rw [deck_preserves_pair,flatPair_eval,Fin.sum_univ_three]
    norm_num [K]
  refine ⟨?_, (futureCausal_iff _ _).2 ⟨by rw [hf],by rw [ht]; norm_num⟩,hf⟩
  intro hz
  have h := congrArg (fun v : V₄ => v 0) hz
  rw [ht] at h
  norm_num at h

theorem generator_orthogonal (x : Torus) (t : ℝ) (u : TangentSpace I₂ x) :
    metric.form (incoming (x,t)) (mfderiv I₂ I₄ (cut t) x u)
      (curveVelocity (I:=I₄) (fun s => incoming (x,s)) t)=0 := by
  obtain ⟨g,hg⟩ := generator_velocity x t
  rw [cut_mfderiv,hg]
  change flatPair (incomingLinear u) (deckLinear g K)=0
  rw [flatPair_eval,Fin.sum_univ_three,incomingLinear_eval]
  norm_num [deckLinear_eval,K]

private theorem symbol_zero (p q : Spacetime) (hq : q ∈ (chartAt V₄ p).source)
    (u v : V₄) :
    AtlasChart.connectionSymbol (Module.finBasis ℝ V₄) (chartAt V₄ p) connection q u v=0 := by
  rw [AtlasChart.connectionSymbol_apply _ _ (IsManifold.chart_mem_maximalAtlas p) connection hq,
    chart_connection_zero p q hq,map_zero]

theorem generator_geodesic (x : Torus) :
    IsGeodesicOn connection (fun s => incoming (x,s)) univ := by
  let γ := fun s => incoming (x,s)
  have hsm : ContMDiff 𝓘(ℝ,ℝ) I₄ ∞ γ := generator_smooth x
  refine ⟨hsm.contMDiffOn,?_⟩
  intro c hc t _ ht
  let d := chartAt V₄ (γ t)
  have hd : d ∈ IsManifold.maximalAtlas I₄ ∞ Spacetime := IsManifold.chart_mem_maximalAtlas _
  have hdt : γ t ∈ d.source := mem_chart_source _ _
  obtain ⟨y,hy⟩ := QuotientAddGroup.mk_surjective x
  have hγ : γ = coverProj ∘ incomingRaw y := by
    funext s
    change incoming (x,s)=coverProj (incomingRaw y s)
    rw [← show torusProj y=x from hy,incoming_proj]
  let U := γ ⁻¹' d.source
  have ho : IsOpen U := d.open_source.preimage hsm.continuous
  have hraw : ContDiff ℝ ∞ (incomingRaw y) := by
    rw [show incomingRaw y=(fun s => incomingRaw y 0+s • K) from funext (incoming_affine y)]
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  have hEq : ∀ s ∈ U, coverProj ((d ∘ γ) s)=coverProj (incomingRaw y s) := by
    intro s hs
    change coverProj (d (γ s))=_
    rw [← congrFun (chart_inverse (γ t)) (d (γ s)),d.left_inv hs,congrFun hγ s]
    rfl
  obtain ⟨g,hg⟩ := localLift_eq_deck ho
    (d.continuousOn.comp hsm.continuous.continuousOn (fun _ hs=>hs))
    hraw.continuous.continuousOn hEq hdt
  have hv : chartVelocity d γ =ᶠ[𝓝 t] fun _ => deckLinear g K := by
    filter_upwards [hg.eventuallyEq_nhds,ho.mem_nhds hdt] with s hs hsu
    have hder := chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas hd hsu) (hsm.contMDiffAt (x:=s))
    change HasDerivAt (d ∘ γ) (chartVelocity d γ s) s at hder
    have hder' : HasDerivAt (fun s => act g (incomingRaw y s)) (deckLinear g K) s :=
      (act_hasFDerivAt g (incomingRaw y s)).comp_hasDerivAt s (incoming_hasDerivAt y s)
    exact hder.unique (hder'.congr_of_eventuallyEq hs)
  have hgeo : HasDerivAt (chartVelocity d γ)
      (-AtlasChart.connectionSymbol (Module.finBasis ℝ V₄) d connection (γ t)
        (chartVelocity d γ t) (chartVelocity d γ t)) t := by
    rw [symbol_zero _ _ hdt,neg_zero]
    exact (hasDerivAt_const t (deckLinear g K)).congr_of_eventuallyEq hv
  have h := chart_rate_transfer (Module.finBasis ℝ V₄) d c hd hc connection γ t
    hsm.contMDiffAt hdt ht hgeo
  rw [AtlasChart.connectionSymbol_apply _ _ hc connection ht] at h
  exact h

private theorem chartField_transverse (p : Spacetime) (γ : ℝ → Spacetime)
    (V : (s : ℝ) → TangentSpace I₄ (γ s)) (s : ℝ) (hs : γ s ∈ (chartAt V₄ p).source)
    (hV : EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 4) (V s)=0) :
    chartField (chartAt V₄ p) γ V s = V s := by
  obtain ⟨g,hg⟩ := tangent_triv p (γ s) hs
  unfold chartField
  rw [AtlasConnection.mvfderiv_chart_trivialization p (γ s) hs,hg]
  exact deckLinear_transverse g (V s) hV

private theorem transverse_zero_rate (γ : ℝ → Spacetime) (hγ : ContMDiffAt 𝓘(ℝ,ℝ) I₄ ∞ γ 0)
    (v : V₄) (hv : v 1=0) :
    Jacobi.alongRate connection γ (fun _ => v) 0=0 := by
  let d := chartAt V₄ (γ 0)
  have hd : γ 0 ∈ d.source := mem_chart_source _ _
  have h : chartField d γ (fun _ => v) =ᶠ[𝓝 0] (fun _ => v) := by
    filter_upwards [hγ.continuousAt.preimage_mem_nhds (d.open_source.mem_nhds hd)] with s hs
    exact chartField_transverse (γ 0) γ (fun _ => v) s hs hv
  unfold Jacobi.alongRate
  dsimp only
  rw [h.deriv_eq,deriv_const,symbol_zero _ _ hd,zero_add]
  unfold AtlasChart.field VectorField.mpullback
  exact map_zero _

theorem cut_parallel (x : Torus) (u : TangentSpace I₂ x) :
    Jacobi.alongRate connection (fun τ => incoming (x,τ))
      (fun τ => mfderiv I₂ I₄ (cut τ) x u) 0=0 := by
  simp_rw [cut_mfderiv]
  exact transverse_zero_rate _ (generator_smooth x).contMDiffAt (incomingLinear u)
    (by rw [incomingLinear_eval]; rfl)

/-- Every native orthonormal curve on the central torus has no normal acceleration. -/
theorem source_normal_acceleration (x : Torus) (ν : TangentSpace I₄ (source x))
    (hn : IsFutureNullNormal metric orientation source x ν)
    (γ : ℝ → Torus) (hγ : ContMDiffAt 𝓘(ℝ,ℝ) I₂ ∞ γ 0) (hx : γ 0=x) :
    metric.form (source x) ν
      (Jacobi.alongRate connection (source ∘ γ) (curveVelocity (I:=I₄) (source ∘ γ)) 0)=0 := by
  let η := source ∘ γ
  let V := curveVelocity (I:=I₄) η
  let d := chartAt V₄ (η 0)
  have hη : ContMDiffAt 𝓘(ℝ,ℝ) I₄ ∞ η 0 := source_smooth.contMDiffAt.comp 0 hγ
  have hd : η 0 ∈ d.source := mem_chart_source _ _
  have hVs : ∀ᶠ s in 𝓝 (0:ℝ), EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 4) (V s)=0 ∧ EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 4) (V s)=0 := by
    have hOne : ContMDiffAt 𝓘(ℝ,ℝ) I₂ 1 γ 0 := hγ.of_le (by simp)
    have hγ' := (contMDiffAt_iff_contMDiffAt_nhds (n:=1) (by simp)).1 hOne
    filter_upwards [hγ'] with s hs
    have h := mfderiv_comp s (source_smooth.mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp))
    have he : (V s : V₄) = sourceLinear (mfderiv 𝓘(ℝ,ℝ) I₂ γ s (1:ℝ)) := by
      unfold V η curveVelocity
      rw [h]
      change mfderiv I₂ I₄ source (γ s) (mfderiv 𝓘(ℝ,ℝ) I₂ γ s (1:ℝ)) = _
      rw [source_mfderiv]
      rfl
    rw [he,sourceLinear_eq]
    exact ⟨rfl,rfl⟩

  have hVf : Jacobi.SmoothAt η V 0 := by
    unfold Jacobi.SmoothAt Jacobi.fieldLift
    have h := tangentLift_smoothAt hη
    rw [modelWithCornersSelf_prod] at h
    exact h
  have hloc : ∀ᶠ s in 𝓝 (0:ℝ), (chartField d η V s) 0=0 ∧ (chartField d η V s) 1=0 := by
    filter_upwards [hVs,hη.continuousAt.preimage_mem_nhds (d.open_source.mem_nhds hd)] with s hs hds
    rw [chartField_transverse (η 0) η V s hds hs.2]
    exact hs
  have hsm := Jacobi.chartField_smoothAt d (IsManifold.chart_mem_maximalAtlas (η 0)) hd hVf
  have ha (i : Fin 4) (hi : i=0 ∨ i=1) : deriv (chartField d η V) 0 i=0 := by
    have hder := (EuclideanSpace.proj (𝕜:=ℝ) i).hasFDerivAt.comp_hasDerivAt 0
      (hsm.differentiableAt (by simp)).hasDerivAt
    have he : (fun s=> (chartField d η V s) i)=ᶠ[𝓝 0] (fun _=>0) := by
      filter_upwards [hloc] with s hs
      rcases hi with rfl|rfl
      · exact hs.1
      · exact hs.2
    have h := hder.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq he)
    exact h
  have hrate : EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 4) (Jacobi.alongRate connection η V 0)=0 ∧
      EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 4) (Jacobi.alongRate connection η V 0)=0 := by
    let w := deriv (chartField d η V) 0
    have hf : Jacobi.alongRate connection η V 0=AtlasChart.field d w (η 0) := by
      unfold Jacobi.alongRate
      dsimp only
      rw [symbol_zero _ _ hd,add_zero]
    have hfield := AtlasChart.push_field d (IsManifold.chart_mem_maximalAtlas (η 0)) w hd
    obtain ⟨g,hg⟩ := tangent_triv (η 0) (η 0) hd
    change mvfderiv I₄ (chartAt V₄ (η 0)) (η 0) (AtlasChart.field d w (η 0)) = w at hfield
    rw [AtlasConnection.mvfderiv_chart_trivialization (η 0) (η 0) hd,hg] at hfield
    have hfield' : AtlasChart.field d w (η 0)=w := by
      have hh := congrArg (deckLinear g) hfield
      exact (deckLinear_sq g (AtlasChart.field d w (η 0))).symm.trans
        (hh.trans (deckLinear_transverse g w (ha 1 (Or.inr rfl))))
    rw [hf,hfield']
    exact ⟨ha 0 (Or.inl rfl),ha 1 (Or.inr rfl)⟩
  have hn₂ : EuclideanSpace.proj (𝕜:=ℝ) (2:Fin 4) ν=0 := by
    have h := hn.2.2.2 (axes2 0)
    rw [source_mfderiv] at h
    change flatPair (sourceLinear (axes2 0)) ν=0 at h
    rw [sourceLinear_eq] at h
    rw [flatPair_eval,Fin.sum_univ_three] at h
    norm_num [sourceRaw,axes2,EuclideanSpace.basisFun_apply] at h
    exact h
  have hn₃ : EuclideanSpace.proj (𝕜:=ℝ) (3:Fin 4) ν=0 := by
    have h := hn.2.2.2 (axes2 1)
    rw [source_mfderiv] at h
    change flatPair (sourceLinear (axes2 1)) ν=0 at h
    rw [sourceLinear_eq] at h
    rw [flatPair_eval,Fin.sum_univ_three] at h
    simpa [sourceRaw,axes2,EuclideanSpace.basisFun_apply] using h
  let N : V₄ := ν
  let A : V₄ := Jacobi.alongRate connection η V 0
  change A 0=0 ∧ A 1=0 at hrate
  change N 2=0 at hn₂
  change N 3=0 at hn₃
  change flatPair N A=0
  rw [flatPair_eval,Fin.sum_univ_three]
  change -(N 0*A 0)+(N 1*A 1+N 2*A 2+N 3*A 3)=0
  rw [hrate.1,hrate.2,hn₂,hn₃]
  ring

/-- A compact weakly trapped source with vanishing null expansions. -/
def trappedSource : WeaklyFutureTrappedSurface metric orientation connection Torus where
  ι := source
  smooth_ι := source_smooth
  injective_ι := source_injective
  spacelike := source_spacelike
  nonpos_expansion := by
    intro x ν hn γ₁ γ₂ hγ
    unfold nullExpansionAlongCurves
    rw [source_normal_acceleration x ν hn γ₁ hγ.1 hγ.2.2.1,
      source_normal_acceleration x ν hn γ₂ hγ.2.1 hγ.2.2.2.1]
    norm_num

end TruthMines.Results.TrappedSurfaceVisibility.TwistedFlat
