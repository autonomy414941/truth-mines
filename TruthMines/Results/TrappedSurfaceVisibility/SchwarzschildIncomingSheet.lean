module

public import TruthMines.Results.TrappedSurfaceVisibility.SchwarzschildRadialConnection
public import TruthMines.Results.TrappedSurfaceVisibility.SchwarzschildTortoise
import all TruthMines.Results.TrappedSurfaceVisibility.SchwarzschildCauchy
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Complete incoming radial null sheets anchored on a global Cauchy level

The full sphere is the generator base. The open sheet neighborhood
extends to both sides of its finite parameter interval, before r=0.
Achronality is a statement about all true chronological curves,
proved by strict monotonicity of advanced time along them.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff
open TruthMines.Core.Geometry.Lorentzian
open GeodesicExponential GeodesicFlow

namespace TruthMines.Results.TrappedSurfaceVisibility.Schwarzschild

local notation "I₄" => 𝓘(ℝ,V₄)
local notation "I₂" => 𝓘(ℝ,V₂)
local notation "Isheet" => (ModelWithCorners.prod I₂ 𝓘(ℝ,ℝ))
local notation "axis" => TruthMines.Results.StationaryKillingPrehorizonExclusion.vec4CoordCLM

instance : ConnectedSpace Sphere := by
  apply isConnected_iff_connectedSpace.mp
  apply isConnected_sphere
  · rw [← Module.finrank_eq_rank]
    norm_num
  · norm_num

/-- Globally defined advanced time. -/
def advancedTime (x : V₄) : ℝ := x 0+radius x

theorem advancedTime_hasFDerivAt {x : V₄} (hx : x∈domain) :
    HasFDerivAt advancedTime (axis 0+radialCovector x) x :=
  (axis 0).hasFDerivAt.add (radius_hasFDerivAt hx)

theorem strict_advanced_speed {x w : V₄} (hx : x∈domain) (h₁ : metricForm x w w<0)
    (h₂ : 0<w 0) : 0<w 0+radialCovector x w := by
  have hsq := radialCovector_sq_le hx w
  rw [metricForm_eval] at h₁
  have hp : 0≤(radius x)⁻¹*(w 0+radialCovector x w)*(w 0+radialCovector x w) := by
    rw [mul_assoc]
    exact mul_nonneg (inv_nonneg.mpr (radius_pos hx).le) (mul_self_nonneg _)
  have hs : (radialCovector x w)^2<(w 0)^2 := by
    simp_rw [pow_two] at hsq ⊢
    linarith
  have h := abs_lt_of_sq_lt_sq hs h₂.le
  linarith [(abs_lt.mp h).1]

private theorem advanced_piece_strict {p q : domain} (c : SmoothCurvePiece I₄ p q)
    (hc : c.IsFutureTimelike orientation) : advancedTime p.val<advancedTime q.val := by
  let u : ℝ→V₄ := fun s=>(c.curve s).val
  let w := deriv u
  have hd (s : ℝ) (hs : s∈Icc c.start c.finish) : HasDerivAt u (w s) s := by
    have h := (TruthMines.Results.StationaryKillingPrehorizonExclusion.openSpacetime4_sub_val_smooth
      domain (c.curve s)).comp s (c.smooth s hs)
    exact (h.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have hv (s : ℝ) (hs : s∈Icc c.start c.finish) :
      metricForm (u s) (w s) (w s)<0 ∧ 0<w s 0 := by
    have h := (futureCausal_nonzero_iff (c.curve s) (curveVelocity (I:=I₄) c.curve s)).1
      (hc.isFutureCausal s hs)
    have he := TruthMines.Results.StationaryKillingPrehorizonExclusion.openSpacetime4_curveVelocity_eq_deriv
      domain (c.smooth s hs)
    rw [he] at h
    have ht := (hc.2 s hs).1
    change metric.form (c.curve s) (curveVelocity (I:=I₄) c.curve s)
      (curveVelocity (I:=I₄) c.curve s)<0 at ht
    rw [metric_eval,he] at ht
    exact ⟨ht,h.2⟩
  have hA (s : ℝ) (hs : s∈Icc c.start c.finish) :
      HasDerivAt (fun s=>advancedTime (u s)) (w s 0+radialCovector (u s) (w s)) s := by
    have h := (advancedTime_hasFDerivAt (c.curve s).property).comp_hasDerivAt s (hd s hs)
    exact h
  have h := deriv_lt_piece c.ordered _ hA (fun s hs=>strict_advanced_speed
    (c.curve s).property (hv s hs).1 (hv s hs).2)
  simpa [u,c.start_eq,c.finish_eq] using h

theorem advanced_chronological_strict {p q : domain} (h : orientation.Chronological p q) :
    advancedTime p.val < advancedTime q.val := by
  induction h with
  | single h => obtain ⟨c,hc⟩ := h; exact advanced_piece_strict c hc
  | tail _ h ih => obtain ⟨c,hc⟩ := h; exact lt_trans ih (advanced_piece_strict c hc)

/-- A literal affine radial null congruence; outside its positive-radius
parameter range the total map is filled by a fixed regular sphere. -/
def incoming (v r₀ : ℝ) (p : Sphere×ℝ) : domain :=
  if h : 0<r₀-p.2 then sphereAt (v-(r₀-p.2)) (r₀-p.2) h p.1
  else sphereAt 0 1 (by norm_num) p.1

theorem incoming_eq (v r₀ : ℝ) (p : Sphere×ℝ) (h : 0<r₀-p.2) :
    incoming v r₀ p=sphereAt (v-(r₀-p.2)) (r₀-p.2) h p.1 := by simp [incoming,h]

private theorem incoming_raw_smooth (v r₀ : ℝ) :
    ContMDiff Isheet I₄ ∞
      (fun p : Sphere×ℝ=>eventsRaw (v-(r₀-p.2)) (r₀-p.2) p.1) := by
  have hR : ContMDiff Isheet 𝓘(ℝ,ℝ) ∞ (fun p : Sphere×ℝ=>r₀-p.2) :=
    contMDiff_const.sub contMDiff_snd
  have hS : ContMDiff Isheet I₄ ∞ (fun p : Sphere×ℝ=>spatialInsert p.1.val) :=
    spatialInsert.contDiff.contMDiff.comp ((contMDiff_coe_sphere :
      ContMDiff I₂ 𝓘(ℝ,V₃) ∞ (Subtype.val : Sphere→V₃)).comp contMDiff_fst)
  unfold eventsRaw
  exact (contMDiff_const.sub hR).smul contMDiff_const |>.add (hR.smul hS)

theorem incoming_smoothAt (v r₀ : ℝ) (p : Sphere×ℝ) (hp : 0<r₀-p.2) :
    ContMDiffAt Isheet I₄ ∞ (incoming v r₀) p := by
  have h : ContMDiffAt Isheet I₄ ∞ (fun q : Sphere×ℝ=>(incoming v r₀ q).val) p := by
    apply (incoming_raw_smooth v r₀).contMDiffAt.congr_of_eventuallyEq
    filter_upwards [((isOpen_lt continuous_const (continuous_const.sub continuous_snd)).mem_nhds hp)] with q hq
    rw [incoming_eq v r₀ q hq]
    rfl
  rw [contMDiffAt_iff] at h ⊢
  refine ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.mpr h.1,?_⟩
  simpa [Function.comp_def,extChartAt,TopologicalSpace.Opens.chartAt_eq] using h.2

theorem incoming_cut_mfderiv (v r₀ τ : ℝ) (h : 0<r₀-τ) (y : Sphere) :
    mfderiv I₂ I₄ (fun z=>incoming v r₀ (z,τ)) y =
      ((r₀-τ) • spatialInsert).comp (sphereTangent y) := by
  rw [show (fun z=>incoming v r₀ (z,τ))=sphereAt (v-(r₀-τ)) (r₀-τ) h from
    funext fun z=>incoming_eq v r₀ (z,τ) h,sphereAt_mfderiv]

theorem incoming_generator_smoothAt (v r₀ : ℝ) (y : Sphere) (τ : ℝ) (h : 0<r₀-τ) :
    ContMDiffAt 𝓘(ℝ,ℝ) I₄ ∞ (fun s=>incoming v r₀ (y,s)) τ :=
  (incoming_smoothAt v r₀ (y,τ) h).comp τ (contMDiffAt_const.prodMk contMDiffAt_id)

theorem incoming_velocity (v r₀ : ℝ) (y : Sphere) (τ : ℝ) (h : 0<r₀-τ) :
    curveVelocity (I:=I₄) (fun s=>incoming v r₀ (y,s)) τ =
      Kraw (incoming v r₀ (y,τ)).val := by
  let k : V₄ := EuclideanSpace.single 0 1-spatialInsert y.val
  have hl : HasDerivAt (fun s : ℝ=> eventsRaw (v-(r₀-s)) (r₀-s) y) k τ := by
    have h₀ := (hasDerivAt_const τ v).sub ((hasDerivAt_const τ r₀).sub (hasDerivAt_id τ))
    have h₁ := (hasDerivAt_const τ r₀).sub (hasDerivAt_id τ)
    have h := (h₀.smul_const (EuclideanSpace.single (0:Fin 4) (1:ℝ))).add (h₁.smul_const (spatialInsert y.val))
    convert h using 1
    · rfl
    · simp [k,sub_eq_add_neg]
  have hloc : (fun s=> (incoming v r₀ (y,s)).val)=ᶠ[𝓝 τ]
      (fun s=> eventsRaw (v-(r₀-s)) (r₀-s) y) := by
    filter_upwards [(isOpen_lt continuous_const (continuous_const.sub continuous_id)).mem_nhds h] with s hs
    rw [incoming_eq v r₀ (y,s) hs]
    rfl
  have hd := (hl.congr_of_eventuallyEq hloc).deriv
  have he := TruthMines.Results.StationaryKillingPrehorizonExclusion.openSpacetime4_curveVelocity_eq_deriv
    domain (incoming_generator_smoothAt v r₀ y τ h)
  rw [hd] at he
  have hk : k=Kraw (incoming v r₀ (y,τ)).val := by
    rw [incoming_eq v r₀ (y,τ) h]
    ext i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [k,spatialInsert_zero,PiLp.single_apply]
    · simp [k,spatialInsert_succ,Kraw_sp,radial_point_dir,PiLp.single_apply]
  exact he.trans hk

theorem incoming_future_null (v r₀ : ℝ) (y : Sphere) (τ : ℝ) (h : 0<r₀-τ) :
    let k := curveVelocity (I:=I₄) (fun s=>incoming v r₀ (y,s)) τ
    k≠0 ∧ metric.FutureCausalAt (orientation.field (incoming v r₀ (y,τ))) k ∧
      metric.form (incoming v r₀ (y,τ)) k k=0 := by
  dsimp
  rw [incoming_velocity v r₀ y τ h]
  let p := incoming v r₀ (y,τ)
  have he : metricForm p.val (Kraw p.val) (Kraw p.val)=0 := by
    rw [metricForm_K _ p.property,Kraw_t,radialCovector_K p.property]
    ring
  have hh := (futureCausal_nonzero_iff p (Kraw p.val)).2 ⟨he.le,by simp⟩
  exact ⟨hh.2,hh.1,by rw [metric_eval]; exact he⟩

theorem incoming_geodesic (v r₀ : ℝ) (y : Sphere) (J : Set ℝ) (hJ : ∀ τ∈J, 0<r₀-τ) :
    IsGeodesicOn connection (fun s=>incoming v r₀ (y,s)) J := by
  let γ := fun s=>incoming v r₀ (y,s)
  refine ⟨fun τ hτ=>(incoming_generator_smoothAt v r₀ y τ (hJ τ hτ)).contMDiffWithinAt,?_⟩
  intro c hc τ hτ hcτ
  let d := chartAt V₄ (γ τ)
  have hdτ : γ τ∈d.source := mem_chart_source _ _
  have hd : d ∈ IsManifold.maximalAtlas I₄ ∞ domain := IsManifold.chart_mem_maximalAtlas (γ τ)
  let k : V₄ := EuclideanSpace.single 0 1-spatialInsert y.val
  have hlocal : chartVelocity d γ =ᶠ[𝓝 τ] fun _=>k := by
    filter_upwards [(isOpen_lt continuous_const (continuous_const.sub continuous_id)).mem_nhds (hJ τ hτ)] with s hs
    unfold chartVelocity
    rw [coordinate_chart_deriv,incoming_velocity v r₀ y s hs,incoming_eq v r₀ (y,s) hs]
    change Kraw (sphereAt (v-(r₀-s)) (r₀-s) hs y).val=k
    ext i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [k,spatialInsert_zero,PiLp.single_apply]
    · simp [k,spatialInsert_succ,radial_point_dir,PiLp.single_apply]
  have hg : HasDerivAt (chartVelocity d γ)
      (-AtlasChart.connectionSymbol (Module.finBasis ℝ V₄) d connection (γ τ)
        (chartVelocity d γ τ) (chartVelocity d γ τ)) τ := by
    rw [AtlasChart.connectionSymbol_apply _ _ hd connection hdτ,coordinate_chart_deriv,
      coordinate_field]
    have hK : chartVelocity d γ τ=Kraw (γ τ).val := by
      unfold chartVelocity
      rw [coordinate_chart_deriv,incoming_velocity v r₀ y τ (hJ τ hτ)]
      rfl
    rw [hK,chart_radial_KK,map_zero,neg_zero]
    exact (hasDerivAt_const τ k).congr_of_eventuallyEq hlocal
  have he := chart_rate_transfer (Module.finBasis ℝ V₄) d c hd hc connection γ τ
    (incoming_generator_smoothAt v r₀ y τ (hJ τ hτ)) hdτ hcτ hg
  rw [AtlasChart.connectionSymbol_apply _ _ hc connection hcτ] at he
  exact he

theorem incoming_orthogonal (v r₀ : ℝ) (y : Sphere) (τ : ℝ) (h : 0<r₀-τ)
    (u : TangentSpace I₂ y) :
    metric.form (incoming v r₀ (y,τ)) (mfderiv I₂ I₄ (fun z=>incoming v r₀ (z,τ)) y u)
      (curveVelocity (I:=I₄) (fun s=>incoming v r₀ (y,s)) τ)=0 := by
  rw [incoming_velocity v r₀ y τ h,metric.toPseudoRiemannianMetric.symmetric,metric_eval,metricForm_K _ (incoming v r₀ (y,τ)).property]
  have he : (fun z=>incoming v r₀ (z,τ))=sphereAt (v-(r₀-τ)) (r₀-τ) h :=
    funext fun z=>incoming_eq v r₀ (z,τ) h
  rw [he,incoming_eq v r₀ (y,τ) h,sphereAt_tangent_radial]
  have htime : (mfderiv I₂ I₄ (sphereAt (v-(r₀-τ)) (r₀-τ) h) y u : V₄).ofLp 0=0 :=
    sphereAt_tangent_time _ _ h y u
  rw [htime]
  ring

/-- Initial cut field has the ordinary derivative −d(direction), and
its covariant tangent contraction has no extra Christoffel term. -/
theorem incoming_initial_rate (v r₀ : ℝ) (hr₀ : 0<r₀) (y : Sphere) (u : TangentSpace I₂ y) :
    let V := fun τ => mfderiv I₂ I₄ (fun z=>incoming v r₀ (z,τ)) y u
    metric.form (incoming v r₀ (y,0)) (V 0)
      (Jacobi.alongRate connection (fun τ=>incoming v r₀ (y,τ)) V 0) =
        -(1/r₀)*metric.form (incoming v r₀ (y,0)) (V 0) (V 0) := by
  dsimp only
  let γ := fun τ=>incoming v r₀ (y,τ)
  let V := fun τ=>mfderiv I₂ I₄ (fun z=>incoming v r₀ (z,τ)) y u
  let a := spatialInsert (sphereTangent y u)
  let p := γ 0
  let e := chartAt V₄ p
  let W : V₄ := V 0
  have hp : p∈e.source := mem_chart_source _ _
  have hV (τ : ℝ) (h : 0<r₀-τ) : (show V₄ from V τ) = (r₀-τ) • a := by
    unfold V
    rw [incoming_cut_mfderiv v r₀ τ h y]
    rfl
  have h0 : 0<r₀-(0:ℝ) := by simpa using hr₀
  have hW : W=r₀ • a := by simpa only [sub_zero] using hV 0 h0
  have he : chartField e γ V =ᶠ[𝓝 (0:ℝ)] fun s=>(r₀-s) • a := by
    filter_upwards [(isOpen_lt continuous_const (continuous_const.sub continuous_id)).mem_nhds h0] with s hs
    unfold chartField
    rw [coordinate_chart_deriv]
    exact hV s hs
  have hD : deriv (chartField e γ V) 0= -a := by
    rw [he.deriv_eq]
    have h := ((hasDerivAt_const (0:ℝ) r₀).sub (hasDerivAt_id 0)).smul_const a
    simpa [id_eq,neg_one_smul] using h.deriv
  have hvel : chartVelocity e γ 0=Kraw p.val := by
    unfold chartVelocity
    rw [coordinate_chart_deriv,incoming_velocity v r₀ y 0 h0]
    rfl
  have hW0 : W 0=0 := by rw [hW]; simp [a,spatialInsert_zero]
  have hWR : radialCovector p.val W=0 := by
    have h := sphereAt_tangent_radial (v-(r₀-0)) (r₀-0) h0 y u
    change radialCovector (sphereAt (v-(r₀-0)) (r₀-0) h0 y).val _=0 at h
    change radialCovector (incoming v r₀ (y,0)).val (V 0)=0
    rw [incoming_eq v r₀ (y,0) h0]
    unfold V
    rw [incoming_cut_mfderiv v r₀ 0 h0 y,← sphereAt_mfderiv]
    exact h
  have hΓ : metric.form p W (connection (AtlasChart.field e W) p (Kraw p.val))=0 := by
    have h := AtlasChart.koszul e (IsManifold.chart_mem_maximalAtlas p)
      metric.toPseudoRiemannianMetric connection connection_compatible connection_torsion hp
      (Kraw p.val) W W
    rw [coordinate_metric_rate,coordinate_metric_rate,coordinate_metric_rate] at h
    have heq : (fun x=>metricForm x W (Kraw p.val)) =
        (fun x=>metricForm x (Kraw p.val) W) := by
      funext x
      rw [metricForm_eval,metricForm_eval]
      have hsum : (∑ i : Fin 3, W i.succ*Kraw p.val i.succ)=
          ∑ i : Fin 3,Kraw p.val i.succ*W i.succ := by simp [mul_comm]
      rw [hsum]
      ring
    rw [heq] at h
    rw [metricForm_angular_rate p.property (Kraw p.val) W W hW0 hWR,hW0,hWR,add_zero,mul_zero,
      zero_add,sub_self,coordinate_field,coordinate_field] at h
    have hs := metric.toPseudoRiemannianMetric.symmetric p W
      (connection (AtlasChart.field e W) p (Kraw p.val))
    rw [hs]
    linarith
  have hrate : (show V₄ from Jacobi.alongRate connection γ V 0) =
      (-a) + (show V₄ from connection (AtlasChart.field e W) p (Kraw p.val)) := by
    unfold Jacobi.alongRate
    dsimp only
    rw [hD,show chartField e γ V 0=W from by unfold chartField; rw [coordinate_chart_deriv]; rfl,hvel,
      AtlasChart.connectionSymbol_apply _ _ (IsManifold.chart_mem_maximalAtlas p) connection hp,
      coordinate_chart_deriv,coordinate_field,coordinate_field]
    rfl
  have he := congrArg (fun X : V₄=>metric.form p W X) hrate
  change metric.form p W (Jacobi.alongRate connection γ V 0)=_
  apply he.trans
  rw [map_add,hΓ,add_zero,map_neg]
  have hwa : a=(r₀⁻¹) • W := by rw [hW,smul_smul,inv_mul_cancel₀ hr₀.ne',one_smul]
  rw [hwa,map_smul,smul_eq_mul,one_div]
  ring

/-- Open slab for a finite radial incoming sheet ending at positive radius. -/
def radialSheetOpen (r₀ r₁ : ℝ) : Set (Sphere×ℝ) :=
  Prod.snd ⁻¹' Ioo (-1:ℝ) (r₀-r₁/2)

theorem radialSheetOpen_pos {r₀ r₁ : ℝ} (hr₁ : 0<r₁) (p : Sphere×ℝ)
    (hp : p∈radialSheetOpen r₀ r₁) : 0<r₀-p.2 := by
  change -1<p.2 ∧ p.2<r₀-r₁/2 at hp
  linarith [hp.2]

theorem incoming_injOn (v r₀ : ℝ) :
    InjOn (incoming v r₀) {p : Sphere×ℝ | 0<r₀-p.2} := by
  rintro ⟨y,t⟩ ht ⟨z,s⟩ hs he
  change 0<r₀-t at ht
  change 0<r₀-s at hs
  rw [incoming_eq v r₀ (y,t) ht,incoming_eq v r₀ (z,s) hs] at he
  have ht' : t=s := by
    have h := congrArg (fun p : domain=>p.val 0) he
    change eventsRaw (v-(r₀-t)) (r₀-t) y 0=eventsRaw (v-(r₀-s)) (r₀-s) z 0 at h
    simp only [eventsRaw_t] at h
    linarith
  subst s
  exact Prod.ext (sphereAt_injective (v-(r₀-t)) (r₀-t) ht he) rfl

theorem radialSheet_embedding (v r₀ r₁ : ℝ) (hr₁ : 0<r₁) :
    Topology.IsEmbedding ((radialSheetOpen r₀ r₁).domRestrict (incoming v r₀)) := by
  let C : Set (Sphere×ℝ) := univ ×ˢ Icc (-1:ℝ) (r₀-r₁/2)
  have hc : IsCompact C := isCompact_univ.prod isCompact_Icc
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hc
  have hsub : radialSheetOpen r₀ r₁ ⊆ C := by
    intro p hp
    exact ⟨mem_univ _,hp.1.le,hp.2.le⟩
  have hpos (p : C) : 0<r₀-p.val.2 := by linarith [p.property.2.2]
  have hcont : ContinuousOn (incoming v r₀) C := by
    intro p hp
    exact (incoming_smoothAt v r₀ p (hpos ⟨p,hp⟩)).continuousAt.continuousWithinAt
  have hinj : Function.Injective (C.domRestrict (incoming v r₀)) := by
    intro p q he
    exact Subtype.ext (incoming_injOn v r₀ (hpos p) (hpos q) he)
  have hC := (continuousOn_iff_continuous_restrict.mp hcont).isClosedEmbedding hinj
  exact hC.isEmbedding.comp (Topology.IsEmbedding.inclusion hsub)

theorem incoming_advanced (v r₀ : ℝ) (p : Sphere×ℝ) (h : 0<r₀-p.2) :
    advancedTime (incoming v r₀ p).val=v := by
  rw [incoming_eq v r₀ p h]
  unfold advancedTime
  change eventsRaw (v-(r₀-p.2)) (r₀-p.2) p.1 0+
    radius (eventsRaw (v-(r₀-p.2)) (r₀-p.2) p.1)=v
  rw [eventsRaw_t,radial_point_radius _ _ _ h]
  ring

/-- The incoming sheet for the selected compact outer cut, anchored at
the same global Cauchy level for all choices of retarded cut. -/
def cauchySheet (n : ℕ) (u : ℝ)
    (hu : u∈Icc (-Real.sqrt (stripR n)) (Real.sqrt (stripR n))) :
    CauchyIncomingNullSheet metric orientation connection cauchySection Sphere where
  U_sheet := radialSheetOpen (anchorRadius n) (exteriorRadius ((2*stripR n-u)/2))
  isOpen_U := isOpen_Ioo.preimage continuous_snd
  τ_end := fun _=>anchorRadius n-exteriorRadius ((2*stripR n-u)/2)
  smooth_τ := contMDiff_const
  nonneg_τ := fun _=>(sub_nonneg.mpr (strip_cut_before_anchor n u hu).le)
  domain_sub := by
    intro p hp
    change 0≤p.2 ∧ p.2≤anchorRadius n-exteriorRadius ((2*stripR n-u)/2) at hp
    exact ⟨by linarith [hp.1],by linarith [hp.2,exteriorRadius_gt_one ((2*stripR n-u)/2)]⟩
  Φ := incoming (2*stripR n) (anchorRadius n)
  smooth_Φ := fun p hp=>(incoming_smoothAt _ _ p (radialSheetOpen_pos
    (lt_trans zero_lt_one (exteriorRadius_gt_one _)) p hp)).contMDiffWithinAt
  isEmbedding_Φ := radialSheet_embedding _ _ _ (lt_trans zero_lt_one (exteriorRadius_gt_one _))
  spacelike_cuts := by
    intro p hp w hw
    have h := radialSheetOpen_pos (lt_trans zero_lt_one (exteriorRadius_gt_one _)) p hp
    have he : (fun z=>incoming (2*stripR n) (anchorRadius n) (z,p.2)) =
      sphereAt (2*stripR n-(anchorRadius n-p.2)) (anchorRadius n-p.2) h :=
      funext fun z=>incoming_eq _ _ (z,p.2) h
    rw [he,incoming_eq _ _ p h]
    exact sphereAt_spacelike _ _ h p.1 w hw
  null_geodesic := fun y=>incoming_geodesic _ _ y _ (fun τ hτ=>radialSheetOpen_pos
    (lt_trans zero_lt_one (exteriorRadius_gt_one _)) (y,τ) hτ)
  future_null_vel := fun p hp=>incoming_future_null _ _ p.1 p.2 (radialSheetOpen_pos
    (lt_trans zero_lt_one (exteriorRadius_gt_one _)) p hp)
  orthogonal_cuts := fun p hp=>incoming_orthogonal _ _ p.1 p.2 (radialSheetOpen_pos
    (lt_trans zero_lt_one (exteriorRadius_gt_one _)) p hp)
  achronal := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ h
    have he := advanced_chronological_strict h
    have hp' : 0<anchorRadius n-p.2 := by
      change 0≤p.2 ∧ p.2≤anchorRadius n-exteriorRadius ((2*stripR n-u)/2) at hp
      linarith [hp.2,exteriorRadius_gt_one ((2*stripR n-u)/2)]
    have hq' : 0<anchorRadius n-q.2 := by
      change 0≤q.2 ∧ q.2≤anchorRadius n-exteriorRadius ((2*stripR n-u)/2) at hq
      linarith [hq.2,exteriorRadius_gt_one ((2*stripR n-u)/2)]
    rw [incoming_advanced _ _ p hp',incoming_advanced _ _ q hq'] at he
    exact (lt_irrefl _ he)
  start_on_cauchy := by
    intro y
    have hp : 0<anchorRadius n-0 := by linarith [anchorRadius_ge n]
    rw [incoming_eq _ _ (y,0) hp]
    change sectionTime (eventsRaw (2*stripR n-(anchorRadius n-0)) (anchorRadius n-0) y)=0
    unfold sectionTime
    rw [eventsRaw_t,radial_point_radius _ _ _ hp,sub_zero,stripR]
    ring
  nonpos_initial_expansion := by
    intro y u₁ u₂
    dsimp only
    intro h₁ h₂ _
    have hp : 0<anchorRadius n := by linarith [anchorRadius_ge n]
    rw [incoming_initial_rate _ _ hp y u₁,incoming_initial_rate _ _ hp y u₂,h₁,h₂]
    linarith [div_pos zero_lt_one hp]

end TruthMines.Results.TrappedSurfaceVisibility.Schwarzschild
