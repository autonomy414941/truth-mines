/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticRoundPolar
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The actual antipodal geodesic point and reverse initial directions

The sine angular Jacobi field vanishes at the genuine radius
π/√K. All directions therefore arrive at one point. At that point
the native covariant cosine derivative gives the derivative of the
actual reversed initial directions in its single tangent fiber.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Jacobi
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
open TruthMines.Core.Geometry.Lorentzian.MGHD

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity.RoundJacobi

variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace N] [T2Space N] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,E × E)
local notation "I₂" => 𝓘(ℝ,ℝ × ℝ)
local notation "TM" => TangentBundle I₀ N
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- A smooth native real curve with zero actual velocity is constant. -/
theorem curve_const_of_velocity_zero {γ : ℝ → N}
    (hγ : ContMDiff 𝓘(ℝ,ℝ) I₀ ∞ γ)
    (hz : ∀ t, (curveVelocity (I:=I₀) γ t : E)=0) :
    ∀ t, γ t=γ 0 := by
  let S : Set ℝ := {t | γ t=γ 0}
  have hS : IsClosed S := isClosed_eq hγ.continuous continuous_const
  have oS : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    let c := chartAt E (γ t)
    have hc : c∈IsManifold.maximalAtlas I₀ ∞ N := IsManifold.chart_mem_maximalAtlas _
    have hp : γ t∈c.source := mem_chart_source _ _
    obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp
      (hγ.continuous.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hp))
    have hd (s : ℝ) (hs : s∈Metric.ball t r) : HasDerivAt (fun s => c (γ s)) 0 s := by
      have hh := chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas hc (hB hs))
        (hγ.contMDiffAt (x:=s))
      change HasDerivAt (fun s => c (γ s))
        (mvfderiv I₀ c (γ s) (curveVelocity (I:=I₀) γ s)) s at hh
      rw [hz s,map_zero] at hh
      exact hh
    have hconst (s : ℝ) (hs : s∈Metric.ball t r) : c (γ s) = c (γ t) :=
      Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t r).isPreconnected
        (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => (hd s hs).deriv) hs (Metric.mem_ball_self hr)
    apply mem_of_superset (Metric.ball_mem_nhds t hr)
    intro s hs
    exact (c.injOn (hB hs) hp (hconst s hs)).trans ht
  have h := IsClopen.eq_univ ⟨hS,oS⟩ ⟨0,rfl⟩
  intro t
  have ht : t∈S := by rw [h]; exact mem_univ _
  exact ht

variable {g : PseudoRiemannianMetric 𝓘(ℝ,E) N}
variable {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : N → Type _)}
variable {hreg : ∀ U : Set N, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U}
variable {p : N} {K : ℝ} (A : PolarFamily g D hreg p K)

def roundAntipodalTime (K : ℝ) : ℝ := Real.pi/Real.sqrt K

def PolarFamily.south : N := A.map (roundAntipodalTime K,0)

def PolarFamily.backDirection (θ : ℝ) : E :=
  -(curveVelocity (I:=I₀) (A.central θ) (roundAntipodalTime K) : E)

include A in
theorem PolarFamily.antipodal_angle :
    Real.sqrt K * roundAntipodalTime K = Real.pi := by
  unfold roundAntipodalTime
  field_simp [(Real.sqrt_pos.2 A.positiveK).ne']

theorem PolarFamily.angular_at_south (θ : ℝ) :
    A.angular θ (roundAntipodalTime K)=0 := by
  obtain ⟨P,_,_,_,_,hW,_⟩ := A.angular_jacobi θ
  rw [hW,A.antipodal_angle,Real.sin_pi,mul_zero,zero_smul]

theorem PolarFamily.south_eq (θ : ℝ) :
    A.map (roundAntipodalTime K,θ)=A.south := by
  let t := roundAntipodalTime K
  let γ := fun s : ℝ => A.map (t,s)
  have hγ : ContMDiff 𝓘(ℝ,ℝ) I₀ ∞ γ :=
    A.map_smooth.comp (contDiff_const.prodMk contDiff_id).contMDiff
  apply curve_const_of_velocity_zero hγ _ θ
  intro s
  have e : (curveVelocity (I:=I₀) γ s : E) = A.angular s t := by
    rw [A.angular_diff]
    have hl : HasDerivAt (fun z : ℝ => (t,z)) ((0:ℝ),(1:ℝ)) s :=
      (hasDerivAt_const s t).prodMk (hasDerivAt_id s)
    have hm := mfderiv_comp s (A.map_smooth.contMDiffAt.mdifferentiableAt (by simp))
      hl.differentiableAt.mdifferentiableAt
    have dline : (mfderiv 𝓘(ℝ,ℝ) I₂ (fun z : ℝ=>(t,z)) s (1:ℝ) : ℝ × ℝ)= (0,1) := by
      rw [mfderiv_eq_fderiv,hl.hasFDerivAt.fderiv]
      change (1:ℝ) • ((0:ℝ),(1:ℝ)) = _
      exact one_smul ℝ _
    change (mfderiv 𝓘(ℝ,ℝ) I₀ γ s (1:ℝ) : E) = _
    rw [show γ=A.map ∘ (fun z : ℝ=>(t,z)) from rfl,hm]
    change (mfderiv I₂ I₀ A.map (t,s) (mfderiv 𝓘(ℝ,ℝ) I₂ (fun z : ℝ=>(t,z)) s (1:ℝ)) : E) = _
    rw [dline]
  exact e.trans (A.angular_at_south s)

theorem PolarFamily.central_south (θ : ℝ) :
    A.central θ (roundAntipodalTime K)=A.south :=
  (A.central_eq_map θ _).trans (A.south_eq θ)

theorem PolarFamily.timeLift_shifted (θ : ℝ) (z : ℝ × ℝ) :
    timeLift (E:=E) (A.shifted θ) z = timeLift (E:=E) A.map (z.1,θ+z.2) := by
  have sm : ContMDiffAt I₂ I₀ ∞ (A.shifted θ) z :=
    (A.shifted_variation θ).2.1.contMDiffAt (isOpen_univ.mem_nhds (mem_univ z))
  have sm' : ContMDiffAt I₂ I₀ ∞ A.map (z.1,θ+z.2) := A.map_smooth.contMDiffAt
  rw [show z=(z.1,z.2) from rfl,timeLift_eq _ _ _ sm,timeLift_eq _ _ _ sm']
  rfl

theorem PolarFamily.backDirection_chart (θ : ℝ) :
    let u : TM := TotalSpace.mk' E A.south 0
    let c := chartAt E A.south
    (chartAt (E × E) u (timeLift (E:=E) A.map (roundAntipodalTime K,θ))).2 =
      -(mvfderiv I₀ c A.south (A.backDirection θ) : E) := by
  let u : TM := TotalSpace.mk' E A.south 0
  let c := chartAt E A.south
  let t := roundAntipodalTime K
  have hs : (timeLift (E:=E) A.map (t,θ)).1∈c.source := by
    change A.map (t,θ)∈c.source
    rw [A.south_eq]
    exact mem_chart_source _ _
  have h := congrArg Prod.snd (tangent_chart_formula u (timeLift (E:=E) A.map (t,θ)) hs)
  have hv : ((timeLift (E:=E) A.map (t,θ)).2:E) = -(A.backDirection θ) := by
    rw [timeLift_eq _ _ _ A.map_smooth.contMDiffAt]
    change (curveVelocity (I:=I₀) (fun r=>A.map (r,θ)) t:E) = _
    rw [show (fun r=>A.map (r,θ))=A.central θ from funext fun r=>(A.central_eq_map θ r).symm]
    simp [PolarFamily.backDirection,t]
  change (chartAt (E × E) u (timeLift (E:=E) A.map (t,θ))).2 =
    -(mvfderiv I₀ c A.south (A.backDirection θ) : E)
  rw [←map_neg]
  trans (mvfderiv I₀ c (A.map (t,θ)) ((timeLift (E:=E) A.map (t,θ)).2) : E)
  · exact h
  · rw [hv,A.south_eq]

theorem PolarFamily.backDirection_smooth :
    ContDiff ℝ ∞ A.backDirection := by
  let u : TM := TotalSpace.mk' E A.south 0
  let c := chartAt E A.south
  let L : E →L[ℝ] E := mvfderiv I₀ c A.south
  let F := fun s : ℝ => (chartAt (E × E) u
    (timeLift (E:=E) A.map (roundAntipodalTime K,s))).2
  have hinv : L.IsInvertible := AtlasChart.deriv_invertible c (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source _ _)
  have hF : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]
    intro s
    have htime := timeLift_smoothAt A.map (roundAntipodalTime K,s) A.map_smooth.contMDiffAt
    have hs : timeLift (E:=E) A.map (roundAntipodalTime K,s)∈(chartAt (E × E) u).source := by
      apply (tangent_chart_source u _).2
      change A.map (roundAntipodalTime K,s)∈c.source
      rw [A.south_eq]
      exact mem_chart_source _ _
    have hchart : ContMDiffAt I₁ I₁ ∞ (chartAt (E × E) u : TM → E × E)
        (timeLift (E:=E) A.map (roundAntipodalTime K,s)) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas u) hs
    have h := hchart.comp (roundAntipodalTime K,s) htime
    have hline : ContMDiffAt 𝓘(ℝ,ℝ) I₂ ∞ (fun r : ℝ=>(roundAntipodalTime K,r)) s :=
      (contDiff_const.prodMk contDiff_id).contDiffAt.contMDiffAt
    exact (h.comp s hline).contDiffAt.snd
  have eq : A.backDirection = fun s => -L.inverse (F s) := by
    funext s
    have he : F s = -L (A.backDirection s) := A.backDirection_chart s
    rw [he,map_neg,hinv.inverse_apply_self,neg_neg]
  rw [eq]
  exact (L.inverse.contDiff.comp hF).neg

/-- At the true antipodal point the ordinary derivative of the reverse
initial direction is the actual parallel unit normal. -/
theorem PolarFamily.backDirection_unit_normal (θ : ℝ) :
    g.form A.south (A.backDirection θ) (A.backDirection θ)=1 ∧
      g.form A.south (deriv A.backDirection θ) (deriv A.backDirection θ)=1 ∧
      g.form A.south (deriv A.backDirection θ) (A.backDirection θ)=0 := by
  let t := roundAntipodalTime K
  let γ := A.central θ
  let W := A.angular θ
  let V := curveVelocity (I:=I₀) γ
  obtain ⟨P,hP,hPP,hPV,hVV,hW,hRate⟩ := A.angular_jacobi θ
  have heq : γ t=A.south := A.central_south θ
  have hb : A.backDirection θ= -(V t:E) := rfl
  have hr : alongRate D γ W t= -P t := by
    rw [hRate,A.antipodal_angle,Real.cos_pi,neg_one_smul]
  let u : TM := TotalSpace.mk' E A.south 0
  let c := chartAt E A.south
  let L : E →L[ℝ] E := mvfderiv I₀ c A.south
  let α := A.shifted θ
  let Z := fun z => chartAt (E × E) u (timeLift (E:=E) α z)
  have hc : c∈IsManifold.maximalAtlas I₀ ∞ N := IsManifold.chart_mem_maximalAtlas _
  have hp : γ t∈c.source := by rw [heq]; exact mem_chart_source _ _
  have hvar := A.shifted_variation θ
  have hphase := variation_phase_second D hreg hvar u (mem_univ (t,(0:ℝ))) hp
  change (fderiv ℝ Z (t,0) (0,1)).2 = deriv (chartField c γ W) t at hphase
  have hchart := alongRate_chart D c hc hp
    ((A.central_geodesic θ).1.contMDiffAt (isOpen_univ.mem_nhds (mem_univ t)))
    (variationField_smoothAt α t (hvar.2.1.contMDiffAt (isOpen_univ.mem_nhds (mem_univ (t,(0:ℝ))))))
  change chartField c γ (alongRate D γ W) t =
    deriv (chartField c γ W) t +
      AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (γ t) (chartField c γ W t) (chartVelocity c γ t) at hchart
  have hzero : chartField c γ W t=0 := by
    change mvfderiv I₀ c (γ t) (W t)=0
    rw [show W t=0 from A.angular_at_south θ,map_zero]
  rw [hzero,map_zero,zero_apply,add_zero] at hchart
  have hphase' : (fderiv ℝ Z (t,0) (0,1)).2 = -L (P t) := by
    rw [hphase,←hchart]
    change (mvfderiv I₀ c (γ t) (alongRate D γ W t) : E) = _
    rw [hr,map_neg]
    change -(mvfderiv I₀ c (γ t) (P t) : E) = _
    rw [heq]
    rfl
  have hZ : ContDiffAt ℝ ∞ Z (t,0) := by
    have htime := timeLift_smoothAt α (t,0)
      (hvar.2.1.contMDiffAt (isOpen_univ.mem_nhds (mem_univ (t,(0:ℝ)))))
    have hs : timeLift (E:=E) α (t,0) ∈ (chartAt (E × E) u).source :=
      (tangent_chart_source u _).2 hp
    exact ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas u) hs).comp (t,0) htime).contDiffAt
  have line : HasDerivAt (fun s : ℝ=>(t,s)) ((0:ℝ),(1:ℝ)) 0 :=
    (hasDerivAt_const (0:ℝ) t).prodMk (hasDerivAt_id (0:ℝ))
  have hm := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt 0
    ((hZ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 line)
  change HasDerivAt (fun s : ℝ => (Z (t,s)).2) ((fderiv ℝ Z (t,0) (0,1)).2) 0 at hm
  have he : (fun s : ℝ => (Z (t,s)).2) = fun s => -L (A.backDirection (θ+s)) := by
    funext s
    dsimp [Z,α]
    rw [A.timeLift_shifted θ (t,s)]
    exact A.backDirection_chart (θ+s)
  rw [he,hphase'] at hm
  have hs : HasDerivAt A.backDirection (deriv A.backDirection θ) (θ+0) := by
    simpa only [add_zero] using (A.backDirection_smooth.differentiable (by simp) θ).hasDerivAt
  have hlin : HasDerivAt (fun s : ℝ=>θ+s) 1 0 :=
    (hasDerivAt_id (0:ℝ)).const_add θ
  have hback : HasDerivAt (fun s=>A.backDirection (θ+s)) (deriv A.backDirection θ) 0 := by
    simpa only [ContinuousLinearMap.toSpanSingleton_apply,one_smul,Function.comp_def] using
      hs.hasFDerivAt.comp_hasDerivAt 0 hlin
  have hd := (L.hasFDerivAt.comp_hasDerivAt 0 hback).neg
  have hd' : -L (deriv A.backDirection θ) = -L (P t) := hd.unique hm
  have hder : deriv A.backDirection θ=(P t:E) :=
    (AtlasChart.deriv_invertible c hc (mem_chart_source _ _)).injective (neg_injective hd')
  have h₁ := hVV t
  have h₂ := hPP t
  have h₃ := hPV t
  change g.form (γ t) (V t:E) (V t:E)=1 at h₁
  change g.form (γ t) (P t:E) (P t:E)=1 at h₂
  change g.form (γ t) (P t:E) (V t:E)=0 at h₃
  rw [heq] at h₁ h₂ h₃
  rw [hb,hder]
  simp only [map_neg,neg_apply,neg_neg,h₁,h₂,h₃,neg_zero,and_self]

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity.RoundJacobi

