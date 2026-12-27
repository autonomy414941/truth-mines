module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.Statement.AreaGeometry
public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.GaussLemma
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic

/-! # The actual smooth positive area metric and local normal coordinates

The metric is a genuine positive pseudo-Riemannian metric on the
two-dimensional model manifold. Its normal charts and Levi-Civita
connection come from the existing intrinsic Gauss lemma. A bump
extension is used only locally away from the collapsed axes. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter Metric
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison

local notation "Plane" => (ℝ × ℝ)

def flatAreaPair (μ : ℝ) : Plane→L[ℝ] Plane→L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (fun v w : Plane=>μ^2*v.1*w.1+v.2*w.2)
    (fun x y z=>by simp [add_mul];ring)
    (fun c x y=>by simp [mul_add];ring)
    (fun x y z=>by simp [mul_add];ring)
    (fun c x y=>by simp [mul_add];ring)).toContinuousBilinearMap

@[simp] theorem flatAreaPair_apply (μ : ℝ) (v w : Plane) :
    flatAreaPair μ v w=μ^2*v.1*w.1+v.2*w.2 := rfl

def conformalAreaPair (μ : ℝ) (a : Plane→ℝ) (q : Plane) :
    Plane→L[ℝ] Plane→L[ℝ] ℝ := Real.exp (2*a q) • flatAreaPair μ

theorem conformalAreaPair_positive {μ : ℝ} (hm : μ≠0) (a : Plane→ℝ)
    (q v : Plane) (hv:v≠0) : 0<conformalAreaPair μ a q v v := by
  unfold conformalAreaPair
  simp only [smul_apply,smul_eq_mul,flatAreaPair_apply]
  apply mul_pos (Real.exp_pos _)
  have hn:μ^2*v.1*v.1+v.2*v.2=(μ*v.1)^2+v.2^2:=by ring
  rw [hn]
  by_contra! z
  have A : μ*v.1=0 := by nlinarith only [z,sq_nonneg (μ*v.1),sq_nonneg v.2]
  have B : v.2=0 := by nlinarith only [z,sq_nonneg (μ*v.1),sq_nonneg v.2]
  exact hv (Prod.ext ((mul_eq_zero.mp A).resolve_left hm) B)

local notation "I₂" => 𝓘(ℝ,Plane)

def conformalTensor (μ : ℝ) (a : Plane→ℝ) (q : Plane) :
    TangentSpace I₂ q →L[ℝ] TangentSpace I₂ q →L[ℝ] ℝ := conformalAreaPair μ a q

def conformalRiemannianMetric {μ : ℝ} (hm : μ≠0) (a : Plane→ℝ)
    (smooth : ContDiff ℝ ∞ a) : PseudoRiemannianMetric I₂ Plane where
  form := conformalTensor μ a
  smooth_form := by
    intro x
    rw [contMDiffAt_section x]
    let _ : IsBoundedSMul ℝ (Plane →L[ℝ] ℝ) :=
      IsBoundedSMul.of_norm_smul_le fun c f=>ContinuousLinearMap.opNorm_smul_le c f
    let _ : IsBoundedSMul ℝ (Plane →L[ℝ] Plane →L[ℝ] ℝ) :=
      IsBoundedSMul.of_norm_smul_le fun c f=>ContinuousLinearMap.opNorm_smul_le c f
    have hd : ContDiff ℝ ∞ (conformalAreaPair μ a) :=
      ((contDiff_const.mul smooth).exp).smul_const (flatAreaPair μ)
    convert hd.contMDiff.contMDiffAt using 1
    funext y
    apply ContinuousLinearMap.ext; intro v
    apply ContinuousLinearMap.ext; intro w
    simp [ContinuousLinearMap.inCoordinates,hom_trivializationAt_apply,conformalTensor]
    rfl
  symmetric := by
    intro x u v
    change conformalAreaPair μ a x (u:Plane) (v:Plane) = conformalAreaPair μ a x (v:Plane) (u:Plane)
    simp only [conformalAreaPair,smul_apply,smul_eq_mul,flatAreaPair_apply];ring
  nondegenerate := by
    intro q v w h
    change (v:Plane)=(w:Plane)
    change (conformalAreaPair μ a q) (v:Plane)=(conformalAreaPair μ a q) (w:Plane) at h
    by_contra hne
    have hv : (v:Plane)-(w:Plane)≠0 := sub_ne_zero.mpr hne
    have H:=conformalAreaPair_positive hm a q ((v:Plane)-(w:Plane)) hv
    have e:conformalAreaPair μ a q ((v:Plane)-(w:Plane))=0 := by
      rw [map_sub];exact sub_eq_zero.mpr h
    rw [e,zero_apply] at H
    exact lt_irrefl _ H

theorem conformalRiemannianMetric_eval {μ : ℝ} (hm : μ≠0) {F : Fields}
    (smooth : ContDiff ℝ ∞ F.k) (q : Plane) (v w : Plane) :
    (conformalRiemannianMetric hm F.k smooth).form q v w=areaMetric μ F q v w := by
  change conformalAreaPair μ F.k q v w = _
  simp [conformalAreaPair,smul_eq_mul,areaMetric,areaScale]

/-- A smooth positive-metric chart suffices to extend the logarithmic
conformal factor locally; the extension changes no coefficient in a
neighborhood of the selected point. -/
theorem local_smooth_extension {Ω : Set Plane} (hΩ : IsOpen Ω)
    {k : Plane→ℝ} (hk : ContDiffOn ℝ ∞ k Ω) {p : Plane} (hp : p∈Ω) :
    ∃ a : Plane→ℝ, ContDiff ℝ ∞ a ∧ a=ᶠ[𝓝 p] k := by
  obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp (hΩ.mem_nhds hp)
  let b:ContDiffBump p := ⟨r/4,r/2,by positivity,by linarith⟩
  let a:=fun x:Plane=>b x*k x
  have hs : tsupport (b:Plane→ℝ)⊆Ω := by
    rw [b.tsupport_eq]
    intro x hx
    exact hball (show x∈ball p r from lt_of_le_of_lt hx (half_lt_self hr))
  refine ⟨a,?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x∈tsupport (b:Plane→ℝ)
    · exact b.contDiffAt.mul (hk.contDiffAt (hΩ.mem_nhds (hs hx)))
    · have h0 : (b:Plane→ℝ)=ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
      have hA : a=ᶠ[𝓝 x] 0 := h0.mono fun y hy=>by change b y=0 at hy; dsimp [a];rw [hy,zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hA
  · have hball : p∈ball p b.rIn := mem_ball_self b.rIn_pos
    exact (b.eventuallyEq_one_of_mem_ball hball).mono fun x hx=>by change b x=1 at hx; dsimp [a];rw [hx,one_mul]

end TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison
