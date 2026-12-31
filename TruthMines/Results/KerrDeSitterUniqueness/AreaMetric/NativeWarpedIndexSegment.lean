module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeWarpedIndex
public import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic

/-! # Shifted index tests along arbitrary compact regular subsegments. -/
@[expose] public noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Topology ContDiff Manifold Interval
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open Bochner Optical
local notation "Plane" => (ℝ × ℝ)
local notation "I₀" => 𝓘(ℝ,SpacetimeModel)
variable {X:Type*} [TopologicalSpace X] [ChartedSpace SpacetimeModel X] [IsManifold I₀ ∞ X]

theorem actual_warped_index_segment {g:PseudoRiemannianMetric I₀ X}
    {D:CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X→Type _)}
    {c:OpenPartialHomeomorph X SpacetimeModel}{F:Fields}{shift:Plane→ℝ}
    {Ω K:Set Plane}{μ Λ L l r:ℝ}(hm:0<μ)(l0:0<l)(lr:l≤r)(rL:r<L)
    (Oo:IsOpen Ω)(sub:Ω⊆K)(S:F.Solves μ Λ Ω)(shiftEq:F.IsShift μ shift Ω)
    (every:∀z∈Ω,∃p:X,proj (c p)=z∧Nonempty
      (CircularEinsteinPoint g D c p (conformalBase μ F.conformal) F.lapse F.axial shift Ω Λ))
    (hF:ContinuousOn (completionDensity F) K)
    (hk:ContDiffOn ℝ ∞ F.k Ω)(hρ:ContDiffOn ℝ ∞ (orbitRadius F) Ω)
    (hV:ContDiffOn ℝ ∞ F.axial Ω)
    {γ:ℝ→Plane}{φ:ℝ→ℝ}(qs:ContDiffOn ℝ ∞ γ (Ioo 0 L))(φs:ContDiffOn ℝ ∞ φ (Ioo 0 L))
    (img:MapsTo γ (Ioo 0 L) Ω)
    (unit:∀t∈Ioo 0 L,areaMetric μ F (γ t) (deriv γ t) (deriv γ t)=1)
    (acc:∀t∈Ioo 0 L,HasDerivAt (deriv γ) (conformalAcceleration μ F.k (γ t) (deriv γ t)) t)
    (minim:finiteAreaDistance μ F K (γ l) (γ r)=r-l)(φl:φ l=0)(φr:φ r=0):
    (∫t in l..r,((deriv (fun t=>Real.log (F.axial (γ t))) t)^2+Λ/(F.axial (γ t))^2)*φ t^2)≤
      ∫t in l..r,(deriv φ t)^2 := by
  rcases eq_or_lt_of_le lr with eq|pos
  · rw [eq,intervalIntegral.integral_same,intervalIntegral.integral_same]
  let d:=r-l
  let J:=Ioo (-l) (L-l)
  let q:=fun t:ℝ=>γ (t+l)
  let ψ:=fun t:ℝ=>φ (t+l)
  have jo:IsOpen J:=isOpen_Ioo
  have incl:MapsTo (fun t:ℝ=>t+l) J (Ioo 0 L):=fun t ht=>⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have inc:Icc 0 d⊆J:=fun t ht=>⟨by linarith only [l0,ht.1],by linarith only [ht.2,rL]⟩
  have d0:0<d:=sub_pos.mpr pos
  have Qs:ContDiffOn ℝ ∞ q J:=qs.comp (contDiffOn_id.add contDiffOn_const) incl
  have Ps:ContDiffOn ℝ ∞ ψ J:=φs.comp (contDiffOn_id.add contDiffOn_const) incl
  have dQ(t:ℝ):deriv q t=deriv γ (t+l):=deriv_comp_add_const γ l t
  have dψ(t:ℝ):deriv ψ t=deriv φ (t+l):=deriv_comp_add_const φ l t
  have dW(t:ℝ):deriv (fun t=>Real.log (F.axial (q t))) t=
      deriv (fun s=>Real.log (F.axial (γ s))) (t+l):=
    deriv_comp_add_const (fun s=>Real.log (F.axial (γ s))) l t
  have dt(t:ℝ)(ht:t∈Icc 0 d):t+l∈Ioo 0 L:=incl (inc ht)
  have ac(t:ℝ)(ht:t∈Icc 0 d):HasDerivAt (deriv q) (conformalAcceleration μ F.k (q t) (deriv q t)) t:=by
    rw [dQ t,show deriv q=fun t=>deriv γ (t+l) from funext dQ]
    exact (acc _ (dt t ht)).comp_add_const t l
  have ends0:q 0=γ l:=by simp [q]
  have ends1:q d=γ r:=by unfold q d;congr 1;ring
  have Min:finiteAreaDistance μ F K (q 0) (q d)=d:=by rw [ends0,ends1];exact minim
  have U:=actual_warped_index hm d0 Oo sub S shiftEq every hF hk hρ hV jo inc Qs Ps
    (fun t ht=>img (dt t ht)) (fun t ht=>by rw [dQ];exact unit _ (dt t ht)) ac Min
    (by simpa [ψ] using φl) (by simpa [ψ,d] using φr)
  simp only [dW,dψ,q,ψ] at U
  let A:=fun t:ℝ=>((deriv (fun s=>Real.log (F.axial (γ s))) t)^2+Λ/(F.axial (γ t))^2)*φ t^2
  let B:=fun t:ℝ=>(deriv φ t)^2
  change (∫t in (0:ℝ)..d,A (t+l))≤∫t in (0:ℝ)..d,B (t+l) at U
  rw [intervalIntegral.integral_comp_add_right A l,intervalIntegral.integral_comp_add_right B l,zero_add,
    show d+l=r by unfold d;ring] at U
  exact U

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
