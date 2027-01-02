module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.GeodesicIndexForm
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WarpedLapseIndex
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WavefrontTurning
import Mathlib.Tactic

/-! # The warped lapse index along an actual regular minimizing
geodesic, obtained from the native Einstein tensor.

The ordinary transverse index comes from minimizing **the actual
area length**. The vertical term is a square after integration by
parts, and the true radial Ricci identity gives the logarithmic
axial radius and cosmological term. -/
@[expose] public noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Topology ContDiff Manifold Interval
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open Optical Bochner
local notation "Plane" => (ℝ × ℝ)
local notation "I₀" => 𝓘(ℝ,SpacetimeModel)

theorem conformal_acceleration_frame {μ:ℝ}(hm:μ≠0)(k:Plane→ℝ)(q T:Plane):
    conformalAcceleration μ k q T=
      -(directional T k q)•T+(directional (rotateTangent μ T) k q)•rotateTangent μ T:=by
  unfold conformalAcceleration
  rw [directional_components,directional_components]
  ext <;> simp [rotateTangent,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
    field_simp [hm] <;> ring

theorem gaussian_curvature_continuousAt {μ:ℝ}{F:Fields}{p:Plane}
    (k:ContDiffAt ℝ ∞ F.k p):ContinuousAt (gaussianCurvature μ F) p:=by
  have E(i:OrbitSlot):ContinuousAt (directional (planarBasis i) (directional (planarBasis i) F.k)) p:=
    (directional_contDiffAt (n:=1) _ (directional_contDiffAt (n:=2) _ (k.of_le (by simp)))).continuousAt
  unfold gaussianCurvature areaLap conformalLaplacian areaScale
  exact (((E 0).const_mul (μ⁻¹^2)).add (E 1)).div
    (Real.continuous_exp.continuousAt.comp ((k.continuousAt).const_mul 2)) (Real.exp_ne_zero _) |>.neg

private theorem scalar_curve_derivative {f:Plane→ℝ}{q:ℝ→Plane}{t:ℝ}{v:Plane}
    (hf:DifferentiableAt ℝ f (q t))(hq:HasDerivAt q v t):
    HasDerivAt (fun t=>f (q t)) (scalarSpeed f (q t) v.1 v.2) t:=by
  have e:=hf.hasFDerivAt.comp_hasDerivAt t hq
  change HasDerivAt (fun t=>f (q t)) (directional v f (q t)) t at e
  rw [directional_components] at e
  exact e

variable {X : Type*} [TopologicalSpace X] [ChartedSpace SpacetimeModel X] [IsManifold I₀ ∞ X]

theorem actual_warped_index {g:PseudoRiemannianMetric I₀ X}
    {D:CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀:X→Type _)}
    {c:OpenPartialHomeomorph X SpacetimeModel}{F:Fields}{shift:Plane→ℝ}
    {Ω K:Set Plane}{μ Λ r:ℝ}(hm:0<μ)(hr:0<r)(Oo:IsOpen Ω)(sub:Ω⊆K)
    (S:F.Solves μ Λ Ω)(shiftEq:F.IsShift μ shift Ω)
    (every:∀z∈Ω,∃p:X,proj (c p)=z∧Nonempty
      (CircularEinsteinPoint g D c p (conformalBase μ F.conformal) F.lapse F.axial shift Ω Λ))
    (hF:ContinuousOn (completionDensity F) K)
    (hk:ContDiffOn ℝ ∞ F.k Ω)(hρ:ContDiffOn ℝ ∞ (orbitRadius F) Ω)
    (hV:ContDiffOn ℝ ∞ F.axial Ω)
    {q:ℝ→Plane}{φ:ℝ→ℝ}{J:Set ℝ}(Jo:IsOpen J)(inc:Icc 0 r⊆J)
    (qs:ContDiffOn ℝ ∞ q J)(φs:ContDiffOn ℝ ∞ φ J)
    (img:MapsTo q (Icc 0 r) Ω)
    (unit:∀t∈Icc 0 r,areaMetric μ F (q t) (deriv q t) (deriv q t)=1)
    (acc:∀t∈Icc 0 r,HasDerivAt (deriv q) (conformalAcceleration μ F.k (q t) (deriv q t)) t)
    (minim:finiteAreaDistance μ F K (q 0) (q r)=r)(φ0:φ 0=0)(φr:φ r=0):
    (∫t in (0:ℝ)..r,((deriv (fun t=>Real.log (F.axial (q t))) t)^2+Λ/(F.axial (q t))^2)*φ t^2)≤
      ∫t in (0:ℝ)..r,(deriv φ t)^2 := by
  let T:=deriv q
  let R:=fun t=>orbitRadius F (q t)
  let V:=fun t=>F.axial (q t)
  let w:=fun t=>Real.log (V t)
  let G:=fun t=>gaussianCurvature μ F (q t)
  have QT(t:ℝ)(ht:t∈Icc 0 r):ContDiffAt ℝ ∞ q t:=qs.contDiffAt (Jo.mem_nhds (inc ht))
  have kd(t:ℝ)(ht:t∈Icc 0 r):ContDiffAt ℝ ∞ F.k (q t):=hk.contDiffAt (Oo.mem_nhds (img ht))
  have RC(t:ℝ)(ht:t∈Icc 0 r):ContDiffAt ℝ ∞ R t:=(hρ.contDiffAt (Oo.mem_nhds (img ht))).comp t (QT t ht)
  have VC(t:ℝ)(ht:t∈Icc 0 r):ContDiffAt ℝ ∞ V t:=(hV.contDiffAt (Oo.mem_nhds (img ht))).comp t (QT t ht)
  have rp(t:ℝ)(ht:t∈Icc 0 r):0<R t:=mul_pos (S.positive _ (img ht)).1 (S.positive _ (img ht)).2
  have vp(t:ℝ)(ht:t∈Icc 0 r):0<V t:=(S.positive _ (img ht)).2
  have WC(t:ℝ)(ht:t∈Icc 0 r):ContDiffAt ℝ ∞ w t:=(VC t ht).log (vp t ht).ne'
  have GC:ContinuousOn G (Icc 0 r):=fun t ht=>((gaussian_curvature_continuousAt (kd t ht)).comp (QT t ht).continuousAt).continuousWithinAt
  have frame(t:ℝ)(ht:t∈Icc 0 r):conformalAcceleration μ F.k (q t) (T t)=
      -(directional (T t) F.k (q t))•T t+(directional (rotateTangent μ (T t)) F.k (q t))•rotateTangent μ (T t):=
    conformal_acceleration_frame hm.ne' _ _ _
  have transverse:=actual_geodesic_transverse_index hm.ne' hF Oo sub (fun z hz=>(S.positive z hz).2) hk Jo hr inc qs φs img
    unit (fun t ht=>by
      change HasDerivAt (deriv q) (-(directional (T t) F.k (q t))•T t+
        (directional (rotateTangent μ (T t)) F.k (q t))•rotateTangent μ (T t)) t
      rw [←frame t ht];exact acc t ht) GC minim φ0 φr
  have dQ(t:ℝ)(ht:t∈Icc 0 r):HasDerivAt q (T t) t:=((QT t ht).differentiableAt (by simp)).hasDerivAt
  have dR(t:ℝ)(ht:t∈Icc 0 r):HasDerivAt R (deriv R t) t:=((RC t ht).differentiableAt (by simp)).hasDerivAt
  have dR'(t:ℝ)(ht:t∈Icc 0 r):HasDerivAt (deriv R) (deriv (deriv R) t) t:=
    (((RC t ht).derivWithin (m:=∞) (by simp)).differentiableAt (by simp)).hasDerivAt
  have dφ(t:ℝ)(ht:t∈Icc 0 r):HasDerivAt φ (deriv φ t) t:=
    ((φs.contDiffAt (Jo.mem_nhds (inc ht))).differentiableAt (by simp)).hasDerivAt
  have cR2:ContinuousOn (deriv (deriv R)) (Icc 0 r):=fun t ht=>
    (((RC t ht).derivWithin (m:=∞) (by simp)).derivWithin (m:=∞) (by simp)).continuousAt.continuousWithinAt
  have cφ1:ContinuousOn (deriv φ) (Icc 0 r):=(φs.deriv_of_isOpen (m:=∞) Jo (by simp)).continuousOn.mono inc
  have cW:ContinuousOn (deriv w) (Icc 0 r):=fun t ht=>((WC t ht).derivWithin (m:=∞) (by simp)).continuousAt.continuousWithinAt
  have cV:ContinuousOn V (Icc 0 r):=fun t ht=>(VC t ht).continuousAt.continuousWithinAt
  have rd(t:ℝ)(ht:t∈Icc 0 r):deriv R t=scalarSpeed (orbitRadius F) (q t) (T t).1 (T t).2:=
    (scalar_curve_derivative ((hρ.contDiffAt (Oo.mem_nhds (img ht))).differentiableAt (by simp)) (dQ t ht)).deriv
  have wd(t:ℝ)(ht:t∈Icc 0 r):deriv w t=scalarSpeed (logRadius F) (q t) (T t).1 (T t).2:=by
    have H:ContDiffAt ℝ ∞ (logRadius F) (q t):=(hV.contDiffAt (Oo.mem_nhds (img ht))).log (vp t ht).ne'
    exact (scalar_curve_derivative (H.differentiableAt (by simp)) (dQ t ht)).deriv
  have hess(t:ℝ)(ht:t∈Icc 0 r):deriv (deriv R) t=
      eval2 (fun i j=>orbitHess (conformalBase μ F.k) (orbitRadius F) i j (q t)) (T t).1 (T t).2:=by
    let x:=fun t=>(q t).1;let z:=fun t=>(q t).2
    let u:=fun t=>(T t).1;let v:=fun t=>(T t).2
    have Q:HasDerivAt (deriv q) (geoAcceleration μ F (q t) (T t).1 (T t).2 0,
      geoAcceleration μ F (q t) (T t).1 (T t).2 1) t:=by
      rw [geoAcceleration_frame hm.ne' ((kd t ht).differentiableAt (by simp)),←frame t ht]
      exact acc t ht
    have hx:HasDerivAt x (u t) t:=(dQ t ht).fst
    have hz:HasDerivAt z (v t) t:=(dQ t ht).snd
    have du:HasDerivAt u (geoAcceleration μ F (curvePoint x z t) (u t) (v t) 0) t:=Q.fst
    have dv:HasDerivAt v (geoAcceleration μ F (curvePoint x z t) (u t) (v t) 1) t:=Q.snd
    have E:=hessian_along_geodesic (f:=orbitRadius F) (μ:=μ) (F:=F)
      ((hρ.contDiffAt (Oo.mem_nhds (img ht))).of_le (by simp)) hx hz du dv
    have O:∀ᶠ s in 𝓝 t,q s∈Ω:=(QT t ht).continuousAt.tendsto.eventually (Oo.mem_nhds (img ht))
    have E':deriv R=ᶠ[𝓝 t] fun s=>scalarSpeed (orbitRadius F) (curvePoint x z s) (u s) (v s):=by
      filter_upwards [O,Jo.mem_nhds (inc ht)] with s Os Js
      exact (scalar_curve_derivative ((hρ.contDiffAt (Oo.mem_nhds Os)).differentiableAt (by simp))
        ((qs.contDiffAt (Jo.mem_nhds Js)).differentiableAt (by simp)).hasDerivAt).deriv
    exact (E.congr_of_eventuallyEq E').deriv
  have Ric(t:ℝ)(ht:t∈Icc 0 r):2*(deriv w t)^2+2*Λ/(V t)^2≤G t-deriv (deriv R) t/R t:=by
    obtain ⟨p,hp,⟨P⟩⟩:=every _ (img ht)
    have E:=radial_warping_identity hm P S shiftEq
      (a:=(T t).1) (b:=(T t).2) (by rw [hp];exact unit t ht)
    rw [hp] at E
    change G t-_ / R t=2*(scalarSpeed (logRadius F) (q t) (T t).1 (T t).2)^2+_+2*Λ/(V t)^2 at E
    rw [hess t ht,wd t ht,E]
    linarith only [sq_nonneg ((T t).1*rotationComponent F (q t) 0+(T t).2*rotationComponent F (q t) 1)]
  exact warped_lapse_index hr.le rp vp dR dR' dφ cR2 cφ1 GC cW cV φ0 φr transverse Ric

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
