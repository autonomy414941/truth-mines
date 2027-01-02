/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCrossingGeodesicIndex
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.GeodesicIndexForm
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.EndpointSupportJets
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic

/-! # Genuine variational jet supported away from both nodal endpoints -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

/-- The compact regular segment has the actual normal variation
q(t)+e W(t). Both endpoints remain fixed; in particular the first
variation vanishes pointwise and the integrated second variation is
strictly negative. The normal field extends by zero across each of the
two artificial endpoints because the ramp is globally smooth and flat. -/
theorem native_crossing_negativeVariation (S:Space)(T:GlobalTwist S)(hJ:T.J≠0)
    {r:ℝ}(hr:0<r){q:ℝ→OrbitPlane}
    (hc:ContinuousOn q (Icc 0 r))(reg:ContDiffOn ℝ ∞ q (Ioo 0 r))
    (hin:MapsTo q (Ioo 0 r) Exterior)
    (unit:∀t∈Ioo 0 r,areaMetric S.μ (nativeAreaFields S T) (q t) (deriv q t) (deriv q t)=1)
    (acc:∀t∈Ioo 0 r,∀i:Fin 2,
      HasDerivAt (fun s=>if i=0 then (deriv q s).1 else (deriv q s).2)
        (geoAcceleration S.μ (nativeAreaFields S T) (q t) (deriv q t).1 (deriv q t).2 i) t)
    (hcross:ContDiffAt ℝ ∞ q 0)
    (hx:(q 0).1=0∨(q 0).1=Real.pi)(hy:(q 0).2∈Ioo (0:ℝ) Real.pi)
    (htrans:(deriv q 0).1≠0)
    (h0:orbitRadius (nativeAreaFields S T) (q 0)=0)
    (h1:orbitRadius (nativeAreaFields S T) (q r)=0):
    let F:=nativeAreaFields S T
    ∃a b:ℝ,0<a∧a<b∧2*b<r∧
    let d:=r-2*a
    let γ:=fun t:ℝ=>q (t+a)
    let ψ:=fun t:ℝ=>logJacobiCutoff a b r (t+a)*orbitRadius F (γ t)
    let W:=fun t:ℝ=>ψ t•rotateTangent S.μ (deriv γ t)
    let E:=fun e:ℝ=>∫t in (0:ℝ)..d,affineAreaEnergy S.μ F (γ t) (deriv γ t) (W t) (deriv W t) e
    W 0=0∧W d=0∧
    (∀t∈Icc 0 d,deriv (affineAreaEnergy S.μ F (γ t) (deriv γ t) (W t) (deriv W t)) 0=0)∧
    HasDerivAt E 0 0∧∃c<0,HasDerivAt (deriv E) c 0:=by
  obtain ⟨a,b,ap,ab,br,hneg⟩:=native_crossing_negativeIndex S T hJ hr hc reg hin unit acc hcross hx hy htrans h0 h1
  let F:=nativeAreaFields S T
  let φ:=fun s=>logJacobiCutoff a b r s*orbitRadius F (q s)
  let d:=r-2*a
  let γ:=fun t:ℝ=>q (t+a)
  let ψ:=fun t:ℝ=>φ (t+a)
  let W:=fun t:ℝ=>ψ t•rotateTangent S.μ (deriv γ t)
  let J:=Ioo (-a) (r-a)
  have dp:0<d:=by dsimp[d];linarith
  have incl:MapsTo (fun t:ℝ=>t+a) J (Ioo 0 r):=fun t ht=>⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have inc:Icc 0 d⊆J:=fun t ht=>⟨by linarith only [ap,ht.1],by dsimp[d] at ht;linarith only [ap,ht.2]⟩
  have dt(t:ℝ)(ht:t∈Icc 0 d):t+a∈Ioo 0 r:=incl (inc ht)
  have gs:ContDiffOn ℝ ∞ γ J:=reg.comp (contDiffOn_id.add contDiffOn_const) incl
  have R:ContDiff ℝ ∞ (orbitRadius F):=(U_smooth S).mul (V_smooth S)
  have φs:ContDiffOn ℝ ∞ φ (Ioo 0 r):=
    (logJacobiCutoff_smooth ap ab r).contDiffOn.mul (R.contDiffOn.comp reg (fun _ _=>mem_univ _))
  have ps:ContDiffOn ℝ ∞ ψ J:=φs.comp (contDiffOn_id.add contDiffOn_const) incl
  have dγ(t:ℝ):deriv γ t=deriv q (t+a):=deriv_comp_add_const q a t
  have dψ(t:ℝ):deriv ψ t=deriv φ (t+a):=deriv_comp_add_const φ a t
  have Ts:ContDiffOn ℝ ∞ (deriv γ) J:=gs.deriv_of_isOpen isOpen_Ioo (by simp)
  have Ns:ContDiffOn ℝ ∞ (fun t=>rotateTangent S.μ (deriv γ t)) J:=
    (Ts.snd.neg.div_const S.μ).prodMk (contDiffOn_const.mul Ts.fst)
  have Ws:ContDiffOn ℝ ∞ W J:=ps.smul Ns
  have pe:ψ 0=0:=by simp [ψ,φ,logJacobiCutoff_zero ap ab (Or.inl (le_refl a))]
  have pr:ψ d=0:=by
    have ee:d+a=r-a:=by dsimp[d];ring
    dsimp [ψ];rw [ee]
    simp [φ,logJacobiCutoff_zero ap ab (Or.inr (le_refl (r-a)))]
  have oo:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
  have kin:ContDiffOn ℝ ∞ F.k Exterior:=by
    intro p hp
    exact (S.a_smooth.contDiffAt.add ((V_smooth S).contDiffAt.log (V_pos S hp).ne')).contDiffWithinAt
  have img:MapsTo γ (Icc 0 d) Exterior:=fun t ht=>hin (dt t ht)
  have ge(t:ℝ)(ht:t∈Icc 0 d):
      HasDerivAt (deriv γ) (-(directional (deriv γ t) F.k (γ t))•deriv γ t+
        directional (rotateTangent S.μ (deriv γ t)) F.k (γ t)•rotateTangent S.μ (deriv γ t)) t:=by
    have da:=acc _ (dt t ht) 0
    have db:=acc _ (dt t ht) 1
    simp only [show (1:Fin 2)≠0 by decide,ite_false] at da db
    have A:HasDerivAt (deriv q)
       (geoAcceleration S.μ F (q (t+a)) (deriv q (t+a)).1 (deriv q (t+a)).2 0,
        geoAcceleration S.μ F (q (t+a)) (deriv q (t+a)).1 (deriv q (t+a)).2 1) (t+a):=da.prodMk db
    have G:=A.comp_add_const t a
    change HasDerivAt (fun t=>deriv q (t+a)) _ t at G
    rw [←show deriv γ=(fun t=>deriv q (t+a)) from funext dγ] at G
    rw [←geoAcceleration_frame S.μ_pos.ne' ((kin.contDiffAt (oo.mem_nhds (img ht))).differentiableAt (by simp)),dγ t]
    exact G
  have Kc:ContinuousOn (fun t=>gaussianCurvature S.μ F (γ t)) (Icc 0 d):=fun t ht=>
    (nativeGauss_continuousAt S T (gs.contDiffAt (isOpen_Ioo.mem_nhds (inc ht))).continuousAt
      (V_pos S (img ht)).ne').continuousWithinAt
  have Tr:=actual_geodesic_transverse_energy_trace S.μ_pos.ne' oo
    kin isOpen_Ioo dp inc gs ps img (fun t ht=>by rw [dγ];exact unit _ (dt t ht)) ge Kc pe pr
  change (∀t∈Icc 0 d,deriv (affineAreaEnergy S.μ F (γ t) (deriv γ t) (W t) (deriv W t)) 0=0)∧
    (∫t in (0:ℝ)..d,deriv (deriv (affineAreaEnergy S.μ F (γ t) (deriv γ t) (W t) (deriv W t))) 0)=
    2*(∫t in (0:ℝ)..d,(deriv ψ t)^2-gaussianCurvature S.μ F (γ t)*ψ t^2) at Tr
  have I:(∫t in (0:ℝ)..d,(deriv ψ t)^2-gaussianCurvature S.μ F (γ t)*ψ t^2)<0:=by
    simp only [dψ,ψ,γ]
    let f:=fun t=> (deriv φ t)^2-gaussianCurvature S.μ F (q t)*φ t^2
    change (∫t in (0:ℝ)..d,f (t+a))<0
    rw [intervalIntegral.integral_comp_add_right,zero_add,show d+a=r-a by dsimp[d];ring]
    exact hneg
  have E:=actual_affine_energy_line_jet (μ:=S.μ) oo kin
    isOpen_Ioo dp.le inc gs Ws img
  let energy:=fun e:ℝ=>∫t in (0:ℝ)..d,affineAreaEnergy S.μ F (γ t) (deriv γ t) (W t) (deriv W t) e
  change HasDerivAt energy _ 0∧HasDerivAt (deriv energy) _ 0 at E
  have E0:(∫t in (0:ℝ)..d,deriv (affineAreaEnergy S.μ F (γ t) (deriv γ t) (W t) (deriv W t)) 0)=0:=by
    rw [intervalIntegral.integral_congr (fun t ht=>Tr.1 t (uIcc_of_le dp.le ▸ ht))]
    simp
  rw [E0,Tr.2] at E
  refine ⟨a,b,ap,ab,br,?_,?_,Tr.1,E.1,2*(∫t in (0:ℝ)..d,(deriv ψ t)^2-gaussianCurvature S.μ F (γ t)*ψ t^2),by linarith,E.2⟩
  · change W 0=0
    simp [W,pe]
  · change W d=0
    simp [W,pr]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
