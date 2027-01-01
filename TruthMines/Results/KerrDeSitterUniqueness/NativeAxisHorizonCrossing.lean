/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCrossingVariation
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.ActualAffineIndex
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NearestAxisRay
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.ClosedRegularSegment
import Mathlib.Tactic

/-! A transverse horizon-to-axis geodesic of nonzero angular momentum
cannot be an isometry on its length interval. This uses the genuine
compactly supported energy variation and the intrinsic area distance. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

local notation "Dπ" => (Set.prod (Icc (0:ℝ) Real.pi) (Icc 0 Real.pi))

theorem native_crossing_isometry_impossible (S:Space)(T:GlobalTwist S)(hJ:T.J≠0)
    {r:ℝ}(hr:0<r){q:ℝ→OrbitPlane}
    (hc:ContinuousOn q (Icc 0 r))(reg:ContDiffOn ℝ ∞ q (Ioo 0 r))
    (hin:MapsTo q (Ioo 0 r) Exterior)
    (unit:∀t∈Ioo 0 r,areaMetric S.μ (nativeAreaFields S T) (q t) (deriv q t) (deriv q t)=1)
    (acc:∀t∈Ioo 0 r,HasDerivAt (deriv q)
      (conformalAcceleration S.μ (nativeAreaFields S T).k (q t) (deriv q t)) t)
    (hcross:ContDiffAt ℝ ∞ q 0)
    (hx:(q 0).1=0∨(q 0).1=Real.pi)(hy:(q 0).2∈Ioo (0:ℝ) Real.pi)
    (htrans:(deriv q 0).1≠0)
    (h0:orbitRadius (nativeAreaFields S T) (q 0)=0)
    (h1:orbitRadius (nativeAreaFields S T) (q r)=0)
    (iso:∀s∈Ioo 0 r,∀t∈Ioo 0 r,
      finiteAreaDistance S.μ (nativeAreaFields S T) Dπ (q s) (q t)=|s-t|) : False := by
  let F:=nativeAreaFields S T
  have oo:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
  have kin:ContDiffOn ℝ ∞ F.k Exterior:=by
    intro p hp
    exact (S.a_smooth.contDiffAt.add ((V_smooth S).contDiffAt.log (V_pos S hp).ne')).contDiffWithinAt
  have compat(t:ℝ)(ht:t∈Ioo 0 r):
      (geoAcceleration S.μ F (q t) (deriv q t).1 (deriv q t).2 0,
       geoAcceleration S.μ F (q t) (deriv q t).1 (deriv q t).2 1)=
        conformalAcceleration S.μ F.k (q t) (deriv q t):=by
    rw [geoAcceleration_frame S.μ_pos.ne' ((kin.contDiffAt (oo.mem_nhds (hin ht))).differentiableAt (by simp))]
    unfold conformalAcceleration
    rw [directional_components,directional_components]
    unfold rotateTangent
    ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    all_goals field_simp [S.μ_pos.ne'] <;> ring
  have ac(t:ℝ)(ht:t∈Ioo 0 r)(i:Fin 2):
      HasDerivAt (fun s=>if i=0 then (deriv q s).1 else (deriv q s).2)
        (geoAcceleration S.μ F (q t) (deriv q t).1 (deriv q t).2 i) t:=by
    have H:=acc t ht
    rw [←compat t ht] at H
    fin_cases i
    · change HasDerivAt (fun s=>(deriv q s).1) (geoAcceleration S.μ F (q t) (deriv q t).1 (deriv q t).2 0) t
      exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t H
    · change HasDerivAt (fun s=>(deriv q s).2) (geoAcceleration S.μ F (q t) (deriv q t).1 (deriv q t).2 1) t
      exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t H
  obtain ⟨a,b,ap,ab,br,W0,Wd,_,_,c,cn,hE⟩:=
    native_crossing_negativeVariation S T hJ hr hc reg hin unit ac hcross hx hy htrans h0 h1
  let d:=r-2*a
  let γ:=fun t:ℝ=>q (t+a)
  let ψ:=fun t:ℝ=>logJacobiCutoff a b r (t+a)*orbitRadius F (γ t)
  let W:=fun t:ℝ=>ψ t•rotateTangent S.μ (deriv γ t)
  let J:=Ioo (-a) (r-a)
  have dp:0<d:=by dsimp [d];linarith
  have incl:MapsTo (fun t:ℝ=>t+a) J (Ioo 0 r):=fun t ht=>⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have inc:Icc 0 d⊆J:=fun t ht=>⟨by linarith only [ap,ht.1],by dsimp [d] at ht;linarith only [ap,ht.2]⟩
  have dt(t:ℝ)(ht:t∈Icc 0 d):t+a∈Ioo 0 r:=incl (inc ht)
  have gs:ContDiffOn ℝ ∞ γ J:=reg.comp (contDiffOn_id.add contDiffOn_const) incl
  have R:ContDiff ℝ ∞ (orbitRadius F):=(U_smooth S).mul (V_smooth S)
  have ps:ContDiffOn ℝ ∞ ψ J:=
    (((logJacobiCutoff_smooth ap ab r).contDiffOn).comp (contDiffOn_id.add contDiffOn_const)
      (fun _ _=>mem_univ _)).mul (R.contDiffOn.comp gs (fun _ _=>mem_univ _))
  have Ts:ContDiffOn ℝ ∞ (deriv γ) J:=gs.deriv_of_isOpen isOpen_Ioo (by simp)
  have Ns:ContDiffOn ℝ ∞ (fun t=>rotateTangent S.μ (deriv γ t)) J:=
    (Ts.snd.neg.div_const S.μ).prodMk (contDiffOn_const.mul Ts.fst)
  have Ws:ContDiffOn ℝ ∞ W J:=ps.smul Ns
  have img:MapsTo γ (Icc 0 d) Exterior:=fun t ht=>hin (dt t ht)
  have dγ(t:ℝ):deriv γ t=deriv q (t+a):=deriv_comp_add_const q a t
  have unit':∀t∈Icc 0 d,areaMetric S.μ F (γ t) (deriv γ t) (deriv γ t)=1:=
    fun t ht=>by rw [dγ];exact unit _ (dt t ht)
  have CD:ContinuousOn (completionDensity F) Dπ:=
    ((V_smooth S).continuous.mul S.a_smooth.exp.continuous).continuousOn
  have OD:Exterior⊆Dπ:=fun z hz=>⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩
  have minim:finiteAreaDistance S.μ F Dπ (γ 0) (γ d)=d:=by
    change finiteAreaDistance S.μ F Dπ (q (0+a)) (q (d+a))=d
    rw [iso _ (dt 0 ⟨le_rfl,dp.le⟩) _ (dt d ⟨dp.le,le_rfl⟩)]
    rw [show 0+a-(d+a)=-d by ring,abs_neg,abs_of_pos dp]
  have N:=actual_affine_energy_minimum_second CD oo OD (fun p hp=>V_pos S hp) kin
    isOpen_Ioo dp inc gs Ws img unit' minim W0 Wd
  have H:=actual_affine_energy_line_jet (μ:=S.μ) oo kin isOpen_Ioo dp.le inc gs Ws img
  have hE':HasDerivAt (deriv (fun e:ℝ=>∫t in (0:ℝ)..d,affineAreaEnergy S.μ F (γ t) (deriv γ t) (W t) (deriv W t) e)) c 0:=hE
  have eq:=H.2.unique hE'
  linarith only [N,eq,cn]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
