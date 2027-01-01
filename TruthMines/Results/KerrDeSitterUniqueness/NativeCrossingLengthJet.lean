/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCrossingVariation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # The true length jet of a compact normal variation

The speed is the positive square root of the energy density. Its first
jet vanishes and its second jet is precisely half that of the energy
density for a unit-speed base and a pointwise stationary variation.
The differentiation is justified on a common open tube, not at a
collapsed end.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

private theorem sqrt_stationary_jet {f:ℝ→ℝ}(h:ContDiffAt ℝ 2 f 0)
    (h0:f 0=1)(h1:deriv f 0=0):
    deriv (fun e=>Real.sqrt (f e)) 0=0 ∧
    deriv (deriv (fun e=>Real.sqrt (f e))) 0=(deriv (deriv f) 0)/2:=by
  have df:HasDerivAt f (deriv f 0) 0:=(h.differentiableAt (by norm_num)).hasDerivAt
  have df':HasDerivAt (deriv f) (deriv (deriv f) 0) 0:=
    ((h.derivWithin (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have H:HasDerivAt (fun e=>Real.sqrt (f e)) (deriv f 0/(2*Real.sqrt (f 0))) 0:=
    df.sqrt (by rw [h0];norm_num)
  have A:deriv (fun e=>Real.sqrt (f e)) 0=0:=by rw [H.deriv,h1,zero_div]
  have eq:deriv (fun e=>Real.sqrt (f e))=ᶠ[𝓝 0]
      fun e=>deriv f e/(2*Real.sqrt (f e)):=by
    filter_upwards [h.eventually (by norm_num : (2:ℕ∞ω)≠∞),
      h.continuousAt.tendsto.eventually (eventually_ne_nhds (by rw [h0];norm_num : f 0≠0))]
      with e he he0
    exact (((he.differentiableAt (by norm_num)).hasDerivAt).sqrt he0).deriv
  have D:=df'.div (H.const_mul 2) (by rw [h0,Real.sqrt_one];norm_num)
  have E:HasDerivAt (deriv (fun e=>Real.sqrt (f e))) _ 0:=D.congr_of_eventuallyEq eq
  refine ⟨A,?_⟩
  rw [E.deriv,h0,h1,Real.sqrt_one]
  ring

/-- Both jets of the true speed integral of an affine variation,
without assuming minimality. All first energy jets must vanish
pointwise, as for a unit-speed transverse geodesic variation. -/
theorem actual_affine_length_line_jet {μ:ℝ}{F:Fields}{O:Set OrbitPlane}
    (Oo:IsOpen O)(hk:ContDiffOn ℝ ∞ F.k O)
    {q v:ℝ→OrbitPlane}{J:Set ℝ}(Jo:IsOpen J){r:ℝ}(hr:0≤r)(sub:Icc 0 r⊆J)
    (qs:ContDiffOn ℝ ∞ q J)(vs:ContDiffOn ℝ ∞ v J)(img:MapsTo q (Icc 0 r) O)
    (unit:∀t∈Icc 0 r,areaMetric μ F (q t) (deriv q t) (deriv q t)=1)
    (stationary:∀t∈Icc 0 r,deriv (affineAreaEnergy μ F (q t) (deriv q t) (v t) (deriv v t)) 0=0):
    let e:=fun ε:ℝ=>∫t in (0:ℝ)..r,affineAreaEnergy μ F (q t) (deriv q t) (v t) (deriv v t) ε
    let l:=fun ε:ℝ=>∫t in (0:ℝ)..r,Real.sqrt (affineAreaEnergy μ F (q t) (deriv q t) (v t) (deriv v t) ε)
    HasDerivAt l 0 0∧HasDerivAt (deriv l) (deriv (deriv e) 0/2) 0:=by
  let Ξ:=fun z:ℝ×ℝ=>q z.2+z.1•v z.2
  let T:=fun z:ℝ×ℝ=>deriv q z.2+z.1•deriv v z.2
  let Jp:=(univ:Set ℝ)×ˢJ
  have Jpo:IsOpen Jp:=isOpen_univ.prod Jo
  have Ξs:ContDiffOn ℝ ∞ Ξ Jp:=
    (qs.comp contDiffOn_snd (fun z hz=>hz.2)).add
      (contDiffOn_fst.smul (vs.comp contDiffOn_snd (fun z hz=>hz.2)))
  have Ts:ContDiffOn ℝ ∞ T Jp:=
    ((qs.deriv_of_isOpen Jo (by simp)).comp contDiffOn_snd (fun z hz=>hz.2)).add
      (contDiffOn_fst.smul ((vs.deriv_of_isOpen Jo (by simp)).comp contDiffOn_snd (fun z hz=>hz.2)))
  let W:=Jp∩Ξ⁻¹'O
  have Wo:IsOpen W:=Ξs.continuousOn.isOpen_inter_preimage Jpo Oo
  have K:({0}:Set ℝ)×ˢIcc (0:ℝ) r⊆W:=by
    intro z hz
    refine ⟨⟨mem_univ _,sub hz.2⟩,?_⟩
    change q z.2+z.1•v z.2∈O
    rw [mem_singleton_iff.mp hz.1,zero_smul,add_zero]
    exact img hz.2
  let E:=fun z:ℝ×ℝ=>areaMetric μ F (Ξ z) (T z) (T z)
  have Es:ContDiffOn ℝ ∞ E W:=by
    have cΞ:=Ξs.mono (show W⊆Jp from inter_subset_left)
    have cT:=Ts.mono (show W⊆Jp from inter_subset_left)
    have k:=hk.comp cΞ (fun z hz=>hz.2)
    unfold E areaMetric areaScale
    exact ((contDiffOn_const.mul k).exp).mul
      (((contDiffOn_const.mul cT.fst).mul cT.fst).add (cT.snd.mul cT.snd))
  let Wp:=W∩E⁻¹'Ioi 0
  have Wpo:IsOpen Wp:=Es.continuousOn.isOpen_inter_preimage Wo isOpen_Ioi
  have base(t:ℝ)(ht:t∈Icc 0 r):E (0,t)=1:=by
    change areaMetric μ F (q t+0•v t) (deriv q t+0•deriv v t) (deriv q t+0•deriv v t)=1
    simp only [zero_smul,add_zero]
    exact unit t ht
  have Kp:({0}:Set ℝ)×ˢIcc (0:ℝ) r⊆Wp:=by
    intro z hz
    refine ⟨K hz,?_⟩
    change 0<E z
    rw [show z=(0,z.2) from Prod.ext (mem_singleton_iff.mp hz.1) rfl,base _ hz.2]
    norm_num
  obtain ⟨U,V,Uo,Vo,u0,vK,UW⟩:=generalized_tube_lemma isCompact_singleton isCompact_Icc Wpo Kp
  have zo:(0:ℝ)∈U:=u0 (mem_singleton 0)
  have strip:U×ˢIcc (0:ℝ) r⊆Wp:=fun z hz=>UW ⟨hz.1,vK hz.2⟩
  have Ls:ContDiffOn ℝ 2 (fun z=>Real.sqrt (E z)) Wp:=by
    intro z hz
    exact ((Es.contDiffAt (Wo.mem_nhds hz.1)).sqrt (ne_of_gt hz.2)).of_le (by simp) |>.contDiffWithinAt
  have H:=compactInterval_two_jet_has Uo zo hr Wpo strip Ls
  have point(t:ℝ)(ht:t∈Icc 0 r):
      deriv (fun e=>Real.sqrt (E (e,t))) 0=0∧
      deriv (deriv (fun e=>Real.sqrt (E (e,t)))) 0=deriv (deriv (fun e=>E (e,t))) 0/2:=by
    have h:ContDiffAt ℝ 2 (fun e=>E (e,t)) 0:=
      ((Es.contDiffAt (Wo.mem_nhds (K ⟨mem_singleton 0,ht⟩))).comp 0
        (contDiffAt_id.prodMk contDiffAt_const)).of_le (by simp)
    exact sqrt_stationary_jet h (base t ht) (stationary t ht)
  have I1:(∫t in (0:ℝ)..r,deriv (fun e=>Real.sqrt (E (e,t))) 0)=0:=by
    rw [intervalIntegral.integral_congr (fun t ht=>(point t (uIcc_of_le hr ▸ ht)).1)]
    simp
  have I2:(∫t in (0:ℝ)..r,deriv (deriv (fun e=>Real.sqrt (E (e,t)))) 0)=
      (∫t in (0:ℝ)..r,deriv (deriv (fun e=>E (e,t))) 0)/2:=by
    rw [intervalIntegral.integral_congr (fun t ht=>(point t (uIcc_of_le hr ▸ ht)).2),
      intervalIntegral.integral_div]
  rw [I1,I2] at H
  have Q:U×ˢIcc (0:ℝ) r⊆W:=fun z hz=>(strip hz).1
  have G:=compactInterval_two_jet_has Uo zo hr Wo Q (Es.of_le (by simp))
  rw [←G.2.deriv] at H
  exact H

theorem native_crossing_negativeLengthVariation (S:Space)(T:GlobalTwist S)(hJ:T.J≠0)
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
    let l:=fun e:ℝ=>∫t in (0:ℝ)..d,Real.sqrt
      (affineAreaEnergy S.μ F (γ t) (deriv γ t) (W t) (deriv W t) e)
    W 0=0∧W d=0∧
    (∃ε:ℝ,0<ε∧∀e:ℝ,|e|<ε→MapsTo (fun t=>γ t+e•W t) (Icc 0 d) Exterior)∧
    HasDerivAt l 0 0∧∃c<0,HasDerivAt (deriv l) c 0 := by
  obtain ⟨a,b,ap,ab,br,hW₀,hWd,hstationary,hE₁,c,cn,hE₂⟩:=
    native_crossing_negativeVariation S T hJ hr hc reg hin unit acc hcross hx hy htrans h0 h1
  let F:=nativeAreaFields S T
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
  have oo:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
  have kin:ContDiffOn ℝ ∞ F.k Exterior:=by
    intro p hp
    exact (S.a_smooth.contDiffAt.add ((V_smooth S).contDiffAt.log (V_pos S hp).ne')).contDiffWithinAt
  have img:MapsTo γ (Icc 0 d) Exterior:=fun t ht=>hin (dt t ht)
  have dγ(t:ℝ):deriv γ t=deriv q (t+a):=deriv_comp_add_const q a t
  have unit':∀t∈Icc 0 d,areaMetric S.μ F (γ t) (deriv γ t) (deriv γ t)=1:=
    fun t ht=>by rw [dγ];exact unit _ (dt t ht)
  have L:=actual_affine_length_line_jet (μ:=S.μ) oo kin isOpen_Ioo dp.le inc gs Ws img unit' hstationary
  dsimp only at L
  rw [hE₂.deriv] at L
  refine ⟨a,b,ap,ab,br,hW₀,hWd,?_,L.1,c/2,by linarith,L.2⟩
  let Φ:=fun z:ℝ×ℝ=>γ z.2+z.1•W z.2
  have Φc:ContinuousOn Φ (univ×ˢJ):=
    (gs.continuousOn.comp continuousOn_snd (fun z hz=>hz.2)).add
      (continuousOn_fst.smul (Ws.continuousOn.comp continuousOn_snd (fun z hz=>hz.2)))
  let O:=(univ×ˢJ)∩Φ⁻¹'Exterior
  have Oopen:IsOpen O:=Φc.isOpen_inter_preimage (isOpen_univ.prod isOpen_Ioo) oo
  have K:({0}:Set ℝ)×ˢIcc 0 d⊆O:=by
    intro z hz
    refine ⟨⟨mem_univ _,inc hz.2⟩,?_⟩
    change γ z.2+z.1•W z.2∈Exterior
    rw [mem_singleton_iff.mp hz.1,zero_smul,add_zero]
    exact img hz.2
  obtain ⟨U,V,Uo,Vo,u0,vK,UV⟩:=generalized_tube_lemma isCompact_singleton isCompact_Icc Oopen K
  obtain ⟨ε,εp,εU⟩:=Metric.mem_nhds_iff.mp (Uo.mem_nhds (u0 (mem_singleton 0)))
  refine ⟨ε,εp,?_⟩
  intro e he t ht
  have eu:e∈U:=εU (by simpa [Metric.mem_ball,Real.dist_eq] using he)
  exact (UV (show (e,t)∈U×ˢV from ⟨eu,vK ht⟩)).2

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
