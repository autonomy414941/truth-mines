/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.ReferenceRingChart
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.ReferenceMPVacuum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Twisted NHEK ring vacuum, including both axes

The local belt angle untwists the true Cartesian metric. Compact
sections admit the limiting polar meridians in the closure of this
regular chart, so the smooth Ricci identity is global on the tube.
-/
@[expose] public noncomputable section
open Set Matrix Finset Filter TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff Topology
namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

def ringBeltExplicit (ell : ℝ) (w : E) : Matrix I I ℝ :=
  let r := w 1
  let z := w 2
  let G := ringGammaZ z
  let P := 2*(1-z^2)/(1+z^2)
  !![r^2*(P-G),G,0,r*P,0;
     G,0,0,0,0;
     0,0,G/(1-z^2),0,0;
     r*P,0,0,P,0;
     0,0,0,0,ell^2]

lemma ringBeltMetric_explicit (ell : ℝ) {w : E} (hw : w∈ringBelt) :
    ringBeltMetric ell w=ringBeltExplicit ell w := by
  have hD : 1+w 2^2≠0 := by positivity
  have hs : 1-w 2^2≠0 := by nlinarith [hw.1,hw.2]
  have h1 : w 2-1≠0 := by linarith [hw.2]
  have h2 : w 2+1≠0 := by linarith [hw.1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ringBeltMetric,RefBelt.metric,ringBeltGNum,ringBeltGDen,ringBeltExplicit,ringGammaZ] <;>
    field_simp [hD,hs,h1,h2] <;> ring

lemma ringGammaD (w : E) (i : I) : D i (fun y=>ringGammaZ (y 2)) w=w 2*e i 2 := by
  have d := hasFDerivAt_apply (𝕜:=ℝ) (F':=fun _ : I=>ℝ) 2 w
  have h := (((d.pow 2).const_add 1).const_mul (1/2:ℝ))
  have he : (fun y:E=>ringGammaZ (y 2))=fun y:E=>(1/2:ℝ)*(1+y 2^2) := by
    funext y
    unfold ringGammaZ
    ring
  rw [D,Coordinate.partialAlong,he,h.fderiv]
  simp
  ring

lemma ringRscaleD (w : E) (i : I) :
    D i (fun y=>1+ringGammaZ (y 2)*y 1) w=
      ringGammaZ (w 2)*e i 1+w 1*w 2*e i 2 := by
  unfold D
  rw [Coordinate.partialAlong_add e (differentiableAt_const _) (by unfold ringGammaZ;fun_prop),
    Coordinate.partialAlong_const,zero_add,Coordinate.partialAlong_mul e
      (by unfold ringGammaZ;fun_prop) (by fun_prop)]
  change D i (fun y=>ringGammaZ (y 2)) w*w 1+ringGammaZ (w 2)*D i (fun y=>y 1) w=_
  rw [ringGammaD,refD_coord]
  ring

lemma ringChartJ_H {b : ℝ} {w : E} (hw : w∈ringChartDom) (i : I) :
    mpCov (ringH b (ringChart b w)) (fun k=>ringChartJ b w k i)=
      (2*(1-w 2^2)/(1+w 2^2)*e i 3-w 2*e i 2)/ringGammaZ (w 2) := by
  rw [ringH_cov,ringChartJ_w hw,ringChartJ_dPsi hw,ringChartJ_dN3 hw,ringChart_N hw,
    ringChart_sinSq hw,ringChart_gamma hw]
  change (2/(1+w 2^2)*((1-w 2^2)*(e i 3-b*e i 4)+b*(1-w 2^2)*e i 4)-w 2*e i 2)/_=_
  ring

lemma ringChart_pullback (b ell : ℝ) {w : E} (hw : w∈ringChartDom) :
    ringBeltMetric ell w=(ringChartJ b w).transpose*referenceTwistedNHEKRing b ell (ringChart b w)*ringChartJ b w := by
  have hs : 0<1-w 2^2 := by nlinarith [hw.1.1,hw.1.2]
  have hΓ := ringGammaZ_pos (w 2)
  ext i j
  rw [Coordinate.pullback_entry,ringBeltMetric_explicit ell hw.1]
  change _=form (referenceTwistedNHEKRing b ell (ringChart b w))
    (fun l=>ringChartJ b w l i) (fun l=>ringChartJ b w l j)
  rw [referenceRing_form,ringChartJ_time,ringChartJ_time,ringChartJ_dR hw,ringChartJ_dR hw,
    ringRscaleD,ringRscaleD,ringChartJ_H hw,ringChartJ_H hw]
  simp_rw [ringChartJ_dN1 hw,ringChartJ_dN2 hw,ringChartJ_dN3 hw,ringPolar_partial hw.1]
  rw [ringPolarRate_gram hw.1]
  simp_rw [ringChartJ_w hw,ringChartJ_dPsi hw]
  unfold ringF ringKK ringWC ringPC ringPP
  rw [ringChart_gamma hw,ringChart_sinSq hw,ringChart_N hw,ringChart_R hw]
  rw [show 1+ringGammaZ (w 2)*w 1-1=ringGammaZ (w 2)*w 1 by ring]
  fin_cases i <;> fin_cases j <;>
    norm_num [ringBeltExplicit,ringPolar,e,Pi.single_apply,ringGammaZ] <;>
    field_simp [hs.ne',show 1+w 2^2≠0 by positivity] <;> ring

lemma ringChart_dense (b : ℝ) : ringFullDomain ⊆ closure (ringChart b '' ringChartDom) := by
  intro x hx
  let X := proj4 x
  let n := ringUnit3 X
  let c := ringUnit2 X
  let R := ringRho2 X
  let z := n 2
  have hr := ringRho2_pos hx
  have hR : 1/2<R ∧ R<3/2 := hx
  have hn : n 0^2+n 1^2+z^2=1 := ringUnit3_norm hx
  have hc : c 0^2+c 1^2=1 := ringUnit2_norm hx
  have hz1 : -1≤z := by nlinarith [sq_nonneg (n 0),sq_nonneg (n 1)]
  have hz2 : z≤1 := by nlinarith [sq_nonneg (n 0),sq_nonneg (n 1)]
  have hzsq : 0≤1-z^2 := by linarith [sq_nonneg (n 0),sq_nonneg (n 1)]
  have hn' : n 0^2+n 1^2=(Real.sqrt (1-z^2))^2 := by rw [Real.sq_sqrt hzsq];linarith
  obtain ⟨θ,hθc,hθs⟩ := refAngle_exists _ _ _ (Real.sqrt_nonneg (1-z^2)) hn'
  obtain ⟨ψ,hψc,hψs⟩ := refAngle_exists (c 0) (c 1) 1 (by norm_num) (by simpa using hc)
  let zt := fun t : ℝ=>(1-t)*z
  let nt := fun t : ℝ=>![Real.sqrt (1-(zt t)^2)*Real.cos θ,Real.sqrt (1-(zt t)^2)*Real.sin θ,zt t]
  let F := fun t : ℝ=>embed4 (x 0) (ringTube R (nt t) c)
  have hnt : nt 0=n := by
    have he : zt 0=z := by simp [zt]
    ext i
    fin_cases i
    · change Real.sqrt (1-(zt 0)^2)*Real.cos θ=n 0
      rwa [he]
    · change Real.sqrt (1-(zt 0)^2)*Real.sin θ=n 1
      rwa [he]
    · exact he
  have hF0 : F 0=x := by
    unfold F
    rw [hnt]
    change embed4 (x 0) (ringTube (ringRho2 X) (ringUnit3 X) (ringUnit2 X))=x
    rw [ringTube_reconstruct hx,embed4_proj4]
  have hF : Continuous F := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · change Continuous (fun t=>R*(Real.sqrt (1-(zt t)^2)*Real.cos θ))
      unfold zt;fun_prop
    · change Continuous (fun t=>R*(Real.sqrt (1-(zt t)^2)*Real.sin θ))
      unfold zt;fun_prop
    · change Continuous (fun t=>(2+R*zt t)*c 0)
      unfold zt;fun_prop
    · change Continuous (fun t=>(2+R*zt t)*c 1)
      unfold zt;fun_prop
  have him : F '' Ioo (0:ℝ) 1 ⊆ ringChart b '' ringChartDom := by
    rintro _ ⟨t,ht,rfl⟩
    change 0<t ∧ t<1 at ht
    have hzlo : -1<zt t := by
      unfold zt
      nlinarith [mul_nonneg (sub_nonneg.mpr ht.2.le) (show 0≤z+1 by linarith)]
    have hzhi : zt t<1 := by
      unfold zt
      nlinarith [mul_nonneg (sub_nonneg.mpr ht.2.le) (sub_nonneg.mpr hz2)]
    have hg := ringGammaZ_pos (zt t)
    let w : E := ![x 0,(R-1)/ringGammaZ (zt t),zt t,θ+b*ψ,ψ]
    refine ⟨w,?_,?_⟩
    · refine ⟨⟨hzlo,hzhi⟩,?_⟩
      change |ringGammaZ (zt t)*((R-1)/ringGammaZ (zt t))|<1/2
      rw [← mul_div_assoc,mul_div_cancel_left₀ _ hg.ne']
      exact abs_lt.mpr ⟨by linarith [hR.1],by linarith [hR.2]⟩
    · have hro : 1+ringGammaZ (w 2)*w 1=R := by
        change 1+ringGammaZ (zt t)*((R-1)/ringGammaZ (zt t))=R
        rw [← mul_div_assoc,mul_div_cancel_left₀ _ hg.ne']
        ring
      have hang : w 3-b*w 4=θ := by change θ+b*ψ-b*ψ=θ;ring
      have hn' : ringPolar b w=nt t := by
        ext i
        fin_cases i <;> simp [ringPolar,hang,nt,w]
      have hc' : ringPolarCircle w=c := by
        ext i
        fin_cases i
        · change Real.cos ψ=c 0;simpa using hψc
        · change Real.sin ψ=c 1;simpa using hψs
      unfold ringChart F
      rw [hro,hn',hc']
      rfl
  have ht0 : (0:ℝ)∈closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo (zero_ne_one : (0:ℝ)≠1)];exact ⟨le_rfl,zero_le_one⟩
  have hh := mem_closure_image hF.continuousAt ht0
  rw [hF0] at hh
  exact closure_mono him hh

lemma referenceRing_det_ne (b : ℝ) {ell : ℝ} (he : ell≠0) {x : E} (hx : x∈ringFullDomain) :
    (referenceTwistedNHEKRing b ell x).det≠0 :=
  refForm_nondegenerate (referenceRing_symm b ell x) (ringDR_time x) (ringDR_cov_unit hx)
    (referenceRing_gaussian_null b ell hx) (fun _ hw ht hn=>referenceRing_section_pos he hx hw ht hn)

theorem referenceRing_vacuum (b : ℝ) {ell : ℝ} (he : ell≠0) {x : E} (hx : x∈ringFullDomain) (i j : I) :
    Coordinate.ricci (Coordinate.riemann D (Coordinate.christoffel D (referenceTwistedNHEKRing b ell))) x i j=0 := by
  apply Coordinate.ricci_eq_zero_of_dense_chart_pullback e refProj refFrame
    ringChartDom_open ringFullDomain_open
    (ringChart_smooth b) (ringChart_mapsTo b) (ringChart_dense b)
    (referenceRing_smooth b ell) (fun y _=>referenceRing_symm b ell y)
    (fun i j=>(RefBelt.metric_smooth (ringBeltGNum ell) (ringBeltGDen ell)
       (fun _ hy=>(ringBelt_denominators he hy).1) i j).mono (fun _ h=>h.1))
    (fun y hy=>ringChart_pullback b ell hy)
    (fun _ hy=>ringBelt_det_ne he hy.1)
    (fun _ hy=>referenceRing_det_ne b he hy)
    (fun _ hy=>ringBelt_ricci_zero he hy.1) x hx

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
