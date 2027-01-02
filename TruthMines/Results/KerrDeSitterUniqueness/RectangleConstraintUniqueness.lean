/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.RouthianNoether
public import TruthMines.Results.KerrDeSitterUniqueness.PhysicalBlockJets
import TruthMines.Results.KerrDeSitterUniqueness.FrameDefectDirichletUniqueness
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Tactic

/-! # Uniqueness for the augmented rectangle constraint

The anisotropic Cauchy--Riemann operator is the actual conformal
operator used by the reduced Einstein equations. A continuous
constraint with zero real boundary values and vanishing
antiholomorphic derivative is a purely imaginary constant. The
three corner values then remove the three range-correction
parameters. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Complex
open scoped ContDiff Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness

private theorem rect_closure : closure Exterior=closedOrbitRect2:=by
  unfold Exterior closedOrbitRect2
  rw [closure_prod_eq,closure_Ioo Real.pi_pos.ne]

private theorem rect_open : IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo

private theorem localMax_second_nonpos {f:ℝ→ℝ} {x:ℝ}
    (h:IsLocalMax f x)(hc:ContinuousAt f x):
    deriv (deriv f) x≤0:=by
  by_contra! hn
  have hm:=isLocalMin_of_deriv_deriv_pos hn h.deriv_eq_zero hc
  have E:f=ᶠ[𝓝 x] fun _=>f x:=by
    filter_upwards [h,hm] with q hq kq using le_antisymm hq kq
  have H:=E.deriv.deriv_eq
  simp at H
  linarith

private theorem sliceXX {u:OrbitPlane→ℝ} (hu:ContDiffOn ℝ 2 u Exterior)
    {p:OrbitPlane}(hp:p∈Exterior):
    deriv (deriv (fun x=>u (x,p.2))) p.1=dxConformal (dxConformal u) p:=by
  have E:deriv (fun x=>u (x,p.2))=ᶠ[𝓝 p.1] fun x=>dxConformal u (x,p.2):=by
    filter_upwards [isOpen_Ioo.mem_nhds hp.1] with x hx
    have H:=hu.contDiffAt (rect_open.mem_nhds (show (x,p.2)∈Exterior from ⟨hx,hp.2⟩))
    exact (hasDerivAt_slice_first (H.differentiableAt (by decide))).deriv
  rw [E.deriv_eq]
  have s:=contDiffOn_dxConformal (k:=1) rect_open hu
  exact (hasDerivAt_slice_first ((s.contDiffAt (rect_open.mem_nhds hp)).differentiableAt (by decide))).deriv

private theorem sliceYY {u:OrbitPlane→ℝ} (hu:ContDiffOn ℝ 2 u Exterior)
    {p:OrbitPlane}(hp:p∈Exterior):
    deriv (deriv (fun y=>u (p.1,y))) p.2=dyConformal (dyConformal u) p:=by
  have E:deriv (fun y=>u (p.1,y))=ᶠ[𝓝 p.2] fun y=>dyConformal u (p.1,y):=by
    filter_upwards [isOpen_Ioo.mem_nhds hp.2] with y hy
    have H:=hu.contDiffAt (rect_open.mem_nhds (show (p.1,y)∈Exterior from ⟨hp.1,hy⟩))
    exact (hasDerivAt_slice_second (H.differentiableAt (by decide))).deriv
  rw [E.deriv_eq]
  have s:=contDiffOn_dyConformal (k:=1) rect_open hu
  exact (hasDerivAt_slice_second ((s.contDiffAt (rect_open.mem_nhds hp)).differentiableAt (by decide))).deriv

/-- The elementary strict barrier proof of the weak maximum principle
on the actual bounded conformal rectangle. -/
private theorem harmonicRectangle_le_zero {μ:ℝ}(hμ:0<μ){u:OrbitPlane→ℝ}
    (uc:ContinuousOn u closedOrbitRect2)(us:ContDiffOn ℝ 2 u Exterior)
    (hEq:∀p∈Exterior,conformalLaplacian μ u p=0)
    (hb:∀p∈closedOrbitRect2,p∉Exterior→u p≤0):
    ∀p∈closedOrbitRect2,u p≤0:=by
  intro p hp
  by_contra! hn
  let ε:=u p/(2*Real.pi^2)
  have ε0:0<ε:=div_pos hn (by positivity)
  let w:=fun q=>u q+ε*q.1^2
  have wc:ContinuousOn w closedOrbitRect2:=uc.add ((continuous_const.mul (continuous_fst.pow 2)).continuousOn)
  have ws:ContDiffOn ℝ 2 w Exterior:=us.add ((contDiff_const.mul (contDiff_fst.pow 2)).contDiffOn)
  have K:IsCompact closedOrbitRect2:=isCompact_Icc.prod isCompact_Icc
  obtain ⟨q,hq,hmax⟩:=K.exists_isMaxOn ⟨p,hp⟩ wc
  have qi:q∉Exterior:=by
    intro hi
    have hx:IsLocalMax (fun t=>w (t,q.2)) q.1:=by
      filter_upwards [isOpen_Ioo.mem_nhds hi.1] with t ht
      exact hmax ⟨Ioo_subset_Icc_self ht,hq.2⟩
    have hy:IsLocalMax (fun t=>w (q.1,t)) q.2:=by
      filter_upwards [isOpen_Ioo.mem_nhds hi.2] with t ht
      exact hmax ⟨hq.1,Ioo_subset_Icc_self ht⟩
    have H:=ws.contDiffAt (rect_open.mem_nhds hi)
    have wxx:=localMax_second_nonpos hx (H.continuousAt.comp
      (continuous_id.prodMk continuous_const).continuousAt)
    have wyy:=localMax_second_nonpos hy (H.continuousAt.comp
      (continuous_const.prodMk continuous_id).continuousAt)
    rw [sliceXX ws hi] at wxx
    rw [sliceYY ws hi] at wyy
    have E0:dxConformal w=ᶠ[𝓝 q] fun t=>dxConformal u t+2*ε*t.1:=by
      filter_upwards [rect_open.mem_nhds hi] with t ht
      have H:=hasDerivAt_slice_first ((us.contDiffAt (rect_open.mem_nhds ht)).differentiableAt (by decide))
      have J:=((hasDerivAt_id t.1).pow 2).const_mul ε
      have W:=hasDerivAt_slice_first ((ws.contDiffAt (rect_open.mem_nhds ht)).differentiableAt (by decide))
      have F:=W.unique (H.add J)
      change dxConformal w t=dxConformal u t+2*ε*t.1
      change dxConformal w t=dxConformal u t+ε*(2*t.1^((2:ℕ)-1)*1) at F
      rw [F]
      norm_num
      ring
    have E1:dyConformal w=ᶠ[𝓝 q] dyConformal u:=by
      filter_upwards [rect_open.mem_nhds hi] with t ht
      have H:=hasDerivAt_slice_second ((us.contDiffAt (rect_open.mem_nhds ht)).differentiableAt (by decide))
      have W:=hasDerivAt_slice_second ((ws.contDiffAt (rect_open.mem_nhds ht)).differentiableAt (by decide))
      exact W.unique (H.add_const (ε*t.1^2))
    have Udx:=((contDiffOn_dxConformal (k:=1) rect_open us).contDiffAt
      (rect_open.mem_nhds hi)).differentiableAt (by decide)
    have H0:dxConformal (dxConformal w) q=dxConformal (dxConformal u) q+2*ε:=by
      unfold dxConformal
      rw [directional_congr (directions 0) E0]
      have J:HasDerivAt (fun t:ℝ=>2*ε*t) (2*ε) q.1:=by
        simpa using ((hasDerivAt_id q.1).const_mul (2*ε))
      have d:HasDerivAt (fun t=>dxConformal u (t,q.2)+2*ε*t)
          (dxConformal (dxConformal u) q+2*ε) q.1:=
        (hasDerivAt_slice_first Udx).add J
      have D: DifferentiableAt ℝ (fun t=>dxConformal u t+2*ε*t.1) q :=
        Udx.add ((differentiableAt_const (c:=2*ε)).mul differentiableAt_fst)
      exact ((hasDerivAt_slice_first D).unique d)
    have H1:dyConformal (dyConformal w) q=dyConformal (dyConformal u) q:=
      directional_congr (directions 1) E1
    rw [H0] at wxx
    rw [H1] at wyy
    have Ux:dxConformal (dxConformal u) q<0:=by linarith
    have eq:=hEq q hi
    unfold conformalLaplacian at eq
    have N:=mul_neg_of_pos_of_neg (show 0<μ⁻¹^2 by positivity) Ux
    linarith
  have bw:u q≤0:=hb q hq qi
  have qsq:q.1^2≤Real.pi^2:= (sq_le_sq₀ hq.1.1 Real.pi_pos.le).2 hq.1.2
  have hbound:w q≤ε*Real.pi^2:=by dsimp [w];nlinarith only [bw,mul_le_mul_of_nonneg_left qsq ε0.le]
  have hpw:u p≤w p:=by dsimp [w];nlinarith only [mul_nonneg ε0.le (sq_nonneg p.1)]
  have E:=hpw.trans ((hmax hp).trans hbound)
  have e:ε*Real.pi^2=u p/2:=by dsimp [ε];field_simp [Real.pi_pos.ne']
  rw [e] at E
  linarith

theorem harmonicRectangle_zero {μ:ℝ}(hμ:0<μ){u:OrbitPlane→ℝ}
    (uc:ContinuousOn u closedOrbitRect2)(us:ContDiffOn ℝ 2 u Exterior)
    (hEq:∀p∈Exterior,conformalLaplacian μ u p=0)
    (hb:∀p∈closedOrbitRect2,p∉Exterior→u p=0):
    ∀p∈closedOrbitRect2,u p=0:=by
  have h1:=harmonicRectangle_le_zero hμ uc us hEq (fun p hp h=>le_of_eq (hb p hp h))
  have E:∀p∈Exterior,conformalLaplacian μ (fun q=> -u q) p=0:=by
    intro p hp
    have dx:dxConformal (fun q=>-u q)=fun q=>-dxConformal u q:=by
      funext q; simp [dxConformal,directional,fderiv_fun_neg]
    have dy:dyConformal (fun q=>-u q)=fun q=>-dyConformal u q:=by
      funext q; simp [dyConformal,directional,fderiv_fun_neg]
    unfold conformalLaplacian
    rw [dx,dy]
    have H:=hEq p hp
    unfold conformalLaplacian at H
    have dx' : dxConformal (fun q=>-dxConformal u q) p = -dxConformal (dxConformal u) p:=by
      unfold dxConformal directional
      rw [fderiv_fun_neg]
      rfl
    have dy' : dyConformal (fun q=>-dyConformal u q) p = -dyConformal (dyConformal u) p:=by
      unfold dyConformal directional
      rw [fderiv_fun_neg]
      rfl
    rw [dx',dy']
    linarith
  have h2:=harmonicRectangle_le_zero hμ uc.neg us.neg E (fun p hp h=>by simp [hb p hp h])
  intro p hp
  exact le_antisymm (h1 p hp) (neg_nonpos.mp (h2 p hp))

theorem dbar_zero_imaginary_constant {μ:ℝ}(hμ:0<μ){F:OrbitPlane→ℂ}
    (Fc:ContinuousOn F closedOrbitRect2)
    (Fre:ContDiffOn ℝ 2 (fun p=>(F p).re) Exterior)
    (Fim:ContDiffOn ℝ 2 (fun p=>(F p).im) Exterior)
    (he:∀p∈Exterior,dbarConformal μ F p=0)
    (hb:∀p∈closedOrbitRect2,p∉Exterior→(F p).re=0):
    ∃ c:ℝ,∀p∈closedOrbitRect2,F p=Complex.I*(c:ℂ):=by
  have elap(p:OrbitPlane)(hp:p∈Exterior):conformalLaplacian μ (fun q=>(F q).re) p=0:=by
    have Z:dbarConformal μ F=ᶠ[𝓝 p] fun _=>0:=
      Filter.eventually_of_mem (rect_open.mem_nhds hp) he
    have H:=dzConformal_dbarConformal_eq_quarter_laplacian μ
      (Fre.contDiffAt (rect_open.mem_nhds hp)) (Fim.contDiffAt (rect_open.mem_nhds hp))
    have Zr:(fun q=>(dbarConformal μ F q).re)=ᶠ[𝓝 p] fun _=>0:=by
      filter_upwards [Z] with q hq; rw [hq];rfl
    have Zi:(fun q=>(dbarConformal μ F q).im)=ᶠ[𝓝 p] fun _=>0:=by
      filter_upwards [Z] with q hq; rw [hq];rfl
    have K:dzConformal μ (dbarConformal μ F) p=0:=by
      unfold dzConformal dxConformal dyConformal
      rw [directional_congr _ Zr,directional_congr _ Zr,directional_congr _ Zi,directional_congr _ Zi]
      simp [directional_const]
    rw [K] at H
    have A:=congrArg Complex.re H
    simp [Complex.mul_re,Complex.add_re] at A
    linarith
  have re0:=harmonicRectangle_zero hμ (Complex.continuous_re.comp_continuousOn Fc) Fre elap hb
  have fd(p:OrbitPlane)(hp:p∈Exterior):fderiv ℝ (fun q=>(F q).im) p=0:=by
    have Z:(fun q=>(F q).re)=ᶠ[𝓝 p] fun _=>0:=by
      filter_upwards [rect_open.mem_nhds hp] with q hq
      exact re0 q ⟨Ioo_subset_Icc_self hq.1,Ioo_subset_Icc_self hq.2⟩
    have x0:dxConformal (fun q=>(F q).re) p=0:=by
      unfold dxConformal;rw [directional_congr _ Z,directional_const]
    have y0:dyConformal (fun q=>(F q).re) p=0:=by
      unfold dyConformal;rw [directional_congr _ Z,directional_const]
    have E:=he p hp
    unfold dbarConformal at E
    rw [x0,y0] at E
    have A:=congrArg Complex.re E
    have B:=congrArg Complex.im E
    simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im] at A B
    have hdy:dyConformal (fun q=>(F q).im) p=0:=by linarith
    have hdx:dxConformal (fun q=>(F q).im) p=0:=by
      exact B.resolve_left hμ.ne'
    apply ContinuousLinearMap.ext
    intro v
    change (fderiv ℝ (fun q=>(F q).im) p) v=0
    have ev:v=v.1•(1,0)+v.2•(0,1):=by ext <;> simp
    rw [ev,map_add,map_smul,map_smul]
    change v.1*dxConformal (fun q=>(F q).im) p+v.2*dyConformal (fun q=>(F q).im) p=0
    rw [hdx,hdy,mul_zero,mul_zero,add_zero]
  obtain ⟨c,hc⟩:=rect_open.exists_is_const_of_fderiv_eq_zero
    ((convex_Ioo (0:ℝ) Real.pi).prod (convex_Ioo 0 Real.pi)).isPreconnected
    (Fim.differentiableOn (by decide)) (fun p hp=>fd p hp)
  have Hc:Set.EqOn (fun p=>(F p).im) (fun _=>c) Exterior:=hc
  have h' := Hc.of_subset_closure
    (Complex.continuous_im.comp_continuousOn Fc) continuousOn_const
    (fun p hp=>⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩)
    (fun p hp=>rect_closure ▸ hp)
  exact ⟨c,fun p hp=>Complex.ext (by simpa using re0 p hp) (by simpa using h' hp)⟩

end TruthMines.Results.KerrDeSitterUniqueness
