/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHarmonicGaugeAssembly
import Mathlib.Tactic

/-! # Triviality of the residual harmonic coordinate change

The horizontal flux of the Cauchy–Riemann equation removes the
moving-modulus displacement. Dirichlet ends and Neumann axis edges
then give the actual smooth energy identity on the full rectangle.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff BigOperators Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem harmonicGauge_endConstant_zero (μ:ℝ)(hμ:0<μ)(G:ConformalGauge)
    (hCR:GaugeCR μ G closedOrbitRect2)
    (hη:∀x,G.η (x,0)=0∧G.η (x,Real.pi)=0)
    {c:ℝ}(hu:∀y∈Icc (0:ℝ) Real.pi,G.u (0,y)=0∧G.u (Real.pi,y)=c):c=0:=by
  let flux:Fin 2→OrbitPlane→ℝ:=fun i=>if i=0 then G.u else fun p=> -G.η p
  have F0:flux 0=G.u:=by simp [flux]
  have F1:flux 1=fun p=> -G.η p:=by simp [flux]
  have fs : ∀ i,ContDiff ℝ ∞ (flux i):=by
    intro i
    fin_cases i
    · change ContDiff ℝ ∞ (flux 0)
      rw [F0];exact G.us
    · change ContDiff ℝ ∞ (flux 1)
      rw [F1];exact G.ηs.neg
  have I: (∫p in closedOrbitRect2,divergence μ flux p)=0:=by
    calc _=∫p in closedOrbitRect2,(0:ℝ):=by
          apply MeasureTheory.setIntegral_congr_fun (by exact isClosed_Icc.prod isClosed_Icc |>.measurableSet)
          intro p hp
          unfold divergence
          simp only [Fin.sum_univ_two,F0,F1]
          have E:(fun q=> -G.η q)=fun q=>(-1:ℝ)*G.η q:=by funext q;ring
          rw [E,d_scale μ 1 (-1) (G.ηs.differentiable (by simp) p),(hCR p hp).1]
          ring
      _=0:=by simp
  rw [integral_divergence_boundary μ flux fs,F0,F1] at I
  have A:(∫y in (0:ℝ)..Real.pi,G.u (Real.pi,y)-G.u (0,y))=Real.pi*c:=by
    calc _=∫y in (0:ℝ)..Real.pi,c:=by
          apply intervalIntegral.integral_congr
          intro y hy
          have H:=hu y (by simpa [uIcc_of_le Real.pi_pos.le] using hy)
          change G.u (Real.pi,y)-G.u (0,y)=c
          rw [H.1,H.2,sub_zero]
      _=Real.pi*c:=by simp [mul_comm]
  have B:(∫x in (0:ℝ)..Real.pi,-G.η (x,Real.pi)- -G.η (x,0))=0:=by
    calc _=∫x in (0:ℝ)..Real.pi,(0:ℝ):=by
          apply intervalIntegral.integral_congr
          intro x _
          change -G.η (x,Real.pi)- -G.η (x,0)=0
          rw [(hη x).1,(hη x).2]
          ring
      _=0:=by simp
  dsimp only at I
  rw [A,B,add_zero] at I
  exact (mul_eq_zero.mp ((mul_eq_zero.mp I).resolve_left (inv_ne_zero hμ.ne'))).resolve_left Real.pi_ne_zero

theorem gauge_deriv_zero_const (μ:ℝ)(hμ:0<μ){f:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)
    (hd:∀p∈Exterior,∀i,d μ i f p=0):
    ∃c:ℝ,∀p∈closedOrbitRect2,f p=c:=by
  have fd(p:OrbitPlane)(hp:p∈Exterior):fderiv ℝ f p=0:=by
    have hdx:=hd p hp 0
    have hdy:=hd p hp 1
    rw [d0] at hdx
    have hx0:dxConformal f p=0:=(mul_eq_zero.mp hdx).resolve_left (inv_ne_zero hμ.ne')
    apply ContinuousLinearMap.ext
    intro w
    change (fderiv ℝ f p) w=0
    have ev:w=w.1•(1,0)+w.2•(0,1):=by ext <;> simp
    rw [ev,map_add,map_smul,map_smul]
    change w.1*dxConformal f p+w.2*dyConformal f p=0
    rw [hx0,show dyConformal f p=0 from hdy,mul_zero,mul_zero,add_zero]
  obtain ⟨c,hc⟩:=(isOpen_Ioo.prod isOpen_Ioo).exists_is_const_of_fderiv_eq_zero
    ((convex_Ioo (0:ℝ) Real.pi).prod (convex_Ioo 0 Real.pi)).isPreconnected
      (fs.differentiable (by simp)).differentiableOn fd
  exact ⟨c,continuousOn_orbitRect_eq_of_Ioo_eq Real.pi_pos Real.pi_pos fs.continuous.continuousOn
      continuous_const.continuousOn hc⟩

theorem harmonicGauge_trivial (μ:ℝ)(hμ:0<μ)(G:ConformalGauge)
    (hCR:GaugeCR μ G closedOrbitRect2)
    (hη:∀x,G.η (x,0)=0∧G.η (x,Real.pi)=0)
    {c:ℝ}(hu:∀y∈Icc (0:ℝ) Real.pi,G.u (0,y)=0∧G.u (Real.pi,y)=c):
    c=0 ∧ (∀p∈closedOrbitRect2,G.u p=0∧G.η p=0):=by
  have hc:=harmonicGauge_endConstant_zero μ hμ G hCR hη hu
  have ext:GaugeCR μ G Exterior:=fun p hp=>hCR p ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩
  let flux:Fin 2→OrbitPlane→ℝ:=fun i p=>G.u p*d μ i G.u p
  have fs : ∀i,ContDiff ℝ ∞ (flux i):=fun i=>G.us.mul (regularVariation_d_smooth μ i G.us)
  have hdu(x y:ℝ)(hy:y=0∨y=Real.pi):d μ 0 G.η (x,y)=0:=by
    have D:=sliceX_hasDeriv G.ηs x y
    have E:(fun t=>G.η (t,y))=fun _=>0:=by
      funext t
      rcases hy with rfl|rfl
      · exact (hη t).1
      · exact (hη t).2
    rw [E] at D
    have H:=D.unique (hasDerivAt_const x (0:ℝ))
    rw [d0]
    change μ⁻¹*orbD 0 G.η (x,y)=0
    rw [H,mul_zero]
  have I:=integral_divergence_zero_boundary μ flux fs
    (fun y hy=>by
      change G.u (Real.pi,y)*d μ 0 G.u (Real.pi,y)=G.u (0,y)*d μ 0 G.u (0,y)
      rw [(hu y hy).1,(hu y hy).2,hc,zero_mul,zero_mul])
    (fun x hx=>by
      have L:=(hCR (x,0) ⟨hx,⟨le_rfl,Real.pi_pos.le⟩⟩).2
      have R:=(hCR (x,Real.pi) ⟨hx,⟨Real.pi_pos.le,le_rfl⟩⟩).2
      rw [hdu x 0 (Or.inl rfl),neg_zero] at L
      rw [hdu x Real.pi (Or.inr rfl),neg_zero] at R
      change G.u (x,Real.pi)*d μ 1 G.u (x,Real.pi)=G.u (x,0)*d μ 1 G.u (x,0)
      rw [L,R,mul_zero,mul_zero])
  have energy(p:OrbitPlane)(hp:p∈Exterior):divergence μ flux p=
      (d μ 0 G.u p)^2+(d μ 1 G.u p)^2:=by
    have H:laplacian μ G.u p=0:=(gauge_harmonic μ G (isOpen_Ioo.prod isOpen_Ioo) ext hp).1
    unfold laplacian divergence at H
    simp only [Fin.sum_univ_two] at H
    unfold divergence flux
    simp only [Fin.sum_univ_two]
    rw [d_product μ 0 (G.us.differentiable (by simp) p)
      ((regularVariation_d_smooth μ 0 G.us).differentiable (by simp) p),
      d_product μ 1 (G.us.differentiable (by simp) p)
      ((regularVariation_d_smooth μ 1 G.us).differentiable (by simp) p)]
    linear_combination G.u p*H
  have dc:Continuous (divergence μ flux):=by
    unfold divergence
    simp only [Fin.sum_univ_two]
    exact (regularVariation_d_smooth μ 0 (fs 0)).continuous.add (regularVariation_d_smooth μ 1 (fs 1)).continuous
  have hpos:∀p∈closedOrbitRect2,0≤divergence μ flux p:=
    continuousOn_orbitRect_nonneg_of_Ioo_nonneg Real.pi_pos Real.pi_pos dc.continuousOn
      (fun p hp=>by rw [energy p hp]; positivity)
  have Hz:=nonneg_continuousOn_eq_zero_of_rect_integral_eq_zero Real.pi_pos Real.pi_pos dc.continuousOn hpos I
  have D:∀p∈Exterior,∀i,d μ i G.u p=0:=by
    intro p hp i
    have H:=Hz p ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩
    rw [energy p hp] at H
    fin_cases i
    · change d μ 0 G.u p=0
      nlinarith only [H,sq_nonneg (d μ 1 G.u p)]
    · change d μ 1 G.u p=0
      nlinarith only [H,sq_nonneg (d μ 0 G.u p)]
  have E:∀p∈Exterior,∀i,d μ i G.η p=0:=by
    intro p hp i
    have H:=ext p hp
    fin_cases i
    · change d μ 0 G.η p=0
      rw [D p hp 1] at H
      linarith [H.2]
    · change d μ 1 G.η p=0
      rw [←H.1,D p hp 0]
  obtain ⟨a,ha⟩:=gauge_deriv_zero_const μ hμ G.us D
  obtain ⟨b,hb⟩:=gauge_deriv_zero_const μ hμ G.ηs E
  have z:(0,0)∈closedOrbitRect2:=⟨⟨le_rfl,Real.pi_pos.le⟩,⟨le_rfl,Real.pi_pos.le⟩⟩
  have a0:a=0:=(ha _ z).symm.trans ((hu 0 z.2).1)
  have b0:b=0:=(hb _ z).symm.trans ((hη 0).1)
  exact ⟨hc,fun p hp=>⟨(ha p hp).trans a0,(hb p hp).trans b0⟩⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
