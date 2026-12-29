module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.PrincipalGaussArea
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.UnshiftedExactFrame
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.ReferenceJet
import Mathlib.Tactic

/-! # Non-vacuity of the unreduced Weyl comparison class

This theorem constructs the curvature fields of the same metric whose
positive gap is tested. It proves their full equations on the actual
oriented coordinates; its inputs contain only the root-coordinate ODEs. -/
@[expose] public section
noncomputable section
open Complex Filter
open scoped ComplexConjugate Topology
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
open FourCurrent Gauge Radial

theorem genuine_frame {l M a R U z} (hl:0≤l) (hM:0≤M)
    (charts : ∀ᶠ v in 𝓝 z,ChartPoint l M a R U v) :
    let b:=metricFrame l M a R U
    0<b.U z ∧ 0<b.V z ∧ b.Regular z ∧ b.Equations (3*l) z := by
  intro b
  let f:=referenceFields l M a R U;let r:=R z.re;let u:=U z.im
  have p:=charts.self_of_nhds
  have m:=mode_values p hl hM
  have sign:=exterior_signs hl hM p.radius p.axis p.radial
  have smooth:=smooth_potentials hl hM p.radius p.axis p.radial
  have vr:=Real.sqrt_pos.mpr sign.1
  have cr:=p.rLine.differentiableAt.comp z Complex.reCLM.differentiableAt
  have cu:=p.uLine.differentiableAt.comp z Complex.imCLM.differentiableAt
  have chart : DifferentiableAt ℝ (coord R U) z:=cr.prodMk cu
  have vv : DifferentiableAt ℝ b.V z:=by
    have h:=(smooth.axial.sqrt sign.1.ne').comp z chart
    exact h
  have uu : DifferentiableAt ℝ b.U z:=by
    change DifferentiableAt ℝ (fun y=>rho l M a (R y.re) (U y.im)/b.V y) z
    simp only [div_eq_mul_inv];exact (smooth.rho.comp z chart).mul (vv.inv vr.ne')
  have aa : DifferentiableAt ℝ b.a z:=by
    have h' := (smooth.sig.log sign.2.2.ne').comp z chart
    have h : DifferentiableAt ℝ (fun w:ℂ=>Real.log (sig a (R w.re) (U w.im))) z := h'
    change DifferentiableAt ℝ (fun w:ℂ=>Real.log (sig a (R w.re) (U w.im))/2) z
    simp only [div_eq_mul_inv]
    exact h.mul (differentiableAt_const _)
  have yy : DifferentiableAt ℝ b.Y z:=by
    have h:=smooth.twist.comp z chart
    exact h
  have bo : DifferentiableAt ℝ b.boost z:=by
    have h:=smooth.boost.comp z chart
    exact h
  have A : b.A=ᶠ[𝓝 z] f.A:=by filter_upwards [charts] with w c using (mode_values c hl hM).chiralP
  have C : b.C=ᶠ[𝓝 z] f.C:=by filter_upwards [charts] with w c using (mode_values c hl hM).chiralM
  have L : b.L z=f.L z:=m.density
  have B : b.B z=f.B z:=m.potential
  have av:=A.eq_of_nhds;have cv:=C.eq_of_nhds
  have j:=(exact_jet R U hl hM p.radius p.axis p.radial p.rLine p.uLine).2.1
  have w1:=weyl_transport (t:=1) R U p.radius p.rLine p.uLine
  have w2:=weyl_transport (t:=-1) R U p.radius p.rLine p.uLine
  have cur:=ricci_curl hl hM charts
  have ar:=physical_area hl hM charts
  have re : b.Regular z:=⟨uu,vv,aa,yy,bo,j.da.congr_of_eventuallyEq A,
    j.dc.congr_of_eventuallyEq C,cur.connection,ar.1,cur.hp,cur.hm,w1.1,w1.1.neg,w1.1.neg⟩
  have aZ : b.A=ᶠ[𝓝 z] fun v=>b.H I v+conj (b.B v)-conj (b.L v):=by
    filter_upwards [charts] with v c
    have s:=mode_values c hl hM;rw [s.frameP,s.plus]
  have cZ : b.C=ᶠ[𝓝 z] fun v=>b.H (-I) v-b.B v-b.L v:=by
    filter_upwards [charts] with v c
    have s:=mode_values c hl hM;rw [s.frameM,s.minus]
  refine ⟨div_pos sign.2.1 vr,vr,re,OrbitFrame.exact_equations re rfl rfl aZ cZ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (physical_gauss p hl hM)⟩
  · rw [chiral_congr _ A,B,L,av];exact j.connectionA
  · rw [chiral_congr _ C,B,L,cv];exact j.connectionC
  · rw [m.plus,sub_add_cancel];simpa only [b,metricFrame,principalWeyl,qMode,Complex.ofReal_one,mul_one] using w1.2
  · rw [m.minus,sub_add_cancel];simpa only [b,metricFrame,principalWeyl,qMode,Complex.ofReal_neg,Complex.ofReal_one,mul_neg,mul_one] using w2.2
  · simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat,mul_div_cancel_left₀ _ (by norm_num : (3:ℂ)≠0)] using cur.ricciP
  · simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat,mul_div_cancel_left₀ _ (by norm_num : (3:ℂ)≠0)] using cur.ricciM
  · exact cur.curlP
  · exact cur.curlM
  · simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat] using ar.2.1
  · simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat] using ar.2.2

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
