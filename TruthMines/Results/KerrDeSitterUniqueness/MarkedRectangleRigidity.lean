module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Tactic

/-! # Conformal rigidity of two marked orbit rectangles

The four marked sides, not an assumed extension of the coordinate
differential, determine the aspect ratio and the conformal map.
The proof uses Cauchy--Goursat and the maximum modulus principle. -/

@[expose] public noncomputable section
open Set Complex MeasureTheory Bornology Metric
open scoped Topology Interval
namespace TruthMines.Results.KerrDeSitterUniqueness.MarkedRectangle

abbrev box (L H : ℝ) : Set ℂ := Icc 0 L ×ℂ Icc 0 H
abbrev inside (L H : ℝ) : Set ℂ := Ioo 0 L ×ℂ Ioo 0 H

private theorem integrate_re {f:ℝ→ℂ}{a b:ℝ}(hf:IntervalIntegrable f volume a b):
    (∫ x in a..b, f x).re = ∫ x in a..b,(f x).re:=by
  exact ((Complex.reCLM).intervalIntegral_comp_comm hf).symm

private theorem integrate_im {f:ℝ→ℂ}{a b:ℝ}(hf:IntervalIntegrable f volume a b):
    (∫ x in a..b, f x).im = ∫ x in a..b,(f x).im:=by
  exact ((Complex.imCLM).intervalIntegral_comp_comm hf).symm

theorem width_relation (L K H H':ℝ)(hL:0<L)(hH:0<H)(f:ℂ→ℂ)
    (hc:ContinuousOn f (box L H))(hd:DifferentiableOn ℂ f (inside L H))
    (hb:∀ x∈Icc 0 L,(f (x:ℂ)).im=0)
    (ht:∀ x∈Icc 0 L,(f ((x:ℂ)+H*I)).im=H')
    (hl:∀ y∈Icc 0 H,(f ((y:ℂ)*I)).re=0)
    (hr:∀ y∈Icc 0 H,(f ((L:ℂ)+y*I)).re=K): K*H=L*H':=by
  let z:ℂ:=(L:ℂ)+H*I
  have c:=Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f 0 z
    (by simpa [z,uIcc,hL.le,hH.le,box] using hc)
    (by simpa [z,hL.le,hH.le,inside] using hd)
  simp only [z,Complex.zero_re,Complex.zero_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,I_re,I_im,
    mul_zero,mul_one,zero_mul,zero_add,add_zero,sub_zero,ofReal_zero,zero_add] at c
  have c₀:IntervalIntegrable (fun x:ℝ=>f (x:ℂ)) volume 0 L:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hL.le]
    exact hc.comp Complex.continuous_ofReal.continuousOn (by
      intro x hx; exact ⟨by simpa using hx,by simpa using hH.le⟩)
  have c₁:IntervalIntegrable (fun x:ℝ=>f ((x:ℂ)+H*I)) volume 0 L:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hL.le]
    exact hc.comp (Complex.continuous_ofReal.add continuous_const).continuousOn (by
      intro x hx; exact ⟨by simpa using hx,by simpa using hH.le⟩)
  have c₂:IntervalIntegrable (fun y:ℝ=>f ((L:ℂ)+y*I)) volume 0 H:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hH.le]
    exact hc.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn (by
      intro y hy; exact ⟨by simpa using hL.le,by simpa using hy⟩)
  have c₃:IntervalIntegrable (fun y:ℝ=>f ((y:ℂ)*I)) volume 0 H:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hH.le]
    exact hc.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn (by
      intro y hy; exact ⟨by simpa using hL.le,by simpa using hy⟩)
  have e:=congrArg Complex.im c
  simp only [Complex.sub_im,Complex.add_im,smul_eq_mul,Complex.mul_im,
    Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,Complex.zero_im] at e
  rw [integrate_im c₀,integrate_im c₁,integrate_re c₂,integrate_re c₃] at e
  have b:(∫ x in 0..L,(f (x:ℂ)).im)=0:=by
    rw [intervalIntegral.integral_congr (g:=fun _=>0) (by rw [uIcc_of_le hL.le]; exact hb)]
    simp
  have t:(∫ x in 0..L,(f ((x:ℂ)+H*I)).im)=L*H':=by
    rw [intervalIntegral.integral_congr (g:=fun _=>H') (by rw [uIcc_of_le hL.le]; exact ht)]
    simp
  have l:(∫ y in 0..H,(f ((y:ℂ)*I)).re)=0:=by
    rw [intervalIntegral.integral_congr (g:=fun _=>0) (by rw [uIcc_of_le hH.le]; exact hl)]
    simp
  have r:(∫ y in 0..H,(f ((L:ℂ)+y*I)).re)=H*K:=by
    rw [intervalIntegral.integral_congr (g:=fun _=>K) (by rw [uIcc_of_le hH.le]; exact hr)]
    simp
  rw [b,t,l,r] at e
  linarith [mul_comm K H]

/-- A holomorphic displacement with imaginary part zero on both
horizontal sides and real part zero on both vertical sides vanishes. -/
theorem displacement_zero (L H:ℝ)(hL:0<L)(hH:0<H)(g:ℂ→ℂ)
    (hc:ContinuousOn g (box L H))(hd:DifferentiableOn ℂ g (inside L H))
    (hhor:∀ z∈box L H,z.im=0∨z.im=H→(g z).im=0)
    (hvert:∀ z∈box L H,z.re=0∨z.re=L→(g z).re=0):
    EqOn g 0 (box L H):=by
  let U:=inside L H
  have ho:IsOpen U:=isOpen_Ioo.reProdIm isOpen_Ioo
  have cl:closure U=box L H:=by
    rw [closure_reProdIm,closure_Ioo hL.ne,closure_Ioo hH.ne]
  have bd:Bornology.IsBounded U:=(isBounded_Ioo _ _).reProdIm (isBounded_Ioo _ _)
  have bzero:∀ z∈frontier U,(g z^2).im=0:=by
    intro z hz
    have hz':z∈box L H:=cl ▸ frontier_subset_closure hz
    rw [frontier_reProdIm,closure_Ioo hL.ne,closure_Ioo hH.ne,
      frontier_Ioo hL,frontier_Ioo hH] at hz
    rcases hz with h|h
    · have a:=hhor z hz' (by simpa using h.2)
      simp [pow_two,Complex.mul_im,a]
    · have a:=hvert z hz' (by simpa using h.1)
      simp [pow_two,Complex.mul_im,a]
  have hp:DiffContOnCl ℂ (fun z=>Complex.exp (I*(g z)^2)) U:=by
    refine ⟨Complex.differentiable_exp.comp_differentiableOn ((differentiableOn_const _).mul (hd.pow 2)),?_⟩
    rw [cl]
    exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul (hc.pow 2))
  have hm:DiffContOnCl ℂ (fun z=>Complex.exp (-I*(g z)^2)) U:=by
    refine ⟨Complex.differentiable_exp.comp_differentiableOn ((differentiableOn_const _).mul (hd.pow 2)),?_⟩
    rw [cl]
    exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul (hc.pow 2))
  have iz:∀ z∈U,(g z^2).im=0:=by
    intro z hz
    have a:=Complex.norm_le_of_forall_mem_frontier_norm_le bd hp
      (C:=1) (fun w hw=>by simp [Complex.norm_exp,Complex.mul_re,bzero w hw]) (subset_closure hz)
    have b:=Complex.norm_le_of_forall_mem_frontier_norm_le bd hm
      (C:=1) (fun w hw=>by simp [Complex.norm_exp,Complex.mul_re,bzero w hw]) (subset_closure hz)
    have ea:Real.exp (-(g z^2).im)≤Real.exp 0:=by simpa [Complex.norm_exp,Complex.mul_re] using a
    have eb:Real.exp ((g z^2).im)≤Real.exp 0:=by simpa [Complex.norm_exp,Complex.mul_re] using b
    exact le_antisymm (Real.exp_le_exp.mp eb) (by linarith [Real.exp_le_exp.mp ea])
  have con:IsConnected U:=by
    have e:U=Complex.equivRealProdCLM ⁻¹' (Ioo 0 L ×ˢ Ioo 0 H):=rfl
    rw [e]
    exact Complex.equivRealProdCLM.toHomeomorph.isConnected_preimage.2
      ((isConnected_Ioo hL).prod (isConnected_Ioo hH))
  obtain ⟨c,cc⟩:=((hd.pow 2).analyticOnNhd ho).eq_const_of_im_eq_const iz ho con
  have clEq:EqOn (fun z=>(g z)^2) (fun _=>c) (closure U):=
    (show EqOn (fun z=>(g z)^2) (fun _=>c) U from cc).of_subset_closure
      (by rw [cl];exact hc.pow 2) continuousOn_const subset_closure (Subset.rfl)
  have h0:(0:ℂ)∈box L H:=⟨by simpa using hL.le,by simpa using hH.le⟩
  have g0:g 0=0:=Complex.ext (hvert 0 h0 (Or.inl rfl)) (hhor 0 h0 (Or.inl rfl))
  have c0:c=0:=by
    have a:=clEq (cl.symm ▸ h0)
    simpa [g0] using a.symm
  intro z hz
  have a:=clEq (cl.symm ▸ hz)
  exact sq_eq_zero_iff.mp (by simpa [c0] using a)

end TruthMines.Results.KerrDeSitterUniqueness.MarkedRectangle
