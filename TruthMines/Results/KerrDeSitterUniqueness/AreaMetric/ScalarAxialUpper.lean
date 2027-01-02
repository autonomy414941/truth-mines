module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.HardyIndexChange
import Mathlib.Tactic

/-! # Explicit upper estimate from the native index and gradient bound.

This is the one-dimensional deduction used on each regular
shortest meridian. The unbounded end of the logarithmic interval
is treated by the strut-free limit and the verified Hardy taper,
not by a fixed truncation or an ansatz for V. -/
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

theorem axial_upper_bound_from_index {V:ℝ→ℝ}{D:ℝ}
    (positive:∀s∈Ioo 0 D,0<V s)(smooth:∀s∈Ioo 0 D,ContDiffAt ℝ ∞ V s)
    (axis:Tendsto (fun s:ℝ=>(V s)^2/(2*s)) (𝓝[>] (0:ℝ)) (𝓝 1))
    (gradient:∀s∈Ioo 0 D,|deriv (fun s=>Real.log (V s)) s|≤Real.sqrt 12/s)
    (idx:∀ (l r:ℝ), 0 < l → l ≤ r → r < D → ∀ (φ:ℝ→ℝ), ContDiffOn ℝ ∞ φ (Ioo 0 D) →
      φ l=0→φ r=0→(∫s in l..r,(deriv (fun s=>Real.log (V s)) s)^2*φ s^2)≤
        ∫s in l..r,(deriv φ s)^2):
    ∀d∈Ioo 0 D,(V d)^2≤2156*d := by
  intro d hd
  let h:=logAxisProfile V d
  let f:=fun x:ℝ=>d*Real.exp x
  let w:=fun s:ℝ=>Real.log (V s)
  let a:ℝ:=4/7
  let k:ℝ:=Real.sqrt 12
  have a0:0<a:=by norm_num [a]
  have k0:0≤k:=Real.sqrt_nonneg _
  have fpos(x:ℝ):0<f x:=mul_pos hd.1 (Real.exp_pos _)
  have fimg(x:ℝ)(hx:x≤0):f x∈Ioo 0 D:=⟨fpos x,
    (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hx) hd.1.le).trans_lt (by simpa using hd.2)⟩
  have fs:ContDiff ℝ ∞ f:=contDiff_const.mul Real.contDiff_exp
  have df(x:ℝ):HasDerivAt f (f x) x:=by simpa only [f,mul_one] using (Real.hasDerivAt_exp x).const_mul d
  have wreg(s:ℝ)(hs:s∈Ioo 0 D):ContDiffAt ℝ ∞ w s:=(smooth s hs).log (positive s hs).ne'
  have hr(x:ℝ)(hx:x≤0):ContDiffAt ℝ ∞ h x:=by
    have lc:ContDiffAt ℝ ∞ (fun x=>Real.log (2*f x)) x:=
      (contDiffAt_const.mul fs.contDiffAt).log (mul_ne_zero (by norm_num:(2:ℝ)≠0) (fpos x).ne')
    exact ((wreg _ (fimg x hx)).comp x fs.contDiffAt).sub (contDiffAt_const.mul lc)
  have ep:∀ᶠ s in 𝓝[>] (0:ℝ),0<V s:=by
    have H:∀ᶠ s in 𝓝[>] (0:ℝ),s∈Ioo 0 D:=
      inter_mem self_mem_nhdsWithin ((eventually_lt_nhds (hd.1.trans hd.2)).filter_mono nhdsWithin_le_nhds)
    exact H.mono positive
  have hl:Tendsto h atBot (𝓝 0):=strut_free_logarithmic_limit hd.1 axis ep
  have H:=logarithmic_hardy_taper_bound (h:=h) a0 hr hl
    (fun x hx χ χs χx χ0=>logarithmic_index_change hd.1 hd.2 hx positive smooth idx χs χx χ0)
  have dw(x:ℝ)(hx:x≤0):HasDerivAt (fun x=>w (f x)) (deriv w (f x)*f x) x:=
    ((wreg _ (fimg x hx)).differentiableAt (by simp)).hasDerivAt.comp x (df x)
  have W:=Convex.norm_image_sub_le_of_norm_deriv_le (s:=Icc (-a) 0) (C:=k) (f:=fun x=>w (f x))
    (fun x hx=>(dw x hx.2).differentiableAt) (fun x hx=>by
      rw [(dw x hx.2).deriv,Real.norm_eq_abs,abs_mul,abs_of_pos (fpos x)]
      have E:=mul_le_mul_of_nonneg_right (gradient _ (fimg x hx.2)) (fpos x).le
      change |deriv w (f x)| * f x≤k
      calc _ ≤ k/(f x)*f x:=E
           _ = k:=div_mul_cancel₀ _ (fpos x).ne')
    (convex_Icc _ _) ⟨le_rfl,neg_nonpos.mpr a0.le⟩ ⟨neg_nonpos.mpr a0.le,le_rfl⟩
  have fz:f 0=d:=by simp [f]
  change ‖w (f 0)-w (f (-a))‖≤k*‖(0:ℝ)-(-a)‖ at W
  rw [fz,Real.norm_eq_abs,Real.norm_eq_abs,zero_sub,neg_neg,abs_of_pos a0] at W
  have diff:w d-w (f (-a))≤k*a:=(le_abs_self _).trans W
  have logf:Real.log (2*f (-a))=Real.log (2*d)-a:=by
    rw [show 2*f (-a)=(2*d)*Real.exp (-a) by dsimp [f];ring,
      Real.log_mul (mul_ne_zero (by norm_num) hd.1.ne') (Real.exp_ne_zero _),Real.log_exp]
    ring
  change w (f (-a))-(1/2)*Real.log (2*f (-a))≤1/a+a/12 at H
  rw [logf] at H
  have E:2*w d≤Real.log (2*d)+(-a+2/a+a/6+2*k*a):=by
    calc _ ≤ 2*w (f (-a))+2*k*a:=by linarith only [diff]
         _ ≤ 2*(1/a+a/12+(1/2)*(Real.log (2*d)-a))+2*k*a:=by linarith only [H]
         _ = _ := by ring
  have R:=Real.exp_le_exp.mpr E
  have vd:0<V d:=positive d hd
  change Real.exp (2*Real.log (V d))≤_ at R
  rw [show 2*Real.log (V d)=Real.log (V d)+Real.log (V d) by ring,
    Real.exp_add,Real.exp_log vd,Real.exp_add,Real.exp_log (mul_pos (by norm_num) hd.1)] at R
  have num:2*Real.exp (-a+2/a+a/6+2*k*a)≤2156:=lapse_upper_constant
  calc (V d)^2=V d*V d:=by ring
       _≤2*d*Real.exp (-a+2/a+a/6+2*k*a):=R
       _ = d*(2*Real.exp (-a+2/a+a/6+2*k*a)):=by ring
       _≤2156*d:=by nlinarith only [mul_le_mul_of_nonneg_left num hd.1.le]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
