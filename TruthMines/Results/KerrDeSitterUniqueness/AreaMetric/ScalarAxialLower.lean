module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.LowerLapseSine
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.LapseNumericalConstants
public import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic

/-! # The lower axial-radius bound from true one-dimensional index tests.
No test at the terminal point is needed: a sequence of compact regular
subsegments approaches the terminal point. -/
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

theorem axial_lower_bound_from_index {V:ℝ→ℝ}{D Λ:ℝ}(D0:0<D)(Λ0:0<Λ)
    (positive:∀s∈Ioc 0 D,0<V s)(smooth:∀s∈Ioo 0 D,ContDiffAt ℝ ∞ V s)
    (vc:ContinuousOn V (Ioc 0 D))
    (gradient:∀s∈Ioo 0 D,|deriv (fun s=>Real.log (V s)) s|≤Real.sqrt 12/s)
    (idx:∀ (l r:ℝ), 0 < l → l ≤ r → r < D → ∀ (φ:ℝ→ℝ), ContDiffOn ℝ ∞ φ (Ioo 0 D) →
      φ l=0→φ r=0→(∫s in l..r,((deriv (fun s=>Real.log (V s)) s)^2+Λ/(V s)^2)*φ s^2)≤
        ∫s in l..r,(deriv φ s)^2):
    (0.0296:ℝ)*Real.sqrt Λ*D≤V D := by
  let t:ℝ:=9/40
  let c:ℝ:=Real.sqrt 12
  let l:ℝ:=(1-t)*D
  let w:=fun s=>Real.log (V s)
  let W:=fun s:ℝ=>V (D-s)
  let M:=V D*(1-t)^(-c)
  have t0:0<t:=by norm_num [t]
  have t1:t<1:=by norm_num [t]
  have l0:0<l:=mul_pos (sub_pos.mpr t1) D0
  have lD:l<D:=by unfold l;nlinarith only [mul_pos t0 D0]
  have c0:0≤c:=Real.sqrt_nonneg _
  have dst:∀s∈Icc 0 (t*D),D-s∈Ioc 0 D:=by
    intro s hs
    constructor
    · have h:=mul_lt_mul_of_pos_right t1 D0
      linarith only [hs.2,h]
    · linarith only [hs.1]
  have dsi:∀s∈Ioo 0 (t*D),D-s∈Ioo 0 D:=fun s hs=>⟨(dst s (Ioo_subset_Icc_self hs)).1,sub_lt_self _ hs.1⟩
  have wc:ContinuousOn W (Icc 0 (t*D)):=vc.comp (continuous_const.sub continuous_id).continuousOn dst
  have WD:∀s∈Icc 0 (t*D),0<W s:=fun s hs=>positive _ (dst s hs)
  have Wd(s:ℝ)(hs:s∈Ioo 0 (t*D)):HasDerivAt (fun s=>Real.log (W s)) (-deriv w (D-s)) s:=
    (((smooth _ (dsi s hs)).log (positive _ (dst s (Ioo_subset_Icc_self hs))).ne').differentiableAt (by simp)).hasDerivAt.comp_const_sub D s
  have Wu(s:ℝ)(hs:s∈Ioo 0 (t*D)):-deriv w (D-s)≤c/(D-s):=(neg_le_abs _).trans (gradient _ (dsi s hs))
  have Q:=logarithmic_segment_upper D0 t0 t1 c0 wc WD Wd Wu
  have upper(s:ℝ)(hs:s∈Icc l D):V s≤M:=by
    have I:D-s∈Icc 0 (t*D):=⟨sub_nonneg.mpr hs.2,by unfold l at hs;nlinarith only [hs.1]⟩
    have B:=Q _ I
    simpa only [W,M,sub_zero,sub_sub_cancel] using B
  have M0:0<M:=mul_pos (positive _ ⟨D0,le_rfl⟩) (Real.rpow_pos_of_pos (sub_pos.mpr t1) _)
  have seg(r:ℝ)(lr:l<r)(rD:r<D):Real.sqrt Λ*(r-l)/Real.pi≤M:=by
    let d:=r-l
    let V':=fun s:ℝ=>V (s+l)
    let w':=fun s:ℝ=>deriv w (s+l)
    let φ:=fun s:ℝ=>Real.sin (Real.pi/d*(s-l))
    have d0:0<d:=sub_pos.mpr lr
    have im(s:ℝ)(hs:s∈Icc 0 d):s+l∈Icc l r:=⟨by linarith only [hs.1],by dsimp [d] at hs;linarith only [hs.2]⟩
    have si(s:ℝ)(hs:s∈Icc 0 d):s+l∈Ioo 0 D:=⟨l0.trans_le (im s hs).1,(im s hs).2.trans_lt rD⟩
    have pos'(s:ℝ)(hs:s∈Icc 0 d):0<V' s:=positive _ ⟨(si s hs).1,(si s hs).2.le⟩
    have up'(s:ℝ)(hs:s∈Icc 0 d):V' s≤M:=upper _ ⟨(im s hs).1,(im s hs).2.trans rD.le⟩
    have Wc(s:ℝ)(hs:s∈Icc 0 d):ContinuousAt (deriv w) (s+l):=
      (((smooth _ (si s hs)).log (pos' s hs).ne').derivWithin (m:=∞) (by simp)).continuousAt
    have shiftC:Continuous (fun s:ℝ=>s+l):=continuous_id.add continuous_const
    have wc':ContinuousOn w' (Icc 0 d):=fun s hs=>((Wc s hs).comp (f:=fun t:ℝ=>t+l) (x:=s) shiftC.continuousAt).continuousWithinAt
    have vc':ContinuousOn V' (Icc 0 d):=vc.comp (continuous_id.add continuous_const).continuousOn
      (fun s hs=>⟨(si s hs).1,(si s hs).2.le⟩)
    have phis:ContDiff ℝ ∞ φ:=by unfold φ;fun_prop
    have φl:φ l=0:=by simp [φ]
    have φr:φ r=0:=by unfold φ;rw [show Real.pi/d*(r-l)=Real.pi by change Real.pi/d*d=_;field_simp [d0.ne'],Real.sin_pi]
    have idx0:=idx l r l0 lr.le rD φ phis.contDiffOn φl φr
    have I:(∫s in (0:ℝ)..d,(w' s^2+Λ/(V' s)^2)*Real.sin (Real.pi/d*s)^2)≤
        ∫s in (0:ℝ)..d,(Real.pi/d*Real.cos (Real.pi/d*s))^2 := by
      have Dφ(s:ℝ):deriv φ s=Real.pi/d*Real.cos (Real.pi/d*(s-l)):=by
        have H:HasDerivAt (fun s:ℝ=>Real.pi/d*(s-l)) (Real.pi/d) s:=by
          simpa only [id_eq,mul_one] using (((hasDerivAt_id s).sub_const l).const_mul (Real.pi/d))
        exact (H.sin.deriv).trans (by ring)
      have A:(fun s:ℝ=>(deriv w (s+l)^2+Λ/(V (s+l))^2)*φ (s+l)^2)=
          fun s=>(w' s^2+Λ/(V' s)^2)*Real.sin (Real.pi/d*s)^2:=by funext s;simp only [φ,w',V',add_sub_cancel_right]
      have B:(fun s:ℝ=>(deriv φ (s+l))^2)=fun s=>(Real.pi/d*Real.cos (Real.pi/d*s))^2:=by
        funext s;rw [Dφ,add_sub_cancel_right]
      rw [←A,←B]
      let C:=fun s:ℝ=>(deriv w s^2+Λ/(V s)^2)*φ s^2
      let E:=fun s:ℝ=>(deriv φ s)^2
      change (∫s in (0:ℝ)..d,C (s+l))≤∫s in (0:ℝ)..d,E (s+l)
      rw [intervalIntegral.integral_comp_add_right C l,intervalIntegral.integral_comp_add_right E l,zero_add,
        show d+l=r by unfold d;ring]
      exact idx0
    exact sine_index_lapse_lower Λ0 d0 M0 pos' up' vc' wc' I
  have lim:Tendsto (fun r:ℝ=>Real.sqrt Λ*(r-l)/Real.pi) (𝓝[<] D)
      (𝓝 (Real.sqrt Λ*(D-l)/Real.pi)):=
    ((continuous_const.mul (continuous_id.sub continuous_const)).div_const _).continuousAt.continuousWithinAt
  have b:∀ᶠ r in 𝓝[<] D,Real.sqrt Λ*(r-l)/Real.pi≤M:=by
    filter_upwards [(eventually_gt_nhds lD).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with r hr hrD
    exact seg r hr hrD
  have I:=le_of_tendsto lim b
  have bpos:0<(1-t)^c:=Real.rpow_pos_of_pos (sub_pos.mpr t1) _
  have J:=mul_le_mul_of_nonneg_right I bpos.le
  have E:(1-t)^(-c)*(1-t)^c=1:=by
    rw [←Real.rpow_add (sub_pos.mpr t1),neg_add_cancel,Real.rpow_zero]
  unfold M at J
  rw [mul_assoc,E,mul_one] at J
  have eq:D-l=t*D:=by unfold l;ring
  rw [eq] at J
  have N:=mul_le_mul_of_nonneg_right lapse_lower_constant
    (mul_nonneg (Real.sqrt_nonneg Λ) D0.le)
  calc (0.0296:ℝ)*Real.sqrt Λ*D
      ≤ (t*(1-t)^c/Real.pi)*(Real.sqrt Λ*D):=by
        have E:1-t=(31/40:ℝ):=by norm_num [t]
        rw [E];simpa only [t,c,mul_assoc] using N
    _≤V D:=by convert J using 1;ring

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
