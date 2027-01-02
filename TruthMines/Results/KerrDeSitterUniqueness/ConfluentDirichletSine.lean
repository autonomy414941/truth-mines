module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! # Positive Dirichlet eigenfunctions with constant coefficient on the genuine rod interval -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD

theorem positive_dirichlet_sine {f:ℝ→ℝ}(fs:ContDiff ℝ ∞ f)
    (f0:f 0=0)(fπ:f Real.pi=0)(pos:∀x∈Ioo 0 Real.pi,0<f x)
    {κ:ℝ}(ode:∀x∈Ioo 0 Real.pi,deriv (deriv f) x=κ*f x):
    κ= -1 ∧ ∃A:ℝ,0<A ∧ ∀x∈Icc 0 Real.pi,f x=A*Real.sin x:=by
  let W:=fun x=>deriv f x*Real.sin x-f x*Real.cos x
  have ds:ContDiff ℝ ∞ (deriv f):=(contDiff_infty_iff_deriv.mp fs).2
  have wc:Continuous W:=(ds.continuous.mul Real.continuous_sin).sub (fs.continuous.mul Real.continuous_cos)
  have wd(x:ℝ)(hx:x∈Ioo 0 Real.pi):HasDerivAt W ((κ+1)*f x*Real.sin x) x:=by
    have df:HasDerivAt f (deriv f x) x:=(fs.differentiable (by simp) x).hasDerivAt
    have dd:HasDerivAt (deriv f) (κ*f x) x:=by
      rw [←ode x hx]
      exact (ds.differentiable (by simp) x).hasDerivAt
    have e:HasDerivAt (fun x=>deriv f x*Real.sin x-f x*Real.cos x) _ x:=
      (dd.mul (Real.hasDerivAt_sin x)).sub (df.mul (Real.hasDerivAt_cos x))
    convert e using 1 <;> ring
  have wi:Continuous (fun x=>(κ+1)*f x*Real.sin x):=
    (continuous_const.mul fs.continuous).mul Real.continuous_sin
  have I:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le wc.continuousOn wd
    (wi.intervalIntegrable 0 Real.pi)
  have W0:W 0=0:=by unfold W;simp [f0]
  have Wπ:W Real.pi=0:=by unfold W;simp [fπ]
  rw [W0,Wπ,sub_self] at I
  have e:(κ+1)*(∫t in (0:ℝ)..Real.pi,f t*Real.sin t)=0:=by
    rw [←intervalIntegral.integral_const_mul]
    simpa only [mul_assoc] using I
  have ip:0<∫t in (0:ℝ)..Real.pi,f t*Real.sin t:=by
    apply intervalIntegral.integral_pos Real.pi_pos
    · exact (fs.continuous.mul Real.continuous_sin).continuousOn
    · intro t ht
      rcases eq_or_lt_of_le ht.2 with h|h
      · rw [h,Real.sin_pi,mul_zero]
      · exact (mul_pos (pos t ⟨ht.1,h⟩) (Real.sin_pos_of_pos_of_lt_pi ht.1 h)).le
    · have hm:Real.pi/2∈Ioo 0 Real.pi:=⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
      exact ⟨Real.pi/2,Ioo_subset_Icc_self hm,mul_pos (pos _ hm) (Real.sin_pos_of_pos_of_lt_pi hm.1 hm.2)⟩
  have κe:κ= -1:=by linarith [(mul_eq_zero.mp e).resolve_right ip.ne']
  have wdz(x:ℝ)(hx:x∈Ioo 0 Real.pi):HasDerivAt W 0 x:=by
    have d:=wd x hx
    simpa [κe] using d
  obtain ⟨c,hc⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (0:ℝ) Real.pi).isPreconnected
    (fun x hx=>(wdz x hx).differentiableAt.differentiableWithinAt)
    (fun x hx=>(wdz x hx).deriv)
  have hc0:EqOn W (fun _=>c) (Ioo 0 Real.pi):=hc
  have hc':EqOn W (fun _=>c) (Icc 0 Real.pi):=hc0.of_subset_closure wc.continuousOn continuousOn_const
    Ioo_subset_Icc_self (by rw [closure_Ioo Real.pi_pos.ne])
  have c0:c=0:=(hc' (show (0:ℝ)∈Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)).symm.trans W0
  let g:=fun x=>f x/Real.sin x
  have dg(x:ℝ)(hx:x∈Ioo 0 Real.pi):HasDerivAt g 0 x:=by
    have z:W x=0:=(hc x hx).trans c0
    have der:=((fs.differentiable (by simp) x).hasDerivAt.div (Real.hasDerivAt_sin x)
      (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne')
    change HasDerivAt g (W x/(Real.sin x)^2) x at der
    rw [z,zero_div] at der
    exact der
  obtain ⟨A,hA⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (0:ℝ) Real.pi).isPreconnected
    (fun x hx=>(dg x hx).differentiableAt.differentiableWithinAt)
    (fun x hx=>(dg x hx).deriv)
  have m:Real.pi/2∈Ioo 0 Real.pi:=⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
  have A0:0<A:= (hA (Real.pi/2) m) ▸ div_pos (pos _ m) (Real.sin_pos_of_pos_of_lt_pi m.1 m.2)
  have eq:EqOn f (fun x=>A*Real.sin x) (Ioo 0 Real.pi):=by
    intro x hx
    exact (div_eq_iff (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne').mp (hA x hx)
  refine ⟨κe,A,A0,?_⟩
  exact eq.of_subset_closure fs.continuous.continuousOn (continuous_const.mul Real.continuous_sin).continuousOn
    Ioo_subset_Icc_self (by rw [closure_Ioo Real.pi_pos.ne])

end TruthMines.Results.KerrDeSitterUniqueness.TypeD
