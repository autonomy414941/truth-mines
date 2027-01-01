/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.UVHighFrequencyConvexity
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! # The explicit UV smallness of the Hessian remainder

The scale is the source's M=exp((log log b)^2) and the third
derivative rate C3 b^(-1/2)(log b)^nu. Its convergence to zero
is independent of the coordinate dimension. The actual derivative
bound, choice of chart, Fourier identities and quadratic floor
remain premises of the geometric theorem.
-/

@[expose] public noncomputable section
open Set Filter Finset Asymptotics
open scoped Topology
namespace TruthMines.Results.YangMills4DMassGap.UVRegularity

def scaledFieldRadius (b:ℝ):ℝ:=Real.exp ((Real.log (Real.log b))^2)

def scaledThirdRate (C3 nu b:ℝ):ℝ:=C3*b^(-(1/2:ℝ))*(Real.log b)^nu

def scaledHessianRate (C3 nu b:ℝ):ℝ:=2*scaledFieldRadius b*scaledThirdRate C3 nu b

theorem scaledHessianRate_tendsto (C3 nu:ℝ)(hC:0≤C3):
    Tendsto (scaledHessianRate C3 nu) atTop (𝓝 0):=by
  have h1:∀ᶠ x:ℝ in atTop,‖(Real.log x)^2‖≤(1/8:ℝ)*‖x‖:=
    (Real.isLittleO_pow_log_id_atTop (n:=2)).def (by norm_num:0<(1/8:ℝ))
  have h2:∀ᶠ x:ℝ in atTop,‖nu*Real.log x‖≤(1/8:ℝ)*‖x‖:=
    (Real.isLittleO_log_id_atTop.const_mul_left nu).def (by norm_num:0<(1/8:ℝ))
  have hlog:=Real.tendsto_log_atTop
  have hb:∀ᶠ b:ℝ in atTop,1<b:=eventually_gt_atTop 1
  have hu:∀ᶠ b:ℝ in atTop,scaledHessianRate C3 nu b≤2*C3*Real.exp (-(1/4:ℝ)*Real.log b):=by
    filter_upwards [hb,hlog.eventually h1,hlog.eventually h2] with b hb h1b h2b
    have hp:0<b:=by linarith
    have hl:0<Real.log b:=Real.log_pos hb
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Real.norm_eq_abs,abs_of_pos hl] at h1b
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hl] at h2b
    have hE:-(1/2:ℝ)*Real.log b+(Real.log (Real.log b))^2+nu*Real.log (Real.log b)≤
        -(1/4:ℝ)*Real.log b:=by linarith [le_abs_self (nu*Real.log (Real.log b))]
    unfold scaledHessianRate scaledFieldRadius scaledThirdRate
    rw [Real.rpow_def_of_pos hp,Real.rpow_def_of_pos hl]
    calc
      _=2*C3*Real.exp (-(1/2:ℝ)*Real.log b+(Real.log (Real.log b))^2+nu*Real.log (Real.log b)):=by
        rw [Real.exp_add,Real.exp_add]
        ring_nf
      _≤_:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) (by positivity)
  have hE: Tendsto (fun b:ℝ=>Real.exp (-(1/4:ℝ)*Real.log b)) atTop (𝓝 0):=
    Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : -(1/4:ℝ)<0) hlog)
  have hTop: Tendsto (fun b:ℝ=>2*C3*Real.exp (-(1/4:ℝ)*Real.log b)) atTop (𝓝 0):=by
    simpa only [mul_zero] using hE.const_mul (2*C3)
  have hnon:∀ᶠ b:ℝ in atTop,0≤scaledHessianRate C3 nu b:=hb.mono fun b h=>by
    have hp:0<b:=by linarith
    have hl:0<Real.log b:=Real.log_pos h
    unfold scaledHessianRate scaledFieldRadius scaledThirdRate
    positivity
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTop hnon hu

/-- A dimension-independent onset for any positive curvature floor
and momentum cutoff. -/
theorem scaled_remainder_eventually_small (C3 nu c rho:ℝ)(hC:0≤C3)(hc:0<c)(hrho:0<rho):
    ∃ B>1,∀ b≥B,scaledHessianRate C3 nu b≤c*rho^2/2:=by
  have hlim:=scaledHessianRate_tendsto C3 nu hC
  obtain ⟨B,hB⟩:=eventually_atTop.mp (hlim.eventually (gt_mem_nhds (by positivity : 0<c*rho^2/2)))
  refine ⟨max B 2,by linarith [le_max_right B (2:ℝ)],?_⟩
  intro b hb
  exact (hB b ((le_max_left _ _).trans hb)).le


/-- The actual half-curvature floor in the source-scaled chart,
once b satisfies the dimension-independent onset above. -/
theorem scaled_highFrequency_half_floor
    {ι ζ κ:Type*}[DecidableEq ι][Fintype ι][Fintype ζ][Fintype κ]
    {A R:Field ι→ℝ}{O:Set (Field ι)}
    (hO:IsOpen O)(hR:ContDiffOn ℝ 3 R O)
    (a:ℝ)(ell:Field ι→L[ℝ]ℝ)(K:Bilin ι)(hK:∀x y,K x y=K y x)
    (hA:EqOn A (effectiveAction a ell K R) O)
    (transverse:Submodule ℝ (Field ι))(fourier:Field ι→ₗ[ℝ](κ→ℂ))
    (d1:Field ι→ₗ[ℝ](Field ζ))(mom:κ→Fin 4→ℝ){rho c C3 nu b:ℝ}
    (hc:0<c)(hC:0≤C3)(hb:1<b)
    (hsmall:scaledHessianRate C3 nu b≤c*rho^2/2)
    (hParseval:∀v∈transverse,fieldSq v=∑ k,‖fourier v k‖^2)
    (hd1:∀v∈transverse,fieldSq (d1 v)=∑ k,momentumSq (mom k)*‖fourier v k‖^2)
    (hquad:∀v∈transverse,c*fieldSq (d1 v)≤K v v)
    (y h:Field ι)(hseg:∀ t∈Icc (0:ℝ) 1,t•(y+h)∈O)
    (hX:∀ k,|(y+h) k|≤2*scaledFieldRadius b)(hzero:∀ i j,hessianEntry R 0 i j=0)
    (hthird:∀ t∈Icc (0:ℝ) 1,∀ i,∑ j,∑ k,|thirdEntry R (t•(y+h)) i j k|≤scaledThirdRate C3 nu b)
    {v:Field ι}(hv:v∈highSector transverse fourier mom rho):
    c*rho^2/2*fieldSq v≤fderiv ℝ (fderiv ℝ A) (y+h) v v:=by
  have hb0:0<b:=by linarith
  have hlog:=Real.log_pos hb
  have hR0:0≤scaledThirdRate C3 nu b:=by unfold scaledThirdRate;positivity
  have hM0:0≤scaledFieldRadius b:=(Real.exp_pos _).le
  have h:=conditional_highFrequency_hessian hO hR a ell K hK hA transverse fourier d1 mom hc.le hM0 hR0
    hParseval hd1 hquad y h hseg hX hzero hthird hv
  exact half_curvature_floor (by unfold fieldSq;exact Finset.sum_nonneg fun _ _=>sq_nonneg _) h hsmall

end TruthMines.Results.YangMills4DMassGap.UVRegularity
end
