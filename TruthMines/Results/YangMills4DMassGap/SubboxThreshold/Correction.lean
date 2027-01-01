/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.SubboxThreshold.MomentRules
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # The sharper spectral correction R2'

The paper's derivative test is applied to the exact lower Hölder
envelope of the extended excited trace. Both the envelope and the
derivative test are checked by integer-power rational inequalities.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped BigOperators

namespace TruthMines.Results.YangMills4DMassGap.SubboxThreshold

/-- The log correction is increasing on the entire closed interval
including its removable zero endpoint, under the paper's strict
derivative bound. -/
private theorem correction_mono {k θ E Y C:ℝ}
    (hk:0<k)(hθ:0<θ)(hE:0<E)(_hY:0<Y)
    (hC:(Y/E)^θ≤C)
    (hcond:(1+θ)*C<k/(1+Y)):
    MonotoneOn (fun y:ℝ=>k*Real.log (1+y)-Real.log (1+y^(1+θ)/E^θ)) (Icc 0 Y) := by
  let f (y:ℝ):=k*Real.log (1+y)-Real.log (1+y^(1+θ)/E^θ)
  have hEP:0<E^θ:=Real.rpow_pos_of_pos hE θ
  have hd (y:ℝ)(hy:0<y):
      HasDerivAt f (k/(1+y)-((1+θ)*y^θ/E^θ)/(1+y^(1+θ)/E^θ)) y:=by
    have h1:=(((hasDerivAt_id y).const_add 1).log (by positivity : 1+y≠0)).const_mul k
    have h2:=(((Real.hasDerivAt_rpow_const (x:=y) (p:=1+θ) (Or.inl hy.ne')).div_const (E^θ)).const_add 1).log
      (by positivity : 1+y^(1+θ)/E^θ≠0)
    have h12:=h1.sub h2
    change HasDerivAt f _ y at h12
    convert h12 using 1
    rw [show 1+θ-1=θ by ring,id_eq]
    ring
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · intro y hy
    have hy0:0≤y:=hy.1
    have h1a:ContinuousAt (fun y:ℝ=>1+y) y:=continuousAt_const.add continuousAt_id
    have h1:ContinuousAt (fun y:ℝ=>Real.log (1+y)) y:=
      h1a.log (add_pos_of_pos_of_nonneg zero_lt_one hy0).ne'
    have h2a:ContinuousAt (fun y:ℝ=>1+y^(1+θ)/E^θ) y:=
      continuousAt_const.add ((Real.continuous_rpow_const (by linarith : 0≤1+θ)).continuousAt.div_const _)
    have h2:ContinuousAt (fun y:ℝ=>Real.log (1+y^(1+θ)/E^θ)) y:=
      h2a.log (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (Real.rpow_nonneg hy0 _) hEP.le)).ne'
    exact ((h1.const_mul k).sub h2).continuousWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    exact (hd y hy.1).differentiableAt.differentiableWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    have hy0:0<y:=hy.1
    rw [(hd y hy0).deriv]
    have hpow: y^θ/E^θ≤C:=by
      rw [←Real.div_rpow hy.1.le hE.le]
      exact (Real.rpow_le_rpow (div_nonneg hy.1.le hE.le)
        (div_le_div_of_nonneg_right hy.2.le hE.le) hθ.le).trans hC
    have hpos:0≤(1+θ)*y^θ/E^θ:=by positivity
    have hpart:((1+θ)*y^θ/E^θ)/(1+y^(1+θ)/E^θ)≤(1+θ)*C:=by
      calc
        _≤(1+θ)*y^θ/E^θ:=div_le_self hpos (by exact le_add_of_nonneg_right (div_nonneg (Real.rpow_nonneg hy0.le _) hEP.le))
        _=(1+θ)*(y^θ/E^θ):=by ring
        _≤_:=mul_le_mul_of_nonneg_left hpow (by positivity)
    have hkpart:k/(1+Y)≤k/(1+y):=
      div_le_div_of_nonneg_left hk.le (by positivity) (by linarith [hy.2])
    linarith

/-- Whole-interval sharp correction in denominator-free certificate
inputs. Here y=epsilon(n), z=epsilon(v), e=epsilon(m) in R2'. -/
theorem correction_power_le {m n v:ℕ} (hmn:m<n)(hnv:n<v)
    {e y z Y E C L:ℝ}
    (he:0≤e)(hy:0≤y)(hz:0≤z)
    (hY:0<Y)(hE:0<E)(hC:0≤C)(hL:0≤L)
    (heE:e≤E)(hyY:y≤Y)
    (hH:y^(v-m)≤e^(v-n)*z^(n-m))
    (hCpow:Y^(v-n)≤C^(n-m)*E^(v-n))
    (hLpow:L^(n-m)*E^(v-n)≤Y^(v-m))
    (hcond:((v-m:ℕ):ℝ)/((n-m:ℕ):ℝ)*C<((v:ℝ)/(n:ℝ))/(1+Y)):
    (1+y)^v/(1+z)^n≤(1+Y)^v/(1+L)^n := by
  let θ:ℝ:=((v-n:ℕ):ℝ)/((n-m:ℕ):ℝ)
  let k:ℝ:=(v:ℝ)/(n:ℝ)
  let R (a:ℝ):ℝ:=a^(1+θ)/E^θ
  have hn:0<n:=by omega
  have hnR:0<(n:ℝ):=by exact_mod_cast hn
  have hnmp:0<n-m:=by omega
  have hnmR:0<((n-m:ℕ):ℝ):=by exact_mod_cast hnmp
  have hθ:0<θ:=by dsimp [θ];exact div_pos (by exact_mod_cast (show 0<v-n by omega)) hnmR
  have hk:0<k:=by dsimp [k];exact div_pos (by exact_mod_cast (show 0<v by omega)) hnR
  have hEθ:0<E^θ:=Real.rpow_pos_of_pos hE θ
  have hθmul:θ*((n-m:ℕ):ℝ)=((v-n:ℕ):ℝ):=div_mul_cancel₀ _ hnmR.ne'
  have hθsum:(1+θ)*((n-m:ℕ):ℝ)=((v-m:ℕ):ℝ):=by
    rw [add_mul,one_mul,hθmul,←Nat.cast_add,show n-m+(v-n)=v-m by omega]
  have hRpow (a:ℝ)(ha:0≤a):R a^(n-m)*E^(v-n)=a^(v-m):=by
    dsimp [R]
    rw [div_pow,←Real.rpow_mul_natCast hE.le,←Real.rpow_mul_natCast ha,hθmul,hθsum,
      Real.rpow_natCast,Real.rpow_natCast,div_mul_cancel₀ _ (pow_pos hE _).ne']
  have hRy: R y≤z:=by
    apply (pow_le_pow_iff_left₀ (by dsimp [R];positivity) hz hnmp.ne').mp
    apply le_of_mul_le_mul_right _ (pow_pos hE (v-n))
    rw [hRpow y hy]
    exact (hH.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he heE _) (pow_nonneg hz _))).trans_eq (by ring)
  have hRL:L≤R Y:=by
    apply (pow_le_pow_iff_left₀ hL (by dsimp [R];positivity) hnmp.ne').mp
    apply le_of_mul_le_mul_right _ (pow_pos hE (v-n))
    rw [hRpow Y hY.le]
    exact hLpow
  have hCY:(Y/E)^θ≤C:=by
    apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg (div_nonneg hY.le hE.le) θ) hC hnmp.ne').mp
    rw [←Real.rpow_mul_natCast (div_nonneg hY.le hE.le),hθmul,Real.rpow_natCast,div_pow]
    exact (div_le_iff₀ (pow_pos hE _)).mpr hCpow
  have hθeq:1+θ=((v-m:ℕ):ℝ)/((n-m:ℕ):ℝ):=by
    apply (eq_div_iff hnmR.ne').mpr
    exact hθsum
  have hmono:=correction_mono hk hθ hE hY hCY (by rw [hθeq];exact hcond)
  have h:=hmono ⟨hy,hyY⟩ ⟨hY.le,le_rfl⟩ hyY
  change k*Real.log (1+y)-Real.log (1+R y)≤k*Real.log (1+Y)-Real.log (1+R Y) at h
  have hRylog:=Real.log_le_log (by dsimp [R];positivity : 0<1+R y) (by linarith [hRy] : 1+R y≤1+z)
  have hRLlog:=Real.log_le_log (by positivity : 0<1+L) (by linarith [hRL] : 1+L≤1+R Y)
  have hsum:k*Real.log (1+y)-Real.log (1+z)≤k*Real.log (1+Y)-Real.log (1+L):=by linarith
  have hsum':=(mul_le_mul_of_nonneg_left hsum hnR.le)
  have hek:(n:ℝ)*k=(v:ℝ):=by dsimp [k];field_simp
  have heq (a b:ℝ)(ha:0≤a)(hb:0≤b):
      Real.log ((1+a)^v/(1+b)^n)=(n:ℝ)*(k*Real.log (1+a)-Real.log (1+b)):=by
    rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow,mul_sub,←mul_assoc,hek]
  have hlog:Real.log ((1+y)^v/(1+z)^n)≤Real.log ((1+Y)^v/(1+L)^n):=by
    rw [heq y z hy hz,heq Y L hY.le hL]
    exact hsum'
  have hExp:=Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (by positivity),Real.exp_log (by positivity)] at hExp
  exact hExp

end TruthMines.Results.YangMills4DMassGap.SubboxThreshold
