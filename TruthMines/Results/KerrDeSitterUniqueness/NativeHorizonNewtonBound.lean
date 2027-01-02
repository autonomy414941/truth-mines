/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonNewtonSphere
import Mathlib.Tactic

/-! A uniform logarithmic bound for the actual source-weighted Newton
sphere average. In particular the apparent ratio r/t stays harmless
when the target approaches the radial axis. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped ENNReal

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def newtonLogConstant (R:ℝ):ℝ:=16*Real.pi+2*Real.pi*(Real.log (1+4*R^2)+1)
def newtonLogSq (D:ℝ):ℝ:=1+max 0 (-Real.log D)

theorem newtonLogConstant_pos (R:ℝ):0<newtonLogConstant R:=by
  unfold newtonLogConstant
  have h:0≤Real.log (1+4*R^2):=Real.log_nonneg (by nlinarith [sq_nonneg R])
  positivity

theorem newtonLogSq_ge_one (D:ℝ):1≤newtonLogSq D:=by
  unfold newtonLogSq
  linarith [le_max_left 0 (-Real.log D)]

theorem newtonSphere_le_log {a:E₃}{r b R:ℝ}
    (htR:‖a‖≤R)(hr:0≤r)(hrR:r≤R)(hD:0<newtonPlanarSq ‖a‖ r b):
    newtonSphere a r b≤newtonLogConstant R*newtonLogSq (newtonPlanarSq ‖a‖ r b):=by
  let t:=‖a‖
  let D:=newtonPlanarSq t r b
  let C:=newtonLogConstant R
  let L:=newtonLogSq D
  have hR:0≤R:=(norm_nonneg a).trans htR
  have hC:0<C:=newtonLogConstant_pos R
  have hL:1≤L:=newtonLogSq_ge_one D
  have hCL:C≤C*L:=by nlinarith [mul_nonneg hC.le (sub_nonneg.mpr hL)]
  have hlog:0≤Real.log (1+4*R^2):=Real.log_nonneg (by nlinarith [sq_nonneg R])
  have hC16:16*Real.pi≤C:=by
    unfold C newtonLogConstant
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (by linarith))
  change newtonSphere a r b≤C*L
  by_cases ha:a=0
  · subst a
    rw [newtonSphere_zero]
    have H:0<r^2+b^2:=by simpa [newtonPlanarSq] using hD
    apply le_trans _ (hC16.trans hCL)
    apply (div_le_iff₀ H).2
    nlinarith [mul_nonneg Real.pi_pos.le (sq_nonneg r),mul_nonneg Real.pi_pos.le (sq_nonneg b)]
  by_cases hr0:r=0
  · simp [newtonSphere,hr0]
    positivity
  have hrp:0<r:=lt_of_le_of_ne hr (Ne.symm hr0)
  have htp:0<t:=norm_pos_iff.mpr ha
  have hd:0<D:=hD
  rw [newtonSphere_eq_log ha hrp hD]
  change Real.pi*r/t * Real.log (1+4*t*r/D)≤C*L
  have hbase:0≤Real.log (1+4*t*r/D):=Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  by_cases H:r≤2*t
  · have hratio:Real.pi*r/t≤2*Real.pi:=by
      apply (div_le_iff₀ htp).2
      nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr H)]
    have htr:t*r≤R^2:=by
      calc _≤R*r:=mul_le_mul_of_nonneg_right htR hr
           _≤R^2:=by simpa [pow_two] using mul_le_mul_of_nonneg_left hrR hR
    have Hlog:Real.log (1+4*t*r/D)≤Real.log (1+4*R^2)+max 0 (-Real.log D):=by
      by_cases h1:1≤D
      · have Hsmall:4*t*r/D≤4*R^2:=by
          apply (div_le_iff₀ hd).2
          nlinarith [mul_nonneg (sq_nonneg R) (sub_nonneg.mpr h1)]
        exact (Real.log_le_log (by positivity) (by linarith : 1+4*t*r/D≤1+4*R^2)).trans
          (le_add_of_nonneg_right (le_max_left _ _))
      · have Hsmall:1+4*t*r/D≤(1+4*R^2)/D:=by
          apply (le_div_iff₀ hd).2
          field_simp [hd.ne'] at *
          nlinarith
        have E:=Real.log_le_log (by positivity : 0<1+4*t*r/D) Hsmall
        rw [Real.log_div (by positivity : 1+4*R^2≠0) hd.ne'] at E
        exact E.trans (by linarith [le_max_right 0 (-Real.log D)])
    have Hl0:0≤max 0 (-Real.log D):=le_max_left _ _
    have hc0:0≤Real.log (1+4*R^2)+1:=by linarith
    have B:2*Real.pi*(Real.log (1+4*R^2)+max 0 (-Real.log D))≤C*L:=by
      have H1:Real.log (1+4*R^2)+max 0 (-Real.log D)≤(Real.log (1+4*R^2)+1)*L:=by
        unfold L newtonLogSq
        nlinarith only [mul_nonneg hlog Hl0]
      have H2:2*Real.pi*(Real.log (1+4*R^2)+1)≤C:=by
        unfold C newtonLogConstant
        linarith [Real.pi_pos]
      calc _≤2*Real.pi*((Real.log (1+4*R^2)+1)*L):=mul_le_mul_of_nonneg_left H1 (by positivity)
        _=(2*Real.pi*(Real.log (1+4*R^2)+1))*L:=by ring
        _≤C*L:=mul_le_mul_of_nonneg_right H2 (by linarith)
    exact (mul_le_mul_of_nonneg_right hratio hbase).trans
      ((mul_le_mul_of_nonneg_left Hlog (by positivity)).trans B)
  · have hd4:r^2≤4*D:=by
      unfold D newtonPlanarSq
      nlinarith [mul_nonneg (show 0≤r-2*t by linarith) (show 0≤3*r-2*t by linarith),sq_nonneg b]
    have hloglin:Real.log (1+4*t*r/D)≤4*t*r/D:=by
      have J:=Real.log_le_sub_one_of_pos (show 0<1+4*t*r/D by positivity)
      linarith
    calc
      _≤(Real.pi*r/t)*(4*t*r/D):=mul_le_mul_of_nonneg_left hloglin (by positivity)
      _=4*Real.pi*r^2/D:=by field_simp [htp.ne',hd.ne']
      _≤16*Real.pi:=by
        apply (div_le_iff₀ hd).2
        nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hd4)]
      _≤C*L:=hC16.trans hCL

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
